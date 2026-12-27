import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s39353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 828753601236353050) (lf 57349)) (node (lf 14966579351) (lf 1053947873035026456) (lf 14966579351) (lf 14966579351)) (node (lf 11953940559313576148996) (lf 128655075131446) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029808136231) (lf 1103496268653133856) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 909828291207708714) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 9150359765465805717532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 9371972915721065496640) (lf 5302214727) (lf 5302214727)) (node (lf 16040943847) (lf 8191020976244990836744) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473609) (lf 126452897726504) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 12214255656) (lf 16040468655) (lf 16040468655)) (node (lf 6510272597) (lf 128657491050586) (lf 6510272597) (lf 6510272597)) (node (lf 2039929) (lf 8781541966586139164680) (lf 2039929) (lf 2039929))) (node (node (lf 1677910025) (lf 981901273039798283) (lf 1677910025) (lf 1677910025)) (node (lf 12685041819) (lf 109962706092076) (lf 12685041819) (lf 12685041819)) (node (lf 69825498701911) (lf 9371954915616207143002) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 6125039689778361270292) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335429) (lf 3539285) (lf 7305658338692754096160) (lf 1335429)) (node (lf 123708011454621) (lf 15704342552) (lf 123708011454621) (lf 123708011454621)) (node (lf 98531217785703672605851654) (lf 1144014369366655030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 1103490771497566246) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 1105931) (lf 999907981276201030) (lf 1269899)) (node (lf 58826892337187) (lf 8043681221830785957916) (lf 58826892337187) (lf 58826892337187)) (node (lf 1712209) (lf 8043735289215570313288) (lf 1712209) (lf 1712209)) (node (lf 1941713) (lf 7305604282303086018568) (lf 1941713) (lf 1941713))) (node (node (lf 1204243) (lf 954863182198259723) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 1008916274136809512) (lf 11879702701) (lf 11879702701)) (node (lf 8120967241) (lf 139654620758136) (lf 8120967241) (lf 8120967241)) (node (lf 1810621) (lf 8781316788803793485836) (lf 1810621) (lf 1810621))) (node (node (lf 8043492070650799079562) (lf 1117015861950873696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2089153) (lf 8265096202707324796972) (lf 2089153) (lf 2089153)) (node (lf 1144037465621381278) (lf 9150621013826612281444) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326241) (lf 6494001592850987663380) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630585349) (lf 3375461) (lf 828759099465662500) (lf 4630585349)) (node (lf 11476967587) (lf 136347495612440) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 9372062982216054931510) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609034) (lf 134705074077790) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 139275) (lf 9060401176) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 9371900838335818137628) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 8634058121173113978952) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 7305649318299359805448) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 1144019867529101376) (lf 1220629) (lf 1220629)) (node (lf 20669939748) (lf 1117009263874179112) (lf 20669939748) (lf 20669939748)) (node (lf 104576584825607806998102042) (lf 9150593983432754987092) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260675) (lf 828750301761896460) (lf 3260675) (lf 3260675))) (node (node (lf 103914386186389) (lf 1035913683047514136) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 9371927868729675431980) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709957996704) (lf 1103489669972656136) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375405) (lf 7305604289999667413014) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 828759099599880230) (lf 13221798021)) (node (lf 6778298373) (lf 1117021358502264856) (lf 6778298373) (lf 6778298373)) (node (lf 12175328513094792527882) (lf 9150539929242110165056) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742765) (lf 6124949611188743929864) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 954848891969896476) (lf 1302667) (lf 1302667)) (node (lf 6936768500368374268044) (lf 9150611967044938924060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510330785989) (lf 123159530176596) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147495) (lf 7305703361494888349704) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447000599) (lf 1138774) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388631) (lf 7084369473998944649260) (lf 12282388631) (lf 12282388631)) (node (lf 6241869909) (lf 1053965465221333078) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 5903633724897170210836) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615890572) (lf 1026915279751708696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033746499) (lf 8265006136212335362102) (lf 5033746499) (lf 5033746499)) (node (lf 8634112179769926238370) (lf 1103469879568367636) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424567) (lf 6494019608349008805910) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548869) (lf 3244363) (lf 909828290133966874) (lf 548869)) (node (lf 53328528777241) (lf 109956934729752) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111478853765) (lf 8043735279319965663286) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007367) (lf 1103478676735262756) (lf 15504007367) (lf 15504007367))) (node (node (lf 79174032212100) (lf 3473789) (lf 7674737340853250474026) (lf 79174032212100)) (node (lf 819750800901554310) (lf 8264961085922410414108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 9371999937318829768768) (lf 7449731143) (lf 7449731143)) (node (lf 17114718439) (lf 6124994647185017716744) (lf 17114718439) (lf 17114718439))) (node (node (lf 5436219409) (lf 136348770959400) (lf 5436219409) (lf 5436219409)) (node (lf 1433767) (lf 1035927976698888232) (lf 1433767) (lf 1433767)) (node (lf 6510272585) (lf 126458870415456) (lf 6510272585) (lf 6510272585)) (node (lf 1040507) (lf 5682263784414951669772) (lf 1040507) (lf 1040507))) (node (node (lf 2214797321) (lf 123151745466379) (lf 2214797321) (lf 2214797321)) (node (lf 1400987) (lf 8486403088396713525292) (lf 1400987) (lf 1400987)) (node (lf 105785658223678075989245982) (lf 9150639022727563657306) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244315) (lf 7674566191972782178324) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597575) (lf 3342681) (lf 7305703374689027883040) (lf 1597575)) (node (lf 1008911880453079196) (lf 981901273039798296) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486430125394151096454) (lf 9371927874227233570870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504023753) (lf 134702523826218) (lf 15504023753) (lf 15504023753))) (node (node (lf 80999653353768227677749252) (lf 9060024344) (lf 8191246189211708604484) (lf 80999653353768227677749252)) (node (lf 10994736874783047434250) (lf 119857237147676) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396644407632502259728) (lf 8634031099575349706824) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 130857723101360) (lf 6493974564656153624584) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1812127763) (lf 1008906378532012043) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 704552) (lf 11879686289) (lf 11879686289)) (node (lf 12691792315561036808216) (lf 1035944469373567060) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 1720444884832141422) (lf 6493929530858903093260) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 15944730714125) (lf 1117021359509012586) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114341551) (lf 9150539918246993887276) (lf 17114341551) (lf 17114341551)) (node (lf 6510338129) (lf 9372063007504822370404) (lf 6510338129) (lf 6510338129)) (node (lf 3227943) (lf 7674593213570546450452) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483200005) (lf 3539301) (lf 891813892295540772) (lf 2483200005)) (node (lf 12013854883) (lf 1117012562409111576) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 8265042170506912530496) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176132714901618730) (lf 1103496271069052996) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 253963) (lf 123151744958475) (lf 253963) (lf 253963)) (node (lf 11068532859376786243596) (lf 1053928081825906716) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 8486511190180933402696) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 8781388844198808289288) (lf 2023651) (lf 2023651))) (node (node (lf 5704458261) (lf 954873081225707592) (lf 5704458261) (lf 5704458261)) (node (lf 1499191) (lf 126450683002920) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 9150611997831264501844) (lf 121510733373595) (lf 121510733373595)) (node (lf 3449251) (lf 6272631652368769122316) (lf 3449251) (lf 3449251))) (node (node (lf 88521223348365) (lf 94560953106456) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526449) (lf 9150593961442522431532) (lf 12953526449) (lf 12953526449)) (node (lf 7181475939) (lf 1103503963624030216) (lf 7181475939) (lf 7181475939)) (node (lf 3522861) (lf 6493974572352735019030) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3482023) (lf 891813892429758502) (lf 188423)) (node (lf 94569074278532) (lf 864776894657396764) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 1053947873035206720) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726061) (lf 7305541231908302716936) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433735) (lf 1008892084880637963) (lf 1433735) (lf 1433735)) (node (lf 8707709974640019669132) (lf 9372062967922403770396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269653364932) (lf 136353669906516) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523800663) (lf 882806691161735176) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279848181766) (lf 15033171979) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16577388695) (lf 8264961094718503436332) (lf 16577388695) (lf 16577388695)) (node (lf 6241820701) (lf 1053967664244621398) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 828744804740546580) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 1144008871808172056) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 7822320307239519846454) (lf 14161584323) (lf 14161584323)) (node (lf 1603340847750594596) (lf 1103489670777962516) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3440961) (lf 891813891356016662) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 6125057710773940551712) (lf 548875)) (node (lf 87046200935750735069642768) (lf 1117002666804314136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026930679425286276) (lf 9150539923744552026166) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 1103490771363348516) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960827576454) (lf 3383707) (lf 7305793455477668479024) (lf 109960827576454)) (node (lf 8486322024707295297670) (lf 7379562406379015110684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 119860189937736) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485263) (lf 7305586267904576503816) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14026940557) (lf 1008900880973791243) (lf 14026940557) (lf 14026940557)) (node (lf 26941189365801) (lf 954868679756480552) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839069209) (lf 126459138850916) (lf 5839069209) (lf 5839069209)) (node (lf 1007709) (lf 6272559594774731063308) (lf 1007709) (lf 1007709))) (node (node (lf 10404368998033136959498) (lf 136348502523990) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548461) (lf 123156845821996) (lf 1548461) (lf 1548461)) (node (lf 140202833862863) (lf 8634103170363527299168) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391773) (lf 6272631656766815633428) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3473755) (lf 7674728328156437577760) (lf 1335443)) (node (lf 1335331) (lf 1053958868151468056) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 2040037) (lf 134702523875376) (lf 2040037) (lf 2040037))) (node (node (lf 9887652997285959254020) (lf 100064618266648) (lf 8191291226307494019142) (lf 9887652997285959254020)) (node (lf 129204227498147) (lf 128653330300956) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101206735) (lf 1008916274136924232) (lf 15101206735) (lf 15101206735)) (node (lf 974899) (lf 7674566185375712411656) (lf 974899) (lf 974899))) (node (node (lf 12013707411) (lf 900825487650652224) (lf 12013707411) (lf 12013707411)) (node (lf 450611) (lf 15435874344) (lf 450611) (lf 450611)) (node (lf 1794139) (lf 8265123246295321624660) (lf 1794139) (lf 1794139)) (node (lf 17114783967) (lf 828747003226963980) (lf 17114783967) (lf 17114783967))) (node (node (lf 10478164982626875818004) (lf 819740897712504856) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 2089135) (lf 1026915279752052780) (lf 2089135) (lf 2089135)) (node (lf 6510223393) (lf 1103458883646619656) (lf 6510223393) (lf 6510223393)) (node (lf 3375401) (lf 7674638249566820237332) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 7305793448880598712356) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 1053965465221333016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512009) (lf 123158187999296) (lf 13490512009) (lf 13490512009)) (node (lf 129207851638955) (lf 1103496271471706186) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647199) (lf 128652189450264) (lf 647199) (lf 647199)) (node (lf 103915460059301) (lf 9150566931048665137180) (lf 103915460059301) (lf 103915460059301)) (node (lf 981901281160872082) (lf 9150611991234194735176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1859763) (lf 7305658325498614562824) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670533) (lf 1008916276754251848) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416639155) (lf 1117012562409111592) (lf 12416639155) (lf 12416639155)) (node (lf 120410684874907) (lf 9371999948313946046548) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 6494019602851450667020) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682637) (lf 123151745089560) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557171361) (lf 9371972904725949218860) (lf 106115557171361) (lf 106115557171361)) (node (lf 15772459235) (lf 1103472078054785036) (lf 15772459235) (lf 15772459235)) (node (lf 3309873) (lf 6272631657866327261206) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1237127) (lf 3252619) (lf 1071957877524906022) (lf 1237127)) (node (lf 1026915284114751620) (lf 1026906483658653724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1053962173398212746) (lf 8486484164185122619456) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1957999) (lf 5903624711100845686792) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 109960223064104) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 954857684640038952) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269653250196) (lf 15301640278) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986667575) (lf 999900281473581064) (lf 7986667575) (lf 7986667575))) (node (node (lf 100065692762246) (lf 15704342539) (lf 100065692762246) (lf 100065692762246)) (node (lf 12886417590) (lf 9371765739143089799212) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 1117019159478976598) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 6125012668180596998164) (lf 3178773) (lf 3178773))) (node (node (lf 10805829787) (lf 1008906378532012056) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 9150485880549023481910) (lf 15235342531) (lf 15235342531)) (node (lf 15369789637) (lf 1103472078725873686) (lf 15369789637) (lf 15369789637)) (node (lf 3178821) (lf 6051252716781923729434) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 7453223284083444187168) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 14630469656) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630279) (lf 1026920777310191670) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 134702523793446) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 3506559) (lf 891820490707484740) (lf 221195)) (node (lf 26940786647049) (lf 8412580074508629049372) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714443) (lf 128656283091016) (lf 16040714443) (lf 16040714443)) (node (lf 1958125) (lf 5903651732698609958920) (lf 1958125) (lf 1958125))) (node (node (lf 11879587985) (lf 864791193073483830) (lf 11879587985) (lf 11879587985)) (node (lf 35737416572945) (lf 1116998268757737512) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510256153) (lf 136354877866086) (lf 6510256153) (lf 6510256153)) (node (lf 2007261) (lf 7305577262904345001996) (lf 2007261) (lf 2007261))) (node (node (lf 120407060603027) (lf 1053962166686400523) (lf 120407060603027) (lf 120407060603027)) (node (lf 12684992669) (lf 136350985551916) (lf 12684992669) (lf 12684992669)) (node (lf 1144037465621479630) (lf 9150621011627589025888) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178785) (lf 7305649324896429572116) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1089541) (lf 3277151) (lf 7453232293481722200100) (lf 1089541)) (node (lf 2886000675) (lf 123151745466392) (lf 2886000675) (lf 2886000675)) (node (lf 5436416071) (lf 9371972910223507357750) (lf 5436416071) (lf 5436416071)) (node (lf 136354878750920) (lf 134703329247300) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 702640716170477700) (lf 1105944) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8633859947400709554314) (lf 8412670146501176623132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15101206673) (lf 1144024264971305032) (lf 15101206673) (lf 15101206673)) (node (lf 811091) (lf 6272631650169745866760) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 1008911876090232843) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 116554004594728) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 9150566961834990714964) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3187075) (lf 7674539165976971395084) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 85767678558232) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019870683611294) (lf 1144008871808516140) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 123709890896033) (lf 1103472077786349576) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195179) (lf 7674728321559367811092) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074117765) (lf 3457387) (lf 8191246171619522560036) (lf 11074117765)) (node (lf 3020234789) (lf 1053967664244621336) (lf 3020234789) (lf 3020234789)) (node (lf 14027399305) (lf 139650862661696) (lf 14027399305) (lf 14027399305)) (node (lf 1062978719843958954) (lf 5534653800828964536328) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187975) (lf 139646432641035) (lf 1187975) (lf 1187975)) (node (lf 103915728511117) (lf 9150593952646429409308) (lf 103915728511117) (lf 103915728511117)) (node (lf 6241820693) (lf 9150639012831959007304) (lf 6241820693) (lf 6241820693)) (node (lf 2007269) (lf 6494019600652427411464) (lf 2007269) (lf 2007269))) (node (node (lf 116558232961156) (lf 1117002668079775816) (lf 116558232961156) (lf 116558232961156)) (node (lf 12416639127) (lf 1117018059967332392) (lf 12416639127) (lf 12416639127)) (node (lf 990912328639266970) (lf 1053962166686400598) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 8191120057635816423436) (lf 3178765) (lf 3178765))) (node (node (lf 8117288054694580748428) (lf 11543085080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 9371999926323713490988) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1103489670241091596) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 828753600967917590) (lf 3473717) (lf 3473717)))) (node (node (node (lf 22541129293829) (lf 3449251) (lf 8191291208715307974694) (lf 22541129293829)) (node (lf 30239724216359) (lf 774704903586414620) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465227) (lf 8634085138372831739968) (lf 5436465227) (lf 5436465227)) (node (lf 69826438291503) (lf 828743704423596040) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731789) (lf 9060401192) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 1035922479140667432) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470487) (lf 17046683734) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114783975) (lf 8191237149027105013768) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 16644137080) (lf 13745439023113) (lf 13745439023113)) (node (lf 136352328261814) (lf 8412580083304722071596) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 8412724223781565628506) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7453178241490100633620) (lf 3162391) (lf 3162391))) (node (node (lf 10671579287) (lf 954868679756480536) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 119858981978166) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1103492969447112726) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 7305631313796454940698) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 7453232287984164061210) (lf 90117)) (node (lf 1826975) (lf 1116998268757737496) (lf 1826975) (lf 1826975)) (node (lf 117111478853827) (lf 136351656640566) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012121219142) (lf 1103503965234642976) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 936849888971980842) (lf 79791760605864921497911300)) (node (lf 88859811120685952419553286) (lf 9371720694350722990108) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989323) (lf 9150620994035402981440) (lf 6375989323) (lf 6375989323)) (node (lf 17114718443) (lf 8781316786604770230280) (lf 17114718443) (lf 17114718443))) (node (node (lf 5435957257) (lf 126453166161960) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 100061329932328) (lf 11745452199) (lf 11745452199)) (node (lf 5839167561) (lf 136354072559706) (lf 5839167561) (lf 5839167561)) (node (lf 25233924214) (lf 8191291192222633558024) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619751945) (lf 1035944471588290644) (lf 18143619751945) (lf 18143619751945)) (node (lf 12684976283) (lf 7822320301741961707564) (lf 12684976283) (lf 12684976283)) (node (lf 53332690001951) (lf 8486529214475047567450) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326231) (lf 828750302298767380) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597573) (lf 3178841) (lf 7674593220167616217120) (lf 1597573)) (node (lf 123708011454609) (lf 16643981336) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768226848774) (lf 8265123229802647207990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 1103492970520854566) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 85770966892568) (lf 1071965575314260038) (lf 1400971)) (node (lf 10994466657705893576714) (lf 8265042150715703230492) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396644407632502259728) (lf 8265096218100487585864) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941681) (lf 7453178234893030866952) (lf 1941681) (lf 1941681))) (node (node (lf 1543675923) (lf 100064618528822) (lf 1543675923) (lf 1543675923)) (node (lf 12953460911) (lf 1053952271081603112) (lf 12953460911) (lf 12953460911)) (node (lf 6510157849) (lf 981901273039814740) (lf 6510157849) (lf 6510157849)) (node (lf 134156258083004) (lf 6051207673089068548108) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1286173) (lf 1144037459110920203) (lf 1286173) (lf 1286173)) (node (lf 12953510063) (lf 8412670155297269645356) (lf 12953510063) (lf 12953510063)) (node (lf 1144036915530023070) (lf 9371981942711529554020) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195173) (lf 828753600833699860) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 7305703376888051138596) (lf 1409392645)) (node (lf 12013838499) (lf 139646433148952) (lf 12013838499) (lf 12013838499)) (node (lf 4899512329) (lf 109964048269376) (lf 4899512329) (lf 4899512329)) (node (lf 109412288176133265261609002) (lf 134706147819630) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 253969) (lf 9328836632) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 981870486714236956) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 9150566955237920948296) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 7453223270889304653832) (lf 2007267) (lf 2007267))) (node (node (lf 1946329107) (lf 1144019866924613643) (lf 1946329107) (lf 1946329107)) (node (lf 20669939732) (lf 119852807929896) (lf 20669939732) (lf 20669939732)) (node (lf 122610379350219) (lf 9371954912317672259668) (lf 122610379350219) (lf 122610379350219)) (node (lf 3318163) (lf 7231844329804901122060) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 1053928081825431576) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926222913568) (lf 8412724198492798189612) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709823778976) (lf 1103490769484300296) (lf 123709823778976) (lf 123709823778976)) (node (lf 3391789) (lf 7453178242589612261398) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7305703377987562766374) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 1144042956669141016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519692063694858) (lf 981890277923536960) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7315693613) (lf 6272523563778688778248) (lf 7315693613) (lf 7315693613))) (node (node (lf 1433739) (lf 954848888546885643) (lf 1433739) (lf 1433739)) (node (lf 8707709976289488486564) (lf 9371972895929856196636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510330785941) (lf 125358553464916) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 7453277314084833198088) (lf 8121147479) (lf 8121147479))) (node (node (lf 47830836371475) (lf 14630469643) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 7379517379178834346028) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 1117015860944044118) (lf 6241869853) (lf 6241869853)) (node (lf 3326221) (lf 6051207677487115059220) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 1035922479140667416) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 9150449851752004452406) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 1103472078591655956) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7305703369191469744150) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3293515) (lf 7305793443383040573466) (lf 548871)) (node (lf 53330676293661) (lf 1008916274136809496) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 8265096208204882935862) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007335) (lf 134702523777060) (lf 15504007335) (lf 15504007335))) (node (node (lf 900799099506311300) (lf 3506557) (lf 891813893100847152) (lf 900799099506311300)) (node (lf 1035923583015338118) (lf 8412535038512355262492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 9372062987713613070400) (lf 7449862223) (lf 7449862223)) (node (lf 17114718415) (lf 6493929528659879837704) (lf 17114718415) (lf 17114718415))) (node (node (lf 9731940489) (lf 900814492534374444) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 1116992771199516712) (lf 16040452263) (lf 16040452263)) (node (lf 8120967255) (lf 128657893703776) (lf 8120967255) (lf 8120967255)) (node (lf 1007723) (lf 5903624713299868942348) (lf 1007723) (lf 1007723))) (node (node (lf 1269787) (lf 125353654517846) (lf 1269787) (lf 1269787)) (node (lf 12013887643) (lf 116559775957036) (lf 12013887643) (lf 12013887643)) (node (lf 123710025195727) (lf 9371999951612480929882) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 8191075026037589147668) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204363) (lf 3359067) (lf 882806692772347936) (lf 1204363)) (node (lf 8265006124671624773776) (lf 1008922871206674456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1035937878814244998) (lf 8412724203990356328502) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2040039) (lf 1103489672254357546) (lf 2040039) (lf 2040039))) (node (node (lf 9887580933094851559428) (lf 2684551179) (lf 8781541999571487998020) (lf 9887580933094851559428)) (node (lf 11745468587) (lf 123155772080156) (lf 11745468587) (lf 11745468587)) (node (lf 1513262256791027728) (lf 9150539933640156676168) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1007735) (lf 828750301493461000) (lf 1007735) (lf 1007735))) (node (node (lf 5570224147) (lf 1035927979182309430) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 14630469672) (lf 12953460881) (lf 12953460881)) (node (lf 12691900407449786155032) (lf 1053958868151484500) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1720444884832141406) (lf 6051225687487578062860) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 18143888187405) (lf 1117021359777448042) (lf 18143888187405) (lf 18143888187405)) (node (lf 1499311) (lf 9371900847131911159852) (lf 1499311) (lf 1499311)) (node (lf 6510338081) (lf 9150639029324633423974) (lf 6510338081) (lf 6510338081)) (node (lf 3260711) (lf 6494019607249497178132) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630683653) (lf 3359079) (lf 936849888569327652) (lf 4630683653)) (node (lf 15235080355) (lf 1144034160575987736) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 116561118134336) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962059) (lf 1103512763743715396) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385035) (lf 125353386082328) (lf 385035) (lf 385035)) (node (lf 97318390292645) (lf 1116978477548617756) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 8634085142770878251080) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 6494001586253917896712) (lf 2023635) (lf 2023635))) (node (node (lf 5704491029) (lf 954873081494143048) (lf 5704491029) (lf 5704491029)) (node (lf 1396180759362289702) (lf 136347495612456) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 122610245066955) (lf 9371972926716181774420) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 8191093036038052151308) (lf 3383707) (lf 3383707))) (node (node (lf 103914654638229) (lf 105557411561496) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526433) (lf 9371954890327439704108) (lf 12953526433) (lf 12953526433)) (node (lf 6778806339) (lf 1103512759717183496) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 828750302432985110) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3359091) (lf 909828290939273254) (lf 319495)) (node (lf 125355869642914) (lf 10469310492) (lf 125355869642914) (lf 125355869642914)) (node (lf 129207314768067) (lf 1116998268757917760) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941733) (lf 8781280757807751200776) (lf 1941733) (lf 1941733))) (node (node (lf 1695879) (lf 1144000075715018763) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488437388) (lf 819749693805658152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269653364884) (lf 139652204838996) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523800631) (lf 891813890416492552) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279781031942) (lf 15033524320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135801968320663) (lf 8412535047308448284716) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 1117018059967332438) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 7305586274501646270484) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 900819985864507416) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 900819986804178998) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 1103490770289606676) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506497) (lf 7305793441184017317910) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3244369) (lf 6493992592248802672672) (lf 286739)) (node (lf 87046201075363972919820304) (lf 1144024264971190296) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670170696942895236) (lf 9371900852629469298742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 1103492970386636836) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960827576452) (lf 3408255) (lf 7674728336952530599984) (lf 109960827576452)) (node (lf 26940786663461) (lf 105563585773596) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040730831) (lf 123158724870216) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485231) (lf 7674521149379438624776) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715081) (lf 1026915282100977708) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622125) (lf 981890277923356712) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120885273) (lf 128658162139236) (lf 8120885273) (lf 8120885273)) (node (lf 893021) (lf 6493920523659648335884) (lf 893021) (lf 893021))) (node (node (lf 87421711769747) (lf 136348770959446) (lf 87421711769747) (lf 87421711769747)) (node (lf 1548445) (lf 125355869110316) (lf 1548445) (lf 1548445)) (node (lf 140202833862815) (lf 9150612004428334268512) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440925) (lf 6493992585651732906004) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3490139) (lf 7674737335355692335136) (lf 1597587)) (node (lf 2617548835) (lf 1117009263874179096) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 9371954895824997842998) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876169) (lf 1103490772168654896) (lf 1876169) (lf 1876169))) (node (node (lf 95118293082253) (lf 105557411430411) (lf 8781587036667273412678) (lf 95118293082253)) (node (lf 15772000427) (lf 136349911810076) (lf 15772000427) (lf 15772000427)) (node (lf 15101206729) (lf 1026930672914841672) (lf 15101206729) (lf 15101206729)) (node (lf 1007715) (lf 8191075019440519381000) (lf 1007715) (lf 1007715))) (node (node (lf 14161191059) (lf 12885426187) (lf 14161191059) (lf 14161191059)) (node (lf 417811) (lf 15704342568) (lf 417811) (lf 417811)) (node (lf 51133398212635) (lf 8412697198885266473044) (lf 51133398212635) (lf 51133398212635)) (node (lf 17114718431) (lf 7231817308207136849932) (lf 17114718431) (lf 17114718431))) (node (node (lf 10478164982626875817996) (lf 900805692213133336) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2089119) (lf 1035922479141011500) (lf 2089119) (lf 2089119)) (node (lf 123710025212113) (lf 1103463281693196296) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408169) (lf 936849887495585812) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074084997) (lf 3359083) (lf 7674728330355460833316) (lf 11074084997)) (node (lf 1351717) (lf 1117015860944044056) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 125357211287616) (lf 14027399365) (lf 14027399365)) (node (lf 1071986469458690250) (lf 1103503968455868496) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647215) (lf 136348502523928) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 9371927859933582409756) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 9371972920119112007752) (lf 1744981) (lf 1744981)) (node (lf 1728691) (lf 7674593206973476683784) (lf 1728691) (lf 1728691))) (node (node (lf 85771907383428) (lf 1026930675263766600) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107957927) (lf 1026943867054456872) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867210) (lf 9372062998708729348180) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260681) (lf 828755799320117260) (lf 3260681) (lf 3260681))) (node (node (lf 103914386137229) (lf 125351036780568) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557105825) (lf 9150620983040286703660) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789635) (lf 1103475376589717516) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 6493992586751244533782) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3375481) (lf 7305793449980110340134) (lf 1368199)) (node (lf 125355869642884) (lf 1116978477548240924) (lf 125355869642884) (lf 125355869642884)) (node (lf 1053962173196812426) (lf 8634058116775067467840) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826438324327) (lf 6051198663690790535176) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7600842271574581133446) (lf 1105960) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 94563771711528) (lf 7449485359) (lf 7449485359)) (node (lf 6376054855) (lf 15435874390) (lf 6376054855) (lf 6376054855)) (node (lf 17114800375) (lf 1071957875511640072) (lf 17114800375) (lf 17114800375))) (node (node (lf 100066162565254) (lf 16643981319) (lf 100066162565254) (lf 100066162565254)) (node (lf 136352328261814) (lf 105564659515436) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 1117021358502264918) (lf 15101304989) (lf 15101304989)) (node (lf 3195157) (lf 828747003763834900) (lf 3195157) (lf 3195157))) (node (node (lf 10805829783) (lf 1026920777309929496) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 9371846809433940754486) (lf 14161633475) (lf 14161633475)) (node (lf 15369789605) (lf 1103473178237517846) (lf 15369789605) (lf 15369789605)) (node (lf 3195205) (lf 6125039693076896153626) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 8191093047033168429088) (lf 1106053)) (node (lf 123708011454623) (lf 15033171992) (lf 123708011454623) (lf 123708011454623)) (node (lf 56630151028807) (lf 1035927976699150390) (lf 56630151028807) (lf 56630151028807)) (node (lf 127008828350631) (lf 101166210834470) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 3539327) (lf 936856486981271620) (lf 352267)) (node (lf 1333088032240467976) (lf 9150449837458353291292) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966972615) (lf 136352864600136) (lf 14966972615) (lf 14966972615)) (node (lf 1958097) (lf 6051225685288554807304) (lf 1958097) (lf 1958097))) (node (node (lf 14027071633) (lf 900819990092513334) (lf 14027071633) (lf 14027071633)) (node (lf 11215841098488869093392) (lf 13422362664) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120868937) (lf 139653412798566) (lf 8120868937) (lf 8120868937)) (node (lf 2007229) (lf 7453151215494289850380) (lf 2007229) (lf 2007229))) (node (node (lf 14698127515) (lf 1144034160575987723) (lf 14698127515) (lf 14698127515)) (node (lf 1581239) (lf 139649520484396) (lf 1581239) (lf 1581239)) (node (lf 1008928926708908190) (lf 9150639026026098540640) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211553) (lf 7453223277486374420500) (lf 3211553) (lf 3211553)))) (node (node (node (lf 872488965) (lf 3318163) (lf 7674593222366639472676) (lf 872488965)) (node (lf 3422871587) (lf 125351037157400) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453641) (lf 8634112154473037873206) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 134703463465030) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 116557292929048) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 8486457122796149047324) (lf 1417261) (lf 1417261)) (node (lf 1008921229322158224) (lf 8265123239698251857992) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 811059) (lf 6493992579054663139336) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1026926277217255488) (lf 12013756563) (lf 12013756563)) (node (lf 1466531) (lf 981901273039798312) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357961242) (lf 9371927890719907987540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195139) (lf 6051252709085342334988) (lf 3195139) (lf 3195139))) (node (node (lf 88521223397517) (lf 981870486713761816) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 8265123224305089069100) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 1103473177297993736) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244331) (lf 8191237155624174780436) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221601413) (lf 3506539) (lf 8191264186018032074788) (lf 13221601413)) (node (lf 55528357437477) (lf 1144039658134208536) (lf 55528357437477) (lf 55528357437477)) (node (lf 936859236700815496) (lf 954868679890862144) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071985919098699946) (lf 5682227753418909384712) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302673) (lf 864776894657298443) (lf 1302673) (lf 1302673)) (node (lf 130304007577741) (lf 9371954881531346681884) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704818709) (lf 9372062992111659581512) (lf 5704818709) (lf 5704818709)) (node (lf 2007253) (lf 828755799051681800) (lf 2007253) (lf 2007253))) (node (node (lf 954848892909928580) (lf 14227767307) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107859607) (lf 1144039658134208552) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 1117012562409111638) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 7305703363693911605260) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939732) (lf 954857684640038936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294659) (lf 9372062976718496792620) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1103490769752735756) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 7231871356900223533078) (lf 3506485) (lf 3506485)))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 828759099868315690) (lf 40134926016521)) (node (lf 56628540153895) (lf 8412490002516081475612) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 9150593972437638709312) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 7231790284410349322248) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473613) (lf 123154362794024) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1053936877918584872) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 123159932829786) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783927) (lf 8781532959386884407304) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677910037) (lf 17046683659) (lf 1677910037) (lf 1677910037)) (node (lf 16644571321) (lf 8486367059599694495788) (lf 16644571321) (lf 16644571321)) (node (lf 53332690034775) (lf 8486511200076538052698) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 7674539170375017906196) (lf 3211543) (lf 3211543))) (node (node (lf 1302683) (lf 105558888153112) (lf 1302683) (lf 1302683)) (node (lf 46734143692867) (lf 123157516910646) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003074083391570215076) (lf 1103496267982045206) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 7453205266386399789082) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 7453250302382673575962) (lf 155653)) (node (lf 1318945) (lf 13422362648) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 139650191573046) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012121219110) (lf 1103473179177041956) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 999900283755282474) (lf 79791760605869319544422404)) (node (lf 88859811120685952352403462) (lf 100066027552796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 9371981922920320254016) (lf 7449731147) (lf 7449731147)) (node (lf 16040943823) (lf 5903633718300100444168) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288604689) (lf 128652189450280) (lf 3288604689) (lf 3288604689)) (node (lf 1433771) (lf 1008906378532012072) (lf 1433771) (lf 1433771)) (node (lf 8120885333) (lf 139652607492186) (lf 8120885333) (lf 8120885333)) (node (lf 16712130745) (lf 8781587002582412951560) (lf 16712130745) (lf 16712130745))) (node (node (lf 2214797333) (lf 1144030862041055243) (lf 2214797333) (lf 2214797333)) (node (lf 1466539) (lf 900814489246040108) (lf 1466539) (lf 1466539)) (node (lf 69825364451415) (lf 9150612001129799385178) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 7231844334202947633172) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204359) (lf 3227993) (lf 828755800662294560) (lf 1204359)) (node (lf 864779649745649808) (lf 17046683672) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217821735768159698950) (lf 8412697182392592056374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892581) (lf 1103496269055787046) (lf 1892581) (lf 1892581))) (node (node (lf 1663115) (lf 85763786211339) (lf 7453376426261984362564) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 116558702215196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513254010252492816) (lf 8412670170690432434248) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 15906513073) (lf 6051252706886319079432) (lf 15906513073) (lf 15906513073))) (node (node (lf 1812111379) (lf 100061329932299) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 1117002666804314152) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120967193) (lf 1008922871206690900) (lf 8120967193) (lf 8120967193)) (node (lf 2089087) (lf 6124994649384040972300) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236565) (lf 1117018061242564708) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953510047) (lf 8486457131592242069548) (lf 12953510047) (lf 12953510047)) (node (lf 1843297) (lf 9150639028225121796196) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7231871355800711905300) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 7453277329477995986980) (lf 2483134469)) (node (lf 15235063971) (lf 1008926169741606936) (lf 15235063971) (lf 15235063971)) (node (lf 5436416009) (lf 900825484362317888) (lf 5436416009) (lf 5436416009)) (node (lf 109412288176133265261412394) (lf 1103490773510832196) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 385041) (lf 119852807421963) (lf 385041) (lf 385041)) (node (lf 11068532859376786292772) (lf 1008892084881113116) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102157552558725185994768402) (lf 9371927884122838220872) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007251) (lf 7674584199774221926408) (lf 2007251) (lf 2007251))) (node (node (lf 1946361877) (lf 13422362631) (lf 1946361877) (lf 1946361877)) (node (lf 169328146415636) (lf 123151745466408) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610379350171) (lf 8486529211176512684116) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326211) (lf 7305631306099873546252) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186381) (lf 1116978477548142616) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559225) (lf 8486511174787770613804) (lf 12953559225) (lf 12953559225)) (node (lf 1859683) (lf 1103492968507588616) (lf 1859683) (lf 1859683)) (node (lf 3440941) (lf 6051252714582900473878) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1105927) (lf 3309935) (lf 7674638259462424887334) (lf 1105927)) (node (lf 125905692565667) (lf 1144050653250650136) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1008911876090413120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941739) (lf 6493884492663606050824) (lf 1941739) (lf 1941739))) (node (node (lf 1695883) (lf 85767678558219) (lf 1695883) (lf 1695883)) (node (lf 8707655931444491223180) (lf 9150638988642703196188) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117112149942421) (lf 126458065109076) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 7674638242969750470664) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 14630871130) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282290327) (lf 100067101294636) (lf 12282290327) (lf 12282290327)) (node (lf 6510321749) (lf 1144037459110920278) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 6124994653782087483412) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 1053936877918584856) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 9371810780636921724982) (lf 13356277955) (lf 13356277955)) (node (lf 59930162274341) (lf 738671711003901972) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375425) (lf 8781442895090918227990) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 7674737332057157451802) (lf 155659)) (node (lf 53330676293657) (lf 1026930672914726936) (lf 53330676293657) (lf 53330676293657)) (node (lf 1026937276696404162) (lf 8412670160794827784246) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577847527) (lf 101166076616740) (lf 16577847527) (lf 16577847527))) (node (node (lf 900799099506311300) (lf 3539325) (lf 909828291610361904) (lf 900799099506311300)) (node (lf 1035927981061849222) (lf 8633895967397272535068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 116561655005256) (lf 14027448523) (lf 14027448523)) (node (lf 17114718383) (lf 828744803935240200) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805715085) (lf 900814488306286603) (lf 10805715085) (lf 10805715085)) (node (lf 1958063) (lf 1144014369366392872) (lf 1958063) (lf 1958063)) (node (lf 6510272537) (lf 136354475212896) (lf 6510272537) (lf 6510272537)) (node (lf 1007707) (lf 6051198665889813790732) (lf 1007707) (lf 1007707))) (node (node (lf 10404098780955983101962) (lf 126452897726550) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 103366039781530) (lf 11543429164) (lf 103366039781530) (lf 103366039781530)) (node (lf 140202833862875) (lf 9372063002007264231514) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326235) (lf 8781370836397368541204) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1335435) (lf 3391835) (lf 891813892027105312) (lf 1335435)) (node (lf 1008911880453079184) (lf 1026937269984591896) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035941177416278150) (lf 8486511180285328752694) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1892553) (lf 1103490771766001706) (lf 1892553) (lf 1892553))) (node (node (lf 9887652990688889487364) (lf 94567060045848) (lf 8191291225207982391364) (lf 9887652990688889487364)) (node (lf 129204361732267) (lf 125354795368476) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085573321) (lf 9371900862525073948744) (lf 123709085573321) (lf 123709085573321)) (node (lf 974947) (lf 7231844327605877866504) (lf 974947) (lf 974947))) (node (node (lf 10134659219) (lf 1116992772475125814) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 15033172008) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900401952093700120) (lf 1117009263874195540) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 1720444884832075870) (lf 6125012663782550487052) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 51129505521677) (lf 85764591550488) (lf 51129505521677) (lf 51129505521677)) (node (lf 1499295) (lf 981879282807259180) (lf 1499295) (lf 1499295)) (node (lf 53332689952801) (lf 9371999958209550696550) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 828759098391920660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3408231) (lf 999900283352629284) (lf 4630814725)) (node (lf 12013887651) (lf 1026943867054456856) (lf 12013887651) (lf 12013887651)) (node (lf 14027399367) (lf 12885606464) (lf 14027399367) (lf 14027399367)) (node (lf 131407411962027) (lf 1103496271203270726) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385031) (lf 126452897726488) (lf 385031) (lf 385031)) (node (lf 103915728511147) (lf 8265123215508996046876) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698569923) (lf 9150593976835685220424) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 828753600028393480) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 109960223178824) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1396180759362289686) (lf 1008926169741606952) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122610245066907) (lf 8634112170965712289876) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 828753600296828940) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682645) (lf 327704) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953460897) (lf 8634103141776224976940) (lf 12953460897) (lf 12953460897)) (node (lf 7181492323) (lf 1103463281961631756) (lf 7181492323) (lf 7181492323)) (node (lf 3211569) (lf 7305631311597431685142) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3391859) (lf 936849888703545382) (lf 581639)) (node (lf 1026915284114751620) (lf 954848888546983964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 8265123235300205346880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941677) (lf 5534689829625983565832) (lf 1941677) (lf 1941677))) (node (node (lf 1433759) (lf 94560953106443) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 864785690750451752) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 14630469718) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798679) (lf 909828288926007304) (lf 7986798679) (lf 7986798679))) (node (node (lf 819742003734659206) (lf 15301640203) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 8486322023603420708908) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 1144039658134208598) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 8191029990041315360788) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 12214255640) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 8043681236124437119030) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 1103496267847827476) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522881) (lf 7674737329858134196246) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3260753) (lf 828752502127362080) (lf 548883)) (node (lf 87046201075363972919787536) (lf 14227767320) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1026937276495052932) (lf 981884780365398070) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 1103496268921569316) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3441023) (lf 7674737344151785357360) (lf 1138699)) (node (lf 22542605918217) (lf 864776896133988380) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 125357748158536) (lf 13893198023) (lf 13893198023)) (node (lf 140203773452495) (lf 8191029983444245594120) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456905) (lf 1026915279751708683) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622121) (lf 1008911876090232872) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510256201) (lf 136354743648356) (lf 6510256201) (lf 6510256201)) (node (lf 208915397443676) (lf 828743704692031500) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 120407194837147) (lf 139646433148939) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953559213) (lf 126455380754476) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612367) (lf 9371972933313251541088) (lf 140202699612367) (lf 140202699612367)) (node (lf 3490077) (lf 828752501322055700) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3539291) (lf 828753601907441700) (lf 1597603)) (node (lf 2885984291) (lf 1144030862041055256) (lf 2885984291) (lf 2885984291)) (node (lf 4899528773) (lf 8486529194683838267446) (lf 4899528773) (lf 4899528773)) (node (lf 16711983305) (lf 1103492971191943216) (lf 16711983305) (lf 16711983305))) (node (node (lf 95118293049477) (lf 109960223064088) (lf 8781650087062056714310) (lf 95118293049477)) (node (lf 15772016811) (lf 139648446742556) (lf 15772016811) (lf 15772016811)) (node (lf 123709085524113) (lf 1053952271081717832) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007699) (lf 8781370829800298774536) (lf 1007699) (lf 1007699))) (node (node (lf 10403111059) (lf 954868679756480523) (lf 10403111059) (lf 10403111059)) (node (lf 1499315) (lf 16643981352) (lf 1499315) (lf 1499315)) (node (lf 52232909840411) (lf 8486484175180238897236) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204243271902) (lf 7305604284502109274124) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10478164980977407000588) (lf 10469212184) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114259631) (lf 1053936877918928940) (lf 17114259631) (lf 17114259631)) (node (lf 123710025212065) (lf 1103464381204840456) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457321) (lf 999900282278887444) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221568645) (lf 3391851) (lf 8191237164420267802660) (lf 13221568645)) (node (lf 2751766563) (lf 1144037459110920216) (lf 2751766563) (lf 2751766563)) (node (lf 114912455598217) (lf 128655746220096) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071986469458690218) (lf 1103512764549021776) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81605370723245044590002182) (lf 136348770959384) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511141) (lf 8412724189696705167388) (lf 103915728511141) (lf 103915728511141)) (node (lf 5704933397) (lf 9150620998433449492552) (lf 5704933397) (lf 5704933397)) (node (lf 1108019663920054450) (lf 8191102041038283653128) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954848892909928580) (lf 1035937874518523976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101717107957911) (lf 1035951066443415592) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253867162) (lf 1008926169741606998) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 7453250294686092181516) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 136347495235608) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 9371981911925203976236) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 1103478675124649996) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 8191093041535610290198) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3408249) (lf 7674728331454972461094) (lf 1630343)) (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 9150566950839874437184) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076833839) (lf 6124985639985762959368) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187857) (lf 327691) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 981879282806915112) (lf 3154468903) (lf 3154468903)) (node (lf 6376054807) (lf 15704342614) (lf 6376054807) (lf 6376054807)) (node (lf 16712130791) (lf 7305793433487435923464) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 16644104312) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 7822284272944942678060) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 1144042956669141078) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 7231817312605183361044) (lf 3227925) (lf 3227925))) (node (node (lf 1319071) (lf 1053942375476805656) (lf 1319071) (lf 1319071)) (node (lf 15235375299) (lf 116560447045686) (lf 15235375299) (lf 15235375299)) (node (lf 15906676933) (lf 134702523662358) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 828750302701420570) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 6494001599448057430048) (lf 1138821)) (node (lf 106113677893777) (lf 15301640216) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 1053942375477067830) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726941383) (lf 1103489671985922086) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 85771235328007) (lf 909835988728627270) (lf 614411)) (node (lf 1333091880732491784) (lf 109961632350236) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040714439) (lf 139651399532616) (lf 16040714439) (lf 16040714439)) (node (lf 1958065) (lf 6125012661583527231496) (lf 1958065) (lf 1958065))) (node (node (lf 14027202705) (lf 12214255627) (lf 14027202705) (lf 14027202705)) (node (lf 11215908654132681342992) (lf 954873077803057192) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704851481) (lf 136355146301546) (lf 5704851481) (lf 5704851481)) (node (lf 1941725) (lf 7674512144379207122956) (lf 1941725) (lf 1941725))) (node (node (lf 14698143899) (lf 1026943867054456843) (lf 14698143899) (lf 14698143899)) (node (lf 1581231) (lf 954857684774584364) (lf 1581231) (lf 1581231)) (node (lf 1144037465621479582) (lf 9371999954911015813216) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244321) (lf 7674584206371291693076) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409359877) (lf 3342687) (lf 828755800930730020) (lf 1409359877)) (node (lf 6644097059) (lf 126450683002904) (lf 6644097059) (lf 6644097059)) (node (lf 4899528713) (lf 9371981917422762115126) (lf 4899528713) (lf 4899528713)) (node (lf 61030211084363) (lf 134703731900490) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 774704907479523466) (lf 116553869885451) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055131685) (lf 8634031075386093895708) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 8412697192288196706376) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 828752500516749320) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 1035933476472012864) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 1008922871206674472) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357895706) (lf 8412724220483030745172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 6125039685380314759180) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682651) (lf 1008892084880637976) (lf 121506840682651) (lf 121506840682651)) (node (lf 21475369008) (lf 8634058105779951190060) (lf 21475369008) (lf 21475369008)) (node (lf 123709958095008) (lf 1103478674856214536) (lf 123709958095008) (lf 123709958095008)) (node (lf 3309867) (lf 7674737328758622568468) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3539307) (lf 8191291207615796346916) (lf 11074183301)) (node (lf 6778331173) (lf 1117019159478976536) (lf 6778331173) (lf 6778331173)) (node (lf 1663051) (lf 8265096213702441074752) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 5903588682303826657288) (lf 1941613) (lf 1941613))) (node (node (lf 1433745) (lf 900805696441352220) (lf 1433745) (lf 1433745)) (node (lf 103915460010125) (lf 8486529180390187106332) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995510293) (lf 14227783764) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 828759097586614280) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747780) (lf 1106006) (lf 116558702747780) (lf 116558702747780)) (node (lf 135802102669479) (lf 1117021358502264872) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1144034160575987798) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 7305793435686459179020) (lf 3244301) (lf 3244301))) (node (node (lf 8117414157133615939724) (lf 94563771711512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033730115) (lf 105565330604086) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 1103492968776024076) (lf 15772442819) (lf 15772442819)) (node (lf 3522869) (lf 7305658333195195957270) (lf 3522869) (lf 3522869)))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 7305703380186586021930) (lf 40134926082057)) (node (lf 56628540203047) (lf 8486276978811053899804) (lf 56628540203047) (lf 56628540203047)) (node (lf 6376005711) (lf 9371954901322555981888) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 7305577260705321746440) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957261) (lf 123151745089547) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1116987273641295912) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 125358956118106) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781943) (lf 7674737322161552801800) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 116557292945492) (lf 18143619768329) (lf 18143619768329)) (node (lf 1548459) (lf 8633941012189639344172) (lf 1548459) (lf 1548459)) (node (lf 53332690034767) (lf 8634085152666482901082) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227927) (lf 8781343814799604269076) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 981890277923356696) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 125356540198966) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 134702523695130) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 7674566195271317061658) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 7453277323980437848090) (lf 286725)) (node (lf 35736342732825) (lf 954873077803057176) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377215173) (lf 954863182332723254) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911075) (lf 1103475378200330276) (lf 16040911075) (lf 16040911075))) (node (node (lf 79791760605869320014209030) (lf 3441021) (lf 7305793452179133595690) (lf 79791760605869320014209030)) (node (lf 127005875298467) (lf 819740899860201500) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 9150639008433912496192) (lf 6375989319) (lf 6375989319)) (node (lf 16040943791) (lf 6051207670890045292552) (lf 16040943791) (lf 16040943791))) (node (node (lf 5436088337) (lf 136348502523944) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 1026920777309929512) (lf 16040452267) (lf 16040452267)) (node (lf 5839167513) (lf 125359358771296) (lf 5839167513) (lf 5839167513)) (node (lf 136905708437688) (lf 5534689831825006821388) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1677893641) (lf 123154362794070) (lf 1677893641) (lf 1677893641)) (node (lf 1466523) (lf 8043681230626878980140) (lf 1466523) (lf 1466523)) (node (lf 105784551419033653416149022) (lf 9371972930014716657754) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 7305631310497920057364) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335431) (lf 3277145) (lf 7305676353091263610912) (lf 1335431)) (node (lf 1008894837821505680) (lf 116554004594712) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 927851487757353094) (lf 9150566945342316298294) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16711999717) (lf 1103478677137915946) (lf 16711999717) (lf 16711999717))) (node (node (lf 1155085) (lf 85771235328024) (lf 7674737355146901635140) (lf 1155085)) (node (lf 10994736874783114616842) (lf 10469687324) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1513262256791076880) (lf 8486457146985404858440) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1712305) (lf 6125039683181291503624) (lf 1712305) (lf 1712305))) (node (node (lf 5570207763) (lf 981884780365135883) (lf 5570207763) (lf 5570207763)) (node (lf 12953460909) (lf 14227767336) (lf 12953460909) (lf 12953460909)) (node (lf 8120770585) (lf 1026937269984608340) (lf 8120770585) (lf 8120770585)) (node (lf 14093884496544902529118) (lf 6272568601973985820684) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143888236557) (lf 1117019160754192486) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341559) (lf 8634031084182186917932) (lf 17114341559) (lf 17114341559)) (node (lf 6510338141) (lf 9371999957110039068772) (lf 6510338141) (lf 6510338141)) (node (lf 3211559) (lf 7305658332095684329492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 882806693040783396) (lf 4630618117)) (node (lf 11476983971) (lf 1026940568519524376) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 8043681241621995257920) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288167125515646877738) (lf 1103492972534120516) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 647185) (lf 123154362794008) (lf 647185) (lf 647185)) (node (lf 11068532857727317475340) (lf 1026906483659030556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698586323) (lf 8412724213885960978504) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 8191093033839028895752) (lf 2007219) (lf 2007219))) (node (node (lf 46731190542357) (lf 13422878792) (lf 46731190542357) (lf 46731190542357)) (node (lf 20669825044) (lf 125351037157416) (lf 20669825044) (lf 20669825044)) (node (lf 121510733439179) (lf 8634103163766457532500) (lf 121510733439179) (lf 121510733439179)) (node (lf 3350935) (lf 7674566187574735667212) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 1144000075715018776) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559217) (lf 8634085127377715462188) (lf 12953559217) (lf 12953559217)) (node (lf 6913040483) (lf 1103496267042521096) (lf 6913040483) (lf 6913040483)) (node (lf 3457325) (lf 6125039690877872898070) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3342703) (lf 882806693175001126) (lf 73735)) (node (lf 125905692565637) (lf 774704900767809564) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509461699) (lf 1026926274868330560) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726117) (lf 7231754255613330292744) (lf 15906726117) (lf 15906726117))) (node (node (lf 1302663) (lf 981870486713761803) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486540) (lf 9371999917527620468764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330671253) (lf 128657088397396) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523800679) (lf 8781442887394336833544) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517438318590189256710) (lf 15033491552) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16577388711) (lf 819749695953223724) (lf 16577388711) (lf 16577388711)) (node (lf 6510321693) (lf 1035953265466703958) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 6493929535256949604372) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 1116987273641295896) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 109963377180726) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750594628) (lf 134702523645972) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3408193) (lf 882806692101259286) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 8191264180520473935898) (lf 286731)) (node (lf 87045020344130017658339344) (lf 1053952271081603096) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 954873085387358340) (lf 8634031089679745056822) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911047) (lf 1103489671851704356) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960357789828) (lf 3359103) (lf 1071957878195994672) (lf 109960357789828)) (node (lf 1035927981531652230) (lf 9150404801462079504412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448519) (lf 13422477384) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994831) (lf 7231799291609604079624) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456909) (lf 11543085067) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 12885426216) (lf 1450033) (lf 1450033)) (node (lf 8120885321) (lf 139653010145376) (lf 8120885321) (lf 8120885321)) (node (lf 1007725) (lf 6124985642184786214924) (lf 1007725) (lf 1007725))) (node (node (lf 85232590831888008332066826) (lf 128649974693899) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581245) (lf 119858310889516) (lf 1581245) (lf 1581245)) (node (lf 123710025195679) (lf 8486529217773582450784) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375389) (lf 6125057704176870785044) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3440987) (lf 7305793446681575456800) (lf 1597579)) (node (lf 1008911880453062800) (lf 1035944469373550616) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1035941177349128326) (lf 8634085132875273601078) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16711999689) (lf 1103496269324222506) (lf 16711999689) (lf 16711999689))) (node (node (lf 9887652997286160605194) (lf 94560952975371) (lf 8781650085962545086532) (lf 9887652997286160605194)) (node (lf 11611234467) (lf 126454307012636) (lf 11611234467) (lf 11611234467)) (node (lf 14027448521) (lf 981894675970048072) (lf 14027448521) (lf 14027448521)) (node (lf 974931) (lf 7305631303900850290696) (lf 974931) (lf 974931))) (node (node (lf 10403094675) (lf 1144014369366392843) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 15301640232) (lf 1466419) (lf 1466419)) (node (lf 12691900407449786056728) (lf 1144030862041071700) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 17114783983) (lf 6272586616372495335436) (lf 17114783983) (lf 17114783983))) (node (node (lf 10477894764999764770828) (lf 774704900767711256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 2089143) (lf 1008900880974135340) (lf 2089143) (lf 2089143)) (node (lf 6510321697) (lf 9372063010803357253738) (lf 6510321697) (lf 6510321697)) (node (lf 3326247) (lf 7305703368091958116372) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3424615) (lf 1071957877390688292) (lf 9463472261)) (node (lf 15235113123) (lf 1035951066443415576) (lf 15235113123) (lf 15235113123)) (node (lf 114912455614601) (lf 119859653066816) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411765419) (lf 1103503967784779846) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385055) (lf 128651921014808) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 8412697168098940895260) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 9371954905720602493000) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 7231871349203642138632) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670547) (lf 981894679258415176) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 1026940568519524392) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 9150621005030519259220) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 7305658327697637818380) (lf 3211529) (lf 3211529))) (node (node (lf 103914654638221) (lf 116553870016536) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171377) (lf 9150611975841031946284) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 666609718919331852) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 6125057705276382412822) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3424627) (lf 999900283486847014) (lf 1122439)) (node (lf 125355399856260) (lf 1008892084880736284) (lf 125355399856260) (lf 125355399856260)) (node (lf 1053955576127045770) (lf 8412697187890150195264) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906676909) (lf 5682263782215928414216) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695903) (lf 105562176487464) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 11543085096) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 15033172054) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 936849886690279432) (lf 7986798647) (lf 7986798647))) (node (node (lf 86871553228934) (lf 15435874315) (lf 86871553228934) (lf 86871553228934)) (node (lf 136902151184567) (lf 9150404810258172526636) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 1053968763756265558) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 6051225691885624573972) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 100061329932312) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 8265042165009354391606) (lf 14161600707) (lf 14161600707)) (node (lf 1603340847750348836) (lf 1103469879702585366) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3547567) (lf 8191246163922941165590) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3293521) (lf 7305649331493499338784) (lf 548899)) (node (lf 106113677910173) (lf 704536) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026937276696404100) (lf 1008906378532274230) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15503777959) (lf 1103478676869480486) (lf 15503777959) (lf 15503777959))) (node (node (lf 106507) (lf 3473791) (lf 8781541988576371720240) (lf 106507)) (node (lf 26940786663433) (lf 8265006121918684200988) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 126457259802696) (lf 14966972619) (lf 14966972619)) (node (lf 9372022478413690945710) (lf 8781325793804024987656) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026940553) (lf 1116987274916986924) (lf 14026940553) (lf 14026940553)) (node (lf 35737416605737) (lf 1026926274868150312) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967253) (lf 139653278580836) (lf 8120967253) (lf 8120967253)) (node (lf 2007277) (lf 7231790286609372577804) (lf 2007277) (lf 2007277))) (node (node (lf 10537361555) (lf 1008926169741606923) (lf 10537361555) (lf 10537361555)) (node (lf 12953559197) (lf 128654404042796) (lf 12953559197) (lf 12953559197)) (node (lf 140202699612319) (lf 8634112177562782056544) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522845) (lf 7231862348601457147924) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3211615) (lf 7305658340891777351716) (lf 7158066364012550996100)) (node (lf 3422855203) (lf 119852807929880) (lf 3422855203) (lf 3422855203)) (node (lf 40136939708425) (lf 9150611981338590085174) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040009) (lf 1103496269726875696) (lf 2040009) (lf 2040009))) (node (node (lf 6346382602072256233604) (lf 109955994812427) (lf 8781650092559614853200) (lf 6346382602072256233604)) (node (lf 15771984035) (lf 954848888681562140) (lf 15771984035) (lf 15771984035)) (node (lf 14027399313) (lf 1117002666804428872) (lf 14027399313) (lf 14027399313)) (node (lf 1007667) (lf 6125057697579801018376) (lf 1007667) (lf 1007667))) (node (node (lf 12013723795) (lf 105558888153099) (lf 12013723795) (lf 12013723795)) (node (lf 12282388643) (lf 17046683688) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 8634058127770183745620) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 7453178237092054122508) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875768844) (lf 954848888546885656) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 17114259615) (lf 1116987273641639980) (lf 17114259615) (lf 17114259615)) (node (lf 123710025113761) (lf 1103469878763061256) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162411) (lf 7305793440084505690132) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000375941) (lf 3441003) (lf 7674737337554715590692) (lf 10000375941)) (node (lf 6778298403) (lf 1035953265466703896) (lf 6778298403) (lf 6778298403)) (node (lf 13490495625) (lf 136352327729216) (lf 13490495625) (lf 13490495625)) (node (lf 1071986469458493610) (lf 5460866824533992112136) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187979) (lf 139647037456408) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 8486511165991677591580) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241820741) (lf 9371981927318366765128) (lf 6241820741) (lf 6241820741)) (node (lf 2040053) (lf 8781397851398063046664) (lf 2040053) (lf 2040053))) (node (node (lf 116558702747794) (lf 1117002667811340360) (lf 116558702747794) (lf 116558702747794)) (node (lf 12416639143) (lf 1117015860944044072) (lf 12416639143) (lf 12416639143)) (node (lf 999920078253801626) (lf 1026940568519524438) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 7674611223571009454092) (lf 3326217) (lf 3326217))) (node (node (lf 6936696433977169445004) (lf 819749693805658136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869298094524989600) (lf 9150638997438796218412) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15772475619) (lf 134702523580428) (lf 15772475619) (lf 15772475619)) (node (lf 3424565) (lf 6494001593950499291158) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3424633) (lf 7674737338654227218470) (lf 1122313)) (node (lf 30239321546787) (lf 7822194192156302082076) (lf 30239321546787) (lf 30239321546787)) (node (lf 1695823) (lf 8412724209487914467392) (lf 1695823) (lf 1695823)) (node (lf 69826438291535) (lf 6493920521460625080328) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1140957193) (lf 116557292929064) (lf 1140957193) (lf 1140957193)) (node (lf 7449468971) (lf 1008900880973791272) (lf 7449468971) (lf 7449468971)) (node (lf 5839052823) (lf 16643981398) (lf 5839052823) (lf 5839052823)) (node (lf 16712130743) (lf 7674728314962298044424) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619768341) (lf 16643981323) (lf 18143619768341) (lf 18143619768341)) (node (lf 16644513974) (lf 864785692227010604) (lf 16644513974) (lf 16644513974)) (node (lf 1008927827197329564) (lf 1144050653250650198) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277077) (lf 7305604288900155785236) (lf 3277077) (lf 3277077))) (node (node (lf 14966595743) (lf 12885426200) (lf 14966595743) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 12214517814) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676901) (lf 1103490770423824406) (lf 15906676901) (lf 15906676901)) (node (lf 3342661) (lf 7231844337501482516506) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 828753601639006240) (lf 1204357)) (node (lf 123705863938193) (lf 15435874328) (lf 123705863938193) (lf 123705863938193)) (node (lf 98530627489893313900199942) (lf 1116992771199778870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 882796794684669990) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 9060024331) (lf 936857586492899398) (lf 1155211)) (node (lf 1400875) (lf 900805693153017884) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 954873077937373256) (lf 16040845519) (lf 16040845519)) (node (lf 16040730801) (lf 6493947543058389352456) (lf 16040730801) (lf 16040730801))) (node (node (lf 7674638256168252833928) (lf 954863185621057590) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681310224) (lf 981894675969933352) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8120868889) (lf 139653681234026) (lf 8120868889) (lf 8120868889)) (node (lf 1941693) (lf 8191020978444014092300) (lf 1941693) (lf 1941693))) (node (node (lf 14698111123) (lf 1035951068926492768) (lf 14698111123) (lf 14698111123)) (node (lf 1581215) (lf 8043735273822407524396) (lf 1581215) (lf 1581215)) (node (lf 9371954918371161129118) (lf 9372063005305799114848) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277089) (lf 8191093040436098662420) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7453250307880231714852) (lf 2483101701)) (node (lf 11208532131) (lf 128649974693912) (lf 11208532131) (lf 11208532131)) (node (lf 5436416069) (lf 9150639002936354357302) (lf 5436416069) (lf 5436416069)) (node (lf 61030076604459) (lf 134704134553680) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 774704907278172292) (lf 116557561364504) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 8486484168583169130568) (lf 5839167571) (lf 5839167571)) (node (lf 13651140118577370775602) (lf 7231862342004387381256) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 7748434236364146507923) (lf 1116998269764829248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3422855189) (lf 1026937269984591912) (lf 3422855189) (lf 3422855189)) (node (lf 104576584816600607743361050) (lf 8634085149367948017748) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3252619) (lf 6272613637970259607564) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 1026906483658555416) (lf 86322065875085) (lf 86322065875085)) (node (lf 21475368992) (lf 9150566939844758159404) (lf 21475368992) (lf 21475368992)) (node (lf 1013431976714698912) (lf 134702523547656) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326251) (lf 8191246162823429537812) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 828755801064947750) (lf 13221666949)) (node (lf 6778363941) (lf 1144040757645852696) (lf 6778363941) (lf 6778363941)) (node (lf 12175256455500754599946) (lf 8634031095177303195712) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742821) (lf 6051162634893771505672) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695889) (lf 10469212171) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 8634103132980131954716) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544200348022960848916) (lf 119860995244116) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523817079) (lf 7231916385199915925512) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238650343447) (lf 704523) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388647) (lf 1144050653250650152) (lf 12282388647) (lf 12282388647)) (node (lf 6510321755) (lf 1026943867054456918) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 7674737324360576057356) (lf 3260685) (lf 3260685))) (node (node (lf 8117414155484147122316) (lf 981879282806915096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570601027) (lf 8043645207327418089526) (lf 5570601027) (lf 5570601027)) (node (lf 15772442787) (lf 1103496267310956556) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 7674593214670058078230) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 891813892698193962) (lf 79790579942186610048679940)) (node (lf 88858040197222780681601030) (lf 8633850931400998748188) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 9150611986836148224064) (lf 7449747535) (lf 7449747535)) (node (lf 110621361574202983892762670) (lf 7674512142180183867400) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 2214731785) (lf 125351036780555) (lf 2214731785) (lf 2214731785)) (node (lf 1450159) (lf 1144008871808172072) (lf 1450159) (lf 1450159)) (node (lf 65426780905495) (lf 126458467762266) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050661371723958) (lf 8191246156226359771144) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 2214797335) (lf 116554004594699) (lf 2214797335) (lf 2214797335)) (node (lf 1548443) (lf 9150449846254446313516) (lf 1548443) (lf 1548443)) (node (lf 69825498701915) (lf 9150593986731289870426) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 6051252713483388846100) (lf 3277079) (lf 3277079))) (node (node (lf 1302679) (lf 1026926274868150296) (lf 1302679) (lf 1302679)) (node (lf 11953868501719538221060) (lf 126456051843126) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 65428391780423) (lf 134702523744288) (lf 65428391780423) (lf 65428391780423)) (node (lf 3260743) (lf 7453223280784909303834) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p39353 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da606a87690ea2020a917c61708591dbe3b780d4a45b18ac1bd522b80ce05f40b352298b5a4372913c75110251cfe033873ea44b1d9406a427384e60a02436c88510da1afa911c5a50951488602e8152a373019c14a803f00fd1f3e3a887cea31f169425d401382fa03fc14b82f100251eb62d684a88027019c8dc883b0f5a09fc0098007231d46e603387550f0246e28d6d1ad0505487e15d832ca43b1df43c45197803203548cb873a8f7b20ec3de521b825a4866038820102dd484e038812d24251fd643887f4a42f0904173517f825a45fa90ac071242707cc0b748038fc6200a908c05905a6483e12082688ecf1d9c06a50dd81aa12a486e8764a41b043c19651a3847e468a905c07103fe05b2903c06701ee481a904c70106f5481e0548081240b1d443ae52038abe130c2bd853aa40315ec6ca517780e645da151c09b054547fe18b83c2a3fb1df43ce51fb8c4a09ba8fcc06f00a245b28fbc8190fc61d8a213c075091e0f9421351f58f7a20ec3b051c7813e043c16b91c6a3e721dc3f451f190ea47a255ed1f1028a052455e51f19462052c4e151ef85fa0a228f6c70323d71c5443a888511051ed643487b482e301c40968170a2ef0bf48bb51e98dbe1c0a8f3c893105b221441651e58dca1c0a43bc87910ed478e3b680d4a3c312cc2e1481d910a2072395c6e90b021caa447c891111e459a3b9c77310fe1d3a8efc49301e5477624f859e8f4b042c3d2517f80e207fc8bf47b790fa1eda8edc06f022e116404851d98472180414247a990e21ea28ebc1ff23ab0d640b951d38f3a1d46438875082e701c40b951c980d60a5c8e451d180d203548d7816aa39f029423851cd8682458e8b187028177027c05d51cb80a2022a8e4c03d00fd1d6e43f875a8f971f2c18d50cb8d7e1c54865886a8e971d2c39551858bd21afc8c28840a38f016405b47b990fe1ee28d6d1ad0f51471611083d6a37b01ac8de51c383ca069c06a80ab0eca21f43ac51a981f60b0c18d47a5813e013c05b4747809e01440ef4743900603543a3876e8e731e943d687390e861d3440091a88ffb1da406a473f81aa1d943b487390e7e1d343fe91a9a352020a8e0c8710ff946fe3d6883b100146f611c8280a3770f8427e8424a37301fc0028164a36f014c87351b580a202228d9c0a5091a03ca8d8d1af01a946ae8d580d48efb21c43be51af8efa46b64388768a3571dac8838164863b03543b6831d0fa31d0c3e851a9801210823bcc87d0ef1469e034803f01fe05f48d2c07f22f703548bd874ca3470c24039835705111e2e431878aa343111c208519f84ba357a8cec09f0171462e8c587a4a33707ac0b2519990fa1e923c3c87f0f0d1fe643e87f8a32f21fc3b351958f3208428c9c0db0659464608580888f5704b40b6477f8efe218c3d5518f82ca01fc8c6c779231721f43a651898f36461e43f8772a30b224443551838e861eb28c0c89310ab221442a517f86b205b2139c7ad01aa1d0c3b6426b84d60084139517d847209fa3e5c0d50f9645ee43e8764a2f301cc1849177847e0a22047c06f011d45d60398309047e0a2a8b9c07507ca10aa8b8c023006a09a286ac05521a945be37387290e97223c3a5888191021c528b6c113011145ae24d85a2a18b1b7c86251698492092c36a51678dbe452a8b2c34322c721d43eac8850fa91d2643b874922c31fa41de515f861e0ef28aec739101e12928adc6f70dae0dbc3835159a1f600da8abc24100b209b28aac6eb0e55454e10683bea2a31f943efc8910fbd453e3328722a29b082c1df514b8e121caa3ebc7d7077e1d243f45149911e22443e95147868643f638a90fd0fad45160b0834ca2870cc48a0c27b069521be43786be905720ac448878ea27f0f241e586a90e3a170a89ec891105544ee08c832ca27308842e151378d7e20bc43c886ea26b1e4c899c8790fad0cae195832301e544c634c8722a25f0e5c391512d86060ae2895c6eb069544a600f8033081d449e02f8416a24b090c120838ca2470e340518241060a0ae2890c49b21e1447e0378115011144762b881f5044d446e0988152a1b70fb486d5119814a12541f68474a22f054c018826ea22b1e9443e87caa2270e441c6511181b6037c2cd510f872a1c8a886c0df01de089a885c075084d022e0378113011544263ff910790c61dfa882c4290c27182430986d4a20703940758036a20317bc87fc715108a43f643c8886a1f7090c12286d4a1f301d424a8426a1ef1bcc2cc50f5893e03ca879c49121e13db67b684f71f7d43c60fb859aa1df11e425350ed822607cc11350eb822643a60378088845f04b40aa4229845e036c11450e780de116404650e58dae1bcc38350e381da08aa870c06f022a023286fc06f08ae023286ec87d101d436e052849508d943662dc8722a1af16cc39150d3814a0f9c869459d891e01d422383e5085116662ce80ef0b314356037811708aa022a869c48d08d94346247844f084d433e38a83bd110622143f350cd8e2a20ac865c8911101432638185e9218f21d4421c885108512d62af853a895b12b425a80f2a18b1c0c39488732187224444750c1827a068285fc4c9099600da85ec6b1068142ee1238303052142e62af870d0af6130c29c4c45988a142c2878c48988b31142908c6497d742e45f58521182d42e6285850f17dd) (ReplayFast.packedGroup 6 0x4b9e2d88210a5cb112488552e38c1e10ba970c167220e1d0296fc48f09754756350872283a7074c39142df83ea475216ec2df05ba1c8a96ec11103aa467296dc63104d54b661f2910aa5af00d420852d5907e1dbc3a688030106002420f52d38dae1c8a8fec5ab09ea08448fe8166a5a313f40b55195907e4652967c4db02994b360d1815a8eef1ddc3a052cb87ca10ba964c02704d14b1e11c87b705514b1602c919ca58743ec13852c18ea2020a95fc49d07ca10a2919c101088a48ca95ec6bf0fa54aee02990e8a5730d241b852b787960dc295ac1c923394ace027919c85cb1fb438a42e185ca1c7c17052b18e660c341dc52af821a02ea956c03104e14aae2fc8412a5530eec1b952a783fe05ca952c059254704448ce52a1822202ea94fc3e508254a7633482e6a3eb02a48fa82a4a53705342818166a5331d6c05652978236089a94ac71524fb1fb41df5261839e0744391525f87d60fa436a524183da20fa8cdc07f231a466a91bc72300b248da05cc059017148de16f80baa46711fc252522b869648963ef87d2a40f014487451d9823612ea8dfc12d02dd46ee3a7875b015546d60be919aa35b015c0e480b8a34f00cc0b75155a37e1082139c06b04e5447603591ac8e971c243a5510580ea44123a1c4810e851ce60368738a22f079c8d350c5820649023d6c47d0f59224603691d8911b120c8dd488b812e481a444c7092189221e2ba911c910b017488b487f83ce49f23b5c06f0ed521f603a926090f301d492f487183ce48aa009c1e7002521be23d923290d7025c91b486980ba09a2433c70922a9020e033808280ff019c03f408580ce0212040c0670101021e03380868c931c2c32446458e161912323c70b0c8d190e38586428c831c2c32045418e1a150229ec70d0a7914e63868538831b02640c6427f80d609fa056c097015902c604b80b0854b026c152418f8132063a0c8c0990321108603684208153025c0544461813a118220fc06d083d10960368424884701b4211428580d60a12140c06b05010a0e035828282d701a40b5416780d2059a0b4c06902d10596034816488bf027422f4463813a118a055c097015502be04b80ae8553026c1544465813a1192393c7090e4d14fe386853e8a771c3429d44b58e1a12d2394c7090e511cb6384872c854f026c153486580e246d2431c87910dd213e43c884e8fc321e43f0484590f2211242fc88510d51f0e44287c28f2322143c8473d90e21cf2412c87110491dd64388774907f21f4912473790fa1cda402c87d10bd1fbe43e88048fdb1fbc3f647dd8fde1f723e4c7ef0f911e5e3f78796906720fc419481f907e207a3cac83f0f292166434885890a321a4428484790d2211a35fc8910d7d214e44888529097224442547e38fc6219a41ec7e3107920a63f1882890331f8c40c47f78fc61fda41dc83b10c9131643184c49073218c41c482790c6209a3cfc8630f3d1cee43f873a8fe721fc3f947a390fe1e8a38ac88d0e29220e445871490d7220c38a481b91121c523a2c8870e291afe43586be898b206c26240198e8a00623a0c74100311cf639e80188e771cec00c47378e6e00628bec06b22f9466e094806923354a3e0f2928ea45f123c91751ef80e647ba901c70d24051cae384872aa25b028c89650d180ea4342236c0a508d902fe04f80be851301cc144446f814a11ba239c0a508e50a460398290851b01cc146428b80e60a2a147c073051d0ae605182b889d71b6c275442980ea10a20bac07102e902460378090816f027c05b40bd813e02f20b7c07102dd17ee36c85fa89e31b6c27844ed8db613b2274c6db09d113be36d84ee811b01bc04647078dae1c1a860c0a12181068605081a0885701d4215442d80ea10b287cc3ed21f14a4e02990e0a36f045c8db50bb80e642ea8b6c07122d94a460c482108f5701c43d5528f813204940d2818ca51b177401b47c790d21f1a8e4c10123914a2e1ca82e283b307cc0b9416d80e207cc0b641d783b21c840eb525980e207cc92c528985260c6a8b6c04f22d943ce2db90f28173027c08680b8a50f203c253528580ae054a217c075085d4a0e0fb85a2901b1f8c40652818eb21e1643e8784a4ff025c07d82c3008a02a293ec12302ee059293dc033082949e605081fd24b949de12e90c8a4eb08fc939c30b24ab01cc92a527183e603ca937c035082949b606d80df0b4549ae18386968a6f01bc29b526981da168a29bc053011914ce29b85332195499e24886a88ed718b404640d58ed603528c8c04f00de4642932c05321d5498e029911ea38703e48e1526188a2023292fc11d091e03ca92ec11d24b712440794089804e0084044525982da007c8b6409380aa024a3bbc8630eed495e15d831aa4ab184414552538ff21d323a1c067013a1d0c91852518fde1fb41e1524f8f0e1fea238c0a508e148be039844d245d46b68d680d4a2fb0bd48be524d823a491a925c80f095149263fd880790fe201a923c0a305f603ca3b2c06701aa1d9443e874d0106001c1395245865203ca8d7c0d5235e059a23ac0a508e9490e03982fd01e5490622084a2a47f474c10a523d8922168a91dc49f0b4548e637890ca88e312342385237807602b23b6c0d50eda20ec432867ca46b1d443dd523188f2019c1f09230a467019c918c43b0841457606a915d0ec9)) (q (ReplayFast.packedGroup 6 0x192c1fa846ea963206c42c8640a95f52bc4df8149157152be0a2814b145952b6014801b23c21042a55c8a3029622ea470c14502922382a54cf9909ee3d8aa53c073051600b407954a590ea210c2f354a38a7620ae41581b2a9430e3c391549f8d121be439a549d80a2023aa4dc4eb09e2132420854998b92179aa4bc5730b7d52560fa940aa92717441568654a923157c2bf8538a4f7007c93d40bf80b602faa47d05f20d618fc838548d8e8a44cc1a0518ba316020aa45c6ef0b9a432aa44c0a5014215bc2ab5487a19a480aa42c8750e054cbe332932ea90705640ef54818ce21ca27b9cf831ee6069c78a54678ad6519aa3fc09f003a028c016947d84de0ba2a3dc09f01460b9c170866f28ad51e62f49477908e1f62a2ec395013e028c193945ca8eb0cc40a28342a8e70cc41a15465872e027c0509464a8e305040ef546f9076478aa36cf7f034e3c329f2d3e50e2951ae2b58226a8d317242f45467814a02842c68556a8cb15cc11081dca8c70294050856d28c14516378914490431f744105359813e00ac00e80a126b2075aa30c4c70ab1517e00e802d04d1181e30386d4a8bb19b4173545b9036211c2f3545985d2515e00e802d04dd4cbe05280a3265d51562bf853aa8a700ec040920510d53ce60d581a51e7151464318894a89f1c841eb544d8d061aa2a25c303048e0a2aa24c2fd288545be38486610ce645ba126c24d049e1b52a23c6d5049e0e32a22c09b05de478aa21c23f0515510695083992339492624083e1084a4924232543f80d608cc39b543d82320f54196543b890a0f843008424a87318042115437825246baa1ac09d090620faa19c0fb020a3972a18c5ab0b623c0aa17c18102d150b63738728a8570464a14c1f501e5509e08c942583ee03caa11c49d0859223e4478872a843172486450c7a18e1c0aa0fc5c90bd95076a0580f301420e329bdd37b083d506e0c08f06a3cf479c29d541988da196aa0bc3710e0d505608d810d1e39504e01d80aaa82314d422f540f80ba0562a06c1eb02520632967c04b259d502e051830501e5502618482888ee7110c26d87730101501e09181291e111dce3b9814ca80b19b405d54038fce0efa8d7c069235d48d691a82a2a8030afc9ffc23905454ff603085f904dd4fee2ec93f98dfa1b529fbc0f101be0a2c010808ca7eb07e409a8174a7cf12549f351b183ce46c40b453f3a2661fa29f8c3d724ba170a9f7c5c70bd146162e39184a7db15c4391415d8ae213a20abc15d003e055a9f5c30507714fa626384e8a7cf0fb421453e58f2e06d29f1c66b0e454f8636b8417873219b4391440d881a008c20b53df86621f741a053dd8ada131c27553db8cbe4e8a9ecc6bb0bcd15062c28540a7af131c27746459102214c32253d5880e13c29e9c3310699191e40d88590c8d1f0642987c0a7a320bc9e7c8770e054f3635e8342a7970acc88953c98ba2194a9e3c6c70e454f162b793bea7871e5444153c187f213a29dfc19b0aa94ef62bf853ca7771fcc40853a18ace4e829dcc4c70aa549161909244a76f08142de53b587221c8a9ccc56127314ece346868b01e64eb425c85bea7631a3407953afa3e60efa9d6c21f043203ca9d5c14b03694ea61598654a74f0c9c35453a584820ae29d1c09d01364e6a9d0c099012e4e7e10581b2a73b124425c80f2a73717243235399898214fa9cbc06b100247048c187fd001e0a029cac09f021a03ca9c9c01f04d14e4602d919ca71f0174137538d8842494c041538b893607c49b9854d043e166a9c4c1f70236496a9c3c06909fa2234884816aa70b06ac05453838db209ba9c0c5d70ca54dae07d936aa6ff15cc0f0537d808210dc210937ba4a602029bcc43d088642429bbc01f23394dd609a816ca6e71534860530781524c1c1085371822a437e02a90dea6df17e420a856d09d54db607e936b808e02b29b4c05b01754a362ef928ca6cf12442d0461d806604c4099842f0c33186430e86d4a6cb1c942d1535d82324d729b1c5750e454d861f883ef0da9462e8c58280a6bf07448ce535d80ae4ad21e9c3d30e454d6e2478428a6b305642ba81dc85b70b6c05d535789ea059a9aad0eb03e6007c0b753538d161cd29a8c2ff02320f34196534fa24a09ba9a6c57b04214d2e11991b9231609fa9a4c47d107d43f687e8344a68f01c40ff80f2a68b00c40a95343879e1c8a9a0c03b08824ca299fc44501024cf63ab933b903212a299cc6a30e454cde1008174a66b45441de53338d221cd297fc66525fd4cc6332932f8d06195a98cc3b907264c62938c07124e14cb6227808ca65703b41125329a3760202352c6a50e454c9e2e385eca64b03c425d47618f7a1d84435532380364672990c05723394c56087805926294c7e0fa8224a63b0b648ea531b87724c6619a838ca62f0e6433682e8873f0e7c079525d85fe080c92e531585ae02ea989c20321e94c462d884a2a61f0f6c20f530d8d0a03ca985c5fd08514c2605593078eb61e6a982c36906c21b52981c49b085d43d618690f4a603126c21652ff8ba2196297ec7750eb94bee3328658a5f3474c10852f787ca4bd624d910aa5e7433485c52f18f0a063a94dc7510eea1df494d8080a3eb04140d5804323e9439e08b90e6a3eb0afc8fa52ef897e4af2976c44d22154bae247910aa5d30d043ea87e70779) (q (ReplayFast.packedGroup 6 0x5502727c30f052e54926e4c43100ea393c2218445215242c475987a38b7a072c8ea4263a0ca08f4218807500de098c6e48efd087e1e8c77a4dc980de10c421c84350f463bda480c88f23d11e8e75985c31ff2072e012801b0396054a20dceeb08723bba131c23d20ca372403a807100de16dc1318eeb1d1a559c7554263a0ca08f46e4955d086216cc03a806f04c6106cab8956b1cd210d4733441b80ea01cc03780290036009ca8684112ad639a473086a70d36554c3128e651cd6240472f4263886216dc03a807300e201bc03280290036009c04b82631da23a2475384350d4e1a6c27b817f03ce03e47678ecb1dae1044aa982f3091218c475b91b105860d24954831c84c710c42db807500de00a400d80271df610442f1841b1d5e03e4aa986a71d823b84119804505260b0c178826306361e8c3e6441b8862006c01484110b6e009caa986a70d36189474b84f7131a025c03780650836180475a8ee71d92079c07c82f105260b0c3e54efb8b6e01d403786a70d3650cc9838ef50c023bea983c07500de10d49838ee0a86716dc03a806f0d4e1a6ca198edf086a3b82a19c0a7012e01d4038806f00ca0bc4a1993071dea3a3c7568efb09ee05fc0f38489235e557c00a8424a60f01bc053943300ea01c40138435008e3a44757817f03ce55cc98382bb058621a4760557381ce01d403780250036068c0d3815b1d424dcc0ae556b81b2006cab5557180ea01bc6e184351b8153a614994e8aadf458ca39550d8052006c36d86d908253726218807500de3bc477f84351df23724759c0290036139c2074dc980de01d477f84391e0654346e480e701b216f4759822503964752943c83f250d55b6012801b0db60562818d02f087640c2ab4c0290036103aab1c6b106854196aae95151342143c4c34fbf80ea01cc83290769bd7111482b423d847a01d40378e7d1bd63a062228fbc9bd701bc03a823d1cfa37ac7df80711ed6036400d95690b6616dc0c088c10a0622ec9ee95631d0255aea2091d49d0301d47bb8f8703ae3a0478c5569aaba08f403780751cfa01cc7d386a71f5e0a5c47d423d887a08f2ab1c0e7004a06841c991d49d03069c451423d80de3a04218950f00de01c473695632ace39c211dc23d04761afaab3c17f2acb13dc46055638b6e558621c8e7eaabf1ffc8e091070ffa00340b3555d8b4a5512aadc02500361c8c1cb8152aab31f643da829aaaaf1c942d055558b92197c2f451c38132470aaa9c5f9271d40ae3ea83469fcf3f9c0be902aaaa310dc84d52ab8052006c95554fb80ea01cc83486a729f5553e2fc94f6a647036499152fd83564bf27fcc02900364f8c2084f359e6a3fe40d48f449e6b06ac0d28f34aa9b0a5447953e38db24f8aaa5c07500e23f340bc8f86aa931b7c3935547852a22a2aa2d5150a4214244c8553b81d600a4a9d554387c2117aa1bc1eb286d3a6607480e71d3155061e283729d330f141dc4e6f8faa0d0272ece5b1ce2395c0d38e6e9cb7396c72e81a91d31396e0d581a51cb554fe12f86630bdd54f6014801b0bea104297ec0ab25fa0532a9dc66508dd54e6a978eeaa71b005c003938caa6f010404084010fe61d3aa9ac395064e0f5aa99c4411fd554c621d84411f6d260e73e84331cf523de4c188f6aa5f10ec2209098aa5b09bca95c66f0e4509f68dc874d04fa20faa94c07300e206040c48fc6a5d30cc4974552789ee3f3a9bec3db26f924ee12e893aaa4b01d4039806f1da2548e81b829920c5419603a807300de10e42228ed0a07701cc0378ed320760a648324951aa4625442818986aa47140428a894caa434af41a0551fa8ee0d02a8ec7cf0635546e739817b1d0d546614b81871f25545e745817b1ced545631b950eaa2701cc038806f2a263a240c38f64aa2701cc037818102f639d2a88c07300e201bc75b81811f9d543ea879511130e148c4a655118a1a14444a8550f918e22d428488c09307260c13d891e9d2f01d4038806f1d223a1c74b8e8b120318041498900919b1fcc1ff48b191522334458550d80ea01c40378e9509ee3bfa759c07100de3a54460817f07963aca491c98d124609ec47c550b82fe3a323bfc77f02fa060c7b4477f9f0605e47e5416b850a1dfc0b5550990ce541e1de87ed1135233613d88ccaa0b15d420754ab85960cb2470c8e12955244e12c825d1225540e2b78722aa0301d4038806f1fd23bac0be902ca9ff01cc0378ecd20c20a6481a5041852e0a54820495591e2246c13d8954a9fb01d40378eeb052a4122a7dc07500de3baca7cc297211553de00d802704dd53d6318826ea9e703ac06c84baa9e3152423654ef8a1e142c47884b311f553b68748021051153ae3a987ff0876107c0048080a9d30bc413947398e720a02128c6cf0da60942a73c1f902dd53961ed8435083d538e563850b15a9538611994df85f20a02a6ec57509d1536e25192c1a582204aa6cc04f2975535e0118029005e00d485f84eca9ab11e422f83ff0fea2022a69d1030851534624e8428a99f185ca2154cd81de037c11654cb81be03743998696a9930f9c236480b88c219ec41d880aa98f14d40c854c583d604a40b554c380d207bc8f154c187ea1b52a5fc54f21b552f609c8174a977042c04654b9850252dea5b87ae8f7f0a943df94b78fc619eaa37d46f0cf552d636a94b38932) (ReplayFast.packedGroup 6 0x228416b954d202d228606c801b01751d8603a803d1e8a03dc3b088a10eba02aa450c76100ea3d1407b80711f9a048c03990210282552c01e84310ea21dd48dc814d202e134c95586a7205e1104819476180ea3d1479a80e901b201d41e48389204e487c0398075204208e417a80f70ec20a8a1fdc1cb00ea21fc0399021028222ecaa591c905e21d343db83fb11423d1479a83892802409a450c1cb117621fc03a83fb03460504aa58073204247243aa87d105e20a5c08080d90036495c05b43fb80ea01c47e681230282552c039902123921d343a791870eb6040401e843100ca05342699569205e0fec0558ff91e8a409c9089017114250fa43fc8bb00ea01c46ed8e8110fe231c0f384451fd9231e45d81cb030603fc01e807500e601c446390771fda425409191c9052e1d3473387790b4a268443848c79176072c0c180ff007a10c403a807300e21104aae82110f3a1d443ba807f1c9e37dc8e48fdd118e41ca6fbc07500e242447f188c7a556048c269814c90ff3a0473488bb01fe072c01e80750282036403980711eba557443f8e3b20d23fa446381e71cce15cc9bf923729f921fe7af955d117611047ae8e811cd2072c0c180ff086201946fb81e7079208443ce877d257221fa6fbc07500e200a400d8df71fd6541499c4f5f9eba39a46ed88bb00ea3934218802900361a8c22187232a0a429a7aece811176072c0c188a29d03376c45d81cb030603fc06c807500e6006c0d181ab034a3d7483b8f5f201a02dc15d8e81238e0b3c82b9089237208cc17a92349d0301d40399077212a3a048e4874d0f6e0e249ff90889ebb111445d4e8180ea0bc417a838920f939a66ed87210b86231e45d81cb030655144634ddb80ea01c473481e703ca3f041bf8e6903ce01c403a81e91fde37dc45d81cb0306050474085b31bb655ac0f088a29cd310c407580d91cd212ea727ce4f00ea54947adc295208539a645d81cb1eba1e747ad8e690ea2060c07f803d00ea01cc03890631fba048c94d50639cd2060c07f91b920c6228c2b9956aa0c701d400d8027270638427adc8bb0396060c0a08f5b26fe376c4514f5b9176072c0c180ff007a1e743a8807f0f361d6c03a871f0e361c847ad9385057653ec83190871c9e54948dc9042a10f006c964506381d203649a1832c9eb701d40398f4f23921a9c7ad4f5d8b4a22ec0e5818301fe01d41088e691e6a0dfc6edc0e70346009403a81cb117639a479a81a10ad606ac2188ddb2a7a110c7ae4ddb80ea376c3914e6983464c8a45dc1cb117639a27b5c1ab1ed53fe604d82390e753dae07c80aa9d231c941dc4e6980de01d40388e9102f6230245dc1cb00de01d40388e910862419445d8efd02f6140c21f8ef51cd23daa750d3dd081d39a6037807506fe3a84037807500e23a4409180d900360e4405d8e69008606a4a06814d1f5f1dd43c44f6b9d6a01d40378dc30282006c39195690bea526a75ac029003615c42074ead808603e497e48bb839601bc03a80711d2241947568eaf02ee0504037807500e23a44218801b09ea143c2818eff11a622ec2d9863129353ab6037807500e23a442db84f51dfd2686284850f2a2a2682741cead1d6210cc7574e6782fa4be403f4987858602b24a8ce750c023a0a47dc819094d1e8e119827e84c706ec8ce423d8fba0d1a0e6c1cd1dd6110c84c41cd887a10d477441cb839610c4014801b039a15cc2b8840f004a006c0ad807500de08f473e84431f6d08f621e84351cf5073674081cb047a261c3d181cd11f6098c218807500e225442218445214e3fb427384f512f923ee3d1843100de254421e843909e610d44be84e71ded073607380d9039a089a3d1c025003615cc2b88154839708f40e58579086216eca8741cb9cce10f411e8e810af201d403981cb1f4e38843d141cb847a3a042bc807500e2072c6fb87a31ed5072e11e88fb1cce3a042bc843100ea3ad47d7937903963fe275ace67052e3ad411e4efba2ca1c0a773c101052e0bc441f91af0e9a001403f4eb589ea23e2733ce671d0310c4a794e67847a399c2bc81cb2ada47520e5c1cb0b79399e11e843100ea01c40378e7d1cda13f421a8e7b00de01cc73a80751cfa00a400d869b08223a0c3128ee691f723ec353898780ea261c21e8e80930f01d403795611cf923ee11e857900de009c75a8efb0b76399c0e588fb04c613cc21c89870b563ac247dc43d00ea3efc6f5829511f2142447d4efb8af210c407580d9039616f425d4ee78c02263276bc43d088a427a75ac43100ea4ce4a8695710d4e3ad2764c4431c893ad621e8e4d08823912131c57900ea01c40378eaf28623a4427a8986847b098c21e823c9d6708e41394e99804a006c1cc81529b93198c12f834728ee17ba11ec23d04c601d403880271b923efc2218445214e3fb4aa981812a8e415a74bc2f52379399e16a88689b93419411e82631b9216dc733950129f622a2735c2952695399e131844320ca08f46e485b70b66009c7338e6b2aa652b47278631120e53bc47c4e6b82021a6c2db85b301d601d40398071005240bc7f590731c8a42ac0be8013052e0bc4ab591d506923d7474c803b0b1a0df403f846d210e1d34852863f258d399e34d86a700ea01cc03880271c664de48318fe32052425c8ea9553295a060407f82f9208618c414a934b0692)))) (q (q (ReplayFast.packedGroup 6 0x1d2aab3cae5190e082cab352c7814a00dc0a992c693ff27fc54c559f81de0ee2acec6af2295566e2c08d56ab33142c6b6513780460f9c89b5597872a4b4aacac857108a526289bc4ef190704bc0a949578396255a498c1cb12612f8e63a8c8318f631ac5f184c1226d564e019959180460562ac7c4bf10c556361988344ab0700a4ac1558b853e50c29cdc65f273556262808d6aab0f0dec70555858dd61ca2ac1c0eb08e9560608d81dcaaff4914354557d8e161734370886d290955ee8669398a9ab535444a55798a0a146c65a55778a2e146c66555758a2e55ce2828d60aae30cc495e9472aad71b9ca73c6730c922164a73556983f204d40d05137a1720cc42e69136aacf0ebc61f95658fae51caab1c70923e155862828ac8aabb36bc6c487092a99554e36f93cfa79e215aaa7c85f0e8a21d489995630e0555368669524aa8f1614aa3554b8dae1b5437b83b8aa8f107485a5545a2660d1aaa0c7d3068154f60a58149138d511628c9444aa6740ac43a5525898252429e8c4c129221b7c9e855238b0a5422a87c6f326a55436a7e9352aa0b19cc4444fb58afe240263cc3c323e61c0a62fcc791f6a317aa80c02304dd53f63608722a9f71264354548b8662522a172c2e5078153ce20e86028c9317343398648a9df155436293b4a9d714542808cb4a9d31f741a154e7912e1ca2a6fc2670bf5535643b91e8a9a31c5432387dd0d760d0aa63c33110c6215aa5dc1f1044952b60f880f2a94b1d14a51d13328e547c642f91f0a9371c2ca1887450c8e34f456a91330d76052c1a146478e16191a7dac5150a2e33627d9c6df219127fe10489fe9f073ecc7c185ad1f69525e0e588dca927082c0d8546b8a2a145c2808cb6a88b14542808a08a8831aa418386250d2d50e62858a26a86707c41154e038b5216c470154318e16197c2e48646a7cb052c9f246458e161912a15c5632945507e08194da90171214405536f80c24dba8fec1e923f9501608194eaa803044c04853ff87ba5352948c0ff25214e1e0f793868c3b127430e51f585de47d23a1c1030e85403604f900c9d9307c47644eb58cd23ad24c3c045130d3fe60358ff8a79307b4a6353bf822250129dec48928714eee07e80aaa7470bfca154541898615029c6c55f27794d0607e93408f5b041c3d6489185ee2242446c06d1119222e01d888aa46b15bc91a51978ada465a7f6c0611fd93efe23c8fbe94f707f453d538583fa393a748c10f1d213dae0218f6aa6f319a4a4953738cbe507a9afc13529cd4ac610192b0a6af0444a2042db82220b6a9a5c10d26bd4ce608a887c90d703dc43553238cce4f2274ac60b1d294c1e0fe9372a5bb015c96e52fda08a4acc05d52c9a39e11bc26392c787ce13ba4cec91104be267295cd1cf08de0fcc9df52b38042008c955c2b901e211ba954c71d0e6a1b2c94dc3890aa948de3008738a46b066c2ab521f8e3e1c748e4c19b238f1554369838ca37b1c742dd504581ba037c15c803508dd3b8e24f830701e53b0e7718ec3052e4112771c293052a3b8a8dcc25f058d46c61109496a32f066c7e65165847e0a223e0c66b12da19b432e80970136243c332825f12e20b1c3e093a2a25b09744765123908a17a287ac25b0cc64fba852c2fd051d4226018801f04dd41f611f828ca0cb1b4c1b65063a31a0202817c11101791ce69c68738a05b127c10187330b3d26ce02e815a91ab26dc4d9851b1389230e2b884ea917f235445f8505118540a68148561143140a65148563136d1dfe3bf8e8d0efe05fc7555027871a0b2c891501787fa2c6a806c06f021643d2805c04f08b252ea7f7c10b256508be028822e9fdb0b2c7f5c5f91fc709041364fcd898e15527e0c5db006d3efe1ee845e9ebf0ee41c7838c9ebb183ca684f5b848e44b27a2d523052e3d6a53dc4970a9e167a533ca6704b2097453d4a6794ce097c5384ec9837a51ac0d0441782320894116832d06d715cc20b4363814a01c41b5836322d21b541fa80369d6b0acc1714e958d921b0c36791691d270bf41454e91859e016c05b4e8f887e011c07e847b07b63a3ca7287fb23821fcc40983ff0a32128a747c43f008e03f4283850d07fe4eec2514e81813204a40f591969cb3141c28685131a8123e6048808f01be231e011910a91771b842e394a50e0522b619890ca9147171c3818875108621b438785e687f71804a6f41cb83960fec463843d00e201bc21880731d1210e421a8e931d1e54f445d86a71cb23a2c83288a31d2a13ccaa78e87052623e2451c07100de36d42db90d71d0a553c0c281ab1d0e228c1618399115939a62198f029ccf08cca7448fb842223ec3d04e4f8a9e06826fbc1e7020a46ba6f5c2690bf51ef615187bd2889376e33e83c91d21268688484249177543445d48c783960fec0bd9564917754f407580d9003612eca208eb50e4522860f7876189fa059a1fdc3fb0ec222ea43fcea121a51d863b084310052006c20885f91c9e23ca1fdc3fb1176072c43f88a102f222e2450c07500e254cc7f6487f8d421d8403a93791d9201d421880eb01b201cc038818708863fac839812323921d343bc84bb00ea01c47f590d90b6e0dfc854900b03da4d5a3b0c6a7086201d4014801b1f7e1d8420885f92a9a37aa3b0c4450886429a1fdc8bb039601d4039887f205a40841fd90290ec2) (q (ReplayFast.packedGroup 6 0x2e5a322c66117250e0e42e92ab049e3d6c14f95bd08ba0e0c82295611a3a552ca1886470c8a2b842e285cd0ce215bc0cd949b1b41520e1c9819b29055586822885d2556093c14f95672ba65582ab3c56f0336559aae9c45d2b870a7cadcd4311559526e31186cb0aa9411642e95b907064aac127949b1a390e0e82295c308de00d41f982b905f60c1c3548637097615ac96983830aa9570e07895bb865a53eaa4dc1a3053e1174ae195bb0ad6526aaddc1a3208a0a7c22e95c525a60e0c2aa95bb07e611bc07795cd891a56aaae2d4311a29570e2d2829f2b771174a1895c4ab73117442e829f2556093c28b81a32b7215acadd55b98a36141414f845d2b8650c4a4d85bb096632caa4dd56f2935559e22e855507e656eca7ad5e108dd4aae01880332555093e959824f006a37ae1fa83e71bd5093e2379103049e0904a3ec5fb0c66103a42ec85d0aba0e44adc94f507664ed41d886c50aaa0e24a3e9553aaa62a942b38ce0aaa715942b48aaaa9eb56e41c8885d0aba4b4c22e95532bb253d46738ce918962a941c887130ace338467595d30db2338c2e491e910ea21ec42a87ed0c820ef4338830f0d520b8c17384b92589554eadc885d08ba0a7c1c8855d25a653d46738ce9154a159c6708ceb2ba61b646719553273553d61c8855d25a615a4544d5cd156521761c880a52b72217454492d30a920e3419d83352ace5754a87846f0052008c92294f505c55756aee95d90771559e06d80ef08de008c8ce94f505d12a2654483912b722174aee9567076651f4ab28ce8aaef082c94a55679512339c5448ce92aca574c36c870b19d6338c32f91f0aacb33849f2c50b19b93e0ea3b834495130e44adc885d2bba4f941d083b328fa2a247c1814b2aea2b927c1d5752ace366a544c39110ba56e4aee93e5076651f41d08f8315122a6c28b8a9695130e4442e95b92bba4f941d9947d1f060ebc54486331566147c46a4a898e1653bc38a87ed0fba2acc1de830f05c6094c1a083310a2e2a22a3ec0a50ad65434237802901e6491425c82e7272a16fa7c1d3e510ba0e441d983a1075e56e4aee80a52aee51f436c93b506e615241c686cd067a4d4c39a846f0052008c922815b05ce1a6c9ca814b1f063142a3ed47d2aca31eaabbc39107660e841d780a52aee1b649da8549071a0cbc36686d126a611bc01483e7248a17ec1738253014e052c1a287db0fba1e5443d81b704162fec8f28d0caaef1c2c0a5947d2a965594a528c30a8fb145cabb53e590ba57549f2947cabc312342dd547dab720e44aee947d0ad6574c8e386c7033a579468e547daae6366a9f2d5d5072256e442e95d927ca2a4c3858aab0ad6574c36c94ef0e2a1fb49dbd3b7077d4f9638583912b722174aee80a52bc215acae991c70d8e1b640c5819d02965794aa5871527ca1e5c05381b105ce51f410295e2abcb141428d85bb091a12cc25c894d2839578e2df848d24895786aea8d0d2bbf141467755dd81ba03c4190846f05ce008c8ce55d9864e53ec17182e708de016401a919d01ba04449d391fb0d2d575628b939f8a0233da1e0c7970fda082c1c8911303160f049cf5577aade1c2c1c8871502961f741a3834304a60cbc1749113014e062c9f2556f8cbe341aab2cc572a961c2c1c8820b0e2a052c3f68797036e0f0605383c105cd552e32f8d1487830c3c1e054ef8cbe2ab2a73c673296152d61558335075a552a928c3f50bc12176adc839129de1b64ae9885d293e52d41d0925119c2312c5528ce9229a1fa443b8ce528831b843815251875e4944559814b18ae3434601820b2ac94946aea83af293e052c28b8d0917f63e36370956e90bb53bc36c95d30c6221743188ce919c218cc2908c8c90bb217468e94ef10ba1b64ae98f7d8c6655da42ed4ef0db2574cadc93b50a8e152436c885d064e53ec23794410066008c1fa83e70c4a056c2fd926b0c66094c16984bb02360e1436a86dd1efa2acc55a9505155d3df60a58f7d068e1f7443d87032bbd217622e95d9061e189442e95d51565217614f8f8d18ae34846868d1904161924928885c9f1b3e3414f86e129ce576aaecd4fb08de5104019802307ea0f9c312815b0bf649ac31982d30976046caee95d9156557760a58f7d2bba577e69086731a315776aed86731f1b145c6844f7d9efa3e340d38f20abb7145c68755d99556575e2908a9cabab145c55555d38ad64ed2a7dc48d29f55746267819f0aa9573e12e93eeab9b147c4da55cb8a0235a2ae4c48d08dd1ad63ed87dd103e1c5435a84deab8f141467854b58dae1bcc9698735070a151ca5a53cda79a137aa77c29f08ba53bc671943119cd53be14f839108ba53bc969856b2b8a50c467a85011a155716683850119e153be14f845d29de50c468e95c3ab765706282851b0ad616ec2598cb4a9df1174ae0856b29dd570614f95bb2b1356246c955bf9b4a14146b453fb866a4feaadec3ed092a11baa77c38929dd56ee28b85051ac250c46af55b98ade066ca775167a2ce49f693e889aa637068498d50cb8662130c86555b7a22656d60fd81a0ab671b649da547d8036009ca3e55b184ba56be38585c90cbe56b687f85e8a9631c2c2e4865f296156ae11285beab53082c1038a4cab4f35f42858d58ab4b029485f84e909d60f9c0a78036ab471b6c9da55478ce6551aad0c6e90b0a) (ReplayFast.packedGroup 6 0x21d40a2902a96ff19b45c549d7849e1c7438b8b7f16c2275ca638d1c93af093c5bf91c70e3a1c5c5b089d7172e2acc1d7949f2a7619740528deb0b92097c8b751c78e3a487c95c8499255145be55794d1150937ae335916f15592e5e3368b990e1654ec05283af293e19b432e8a75172a2d945cb8deb0aca2e428b7d2fd172f1c741d9921f27664aa25b0c6f32a1e1cd423794b307e615541c386d493af15a4385824f16fe0ebc335866d0e3e1c7432e845d0296220c3a287952266275c955916e93af052c2b483af293e47c4a1894b1053e19c48e3873503160e8437981b116c251cc10389d696ff093c3368ae716fe2ac4335866d0cba15a4689814b2ac22e5a5bfcb7f049e19b4573929b08ba4acc977862b15654bbe3358aad04be2ad436f866b155a172432e90c8a56719ac556865d155e56e442b884521ea29aa94dcb7f049e19ac38e865d25664bbc94d5483897e1afa977c25f029615a4385823ca53715a4385845d103621641c1929b29054ace335866d029615a49594b7f96fe093c3368ae70e3e1c7432e8a75029615a4385845d2862220c3a2829f0f2a44cc8e3818b03624bbc1cd947316c94bbe5b9820713b12dfe127866b0cda2e4a5bdc5810e4d2b9e38e8ae7243d2dde38e939a96c3052c3858b7f16f62d845bb94730dca173419892eeabd7171c37090c8abd30cc437786bea9e7173433994f2abcf1fb43e487dd07860b240d58346abcb51dc1a355e3866a1bf41b655e18fda47fa6a6c5050a3632c2607c11926560cb256bcc312baa2f2242ec6d7294119063798734849f217412783a11bca2b5c1d7949f0c822e9c6a68c0f1eb6351c12f85c728f2574aaeec3312bb357743ec83408c8319141d7845d2bb2190467155dd8b92211c2f446418b922e2c5fa864119d15766322949f19c617245c58ce517ea570612f94d18dde43226f5c6ef23d9379656f94d095af21741278deb1bca2ac422e83af1bd6527c56b8645155a172453a8a851566190612f83310de619041a04ad7955a570456b86e1155d5706322870b0e8a44ccaec8a749bd715bc1c9950d2571379612783a1075e21746f5814b0ad2344c7ad81a318022e5ca39825f14fe1f742378715006a00cc011827102b63792a63d5c12ae937ae42e824f075e11746f594c68c8319043ec54c78c8a1c2c0a585690e2a1f74a6394b10ce21cd437994731805531e0a5916ea3e351cc5b5516fa8e62ff26f5c6450e16052c2b487150fba51cc5b292ab14fb141460c464190b21cd43388640870317247d9424f90ba29f42ae8deb14fa2174127838119d62e2c673855d22de33a436b92d3294229fc23783f306fe15528b7cce304be17243898fb2870315741c08deb8db22b7ca5094d0870347242b48ab515621574388871308ba2ab42e48deb15661b5c96994a114fe11bc1f983f50aaa2a9c1c084bf0dd21b5437b86f5150a531cadc4deb8ad22ab436f8ad78ad229d412f85c90e26432253eca7d19ce29f442e845d0e162b5c312863119d62e2c330885f103621d442c838323d2353a56bca7d10ba37ac56b845d0c8a1c2c40d8859070645bc5418d490c5635128b7cba90c562e926f5cdeb15ad3df667195d517e92b5e5d58d4b1507097cad74a7d849e47247be8ab110ba093c8e48f7d23e22b7c23786250c622acc36c8a7f294215ac53e8a8322de145c56b4a838a2e2b6a53eca832a0a29f2adccab507062aba8f8c85d049e3df48e495b923e157665568a852bab097cae9c331068156e638594ef0e8a211438a87dd155a097c95584db26e547c653a91c98ade0e4c8e44f7d90ba47c4adc8adf08de18c468e86d914fe52842b58f7cab7321748f895b8a9830fcca6055b98296559e5cb8f5b1a26558668f949b84be1c2411ec23d0e2947c642e91f115be11bc318862508ba526cab04bd397b60e0c5e955618e162e646908d190cc2206c42c8382a93718940a5870b2ac2198438a881b0fba2164a39845d2ace0e0ca4d8bfeaacf526c60255618db229fca50856b0a2e2e42a4dc39b14fd47c6127885d23e14e6e25985baa3e347c49cd814b2935534653f846ea9371c2c322881b10b21c543ee845d25660e0c95594839a2a18ac68852b38e16191438a87dd25654e6e38586451036216422e8b9b17320e0c3158b94a3e31c2c32287150fba052ca3991f10e4215241c6833516ca4aac5fe51f18c8a47c4385929aa5fb141428b8d5ea5371c543ee814b25360d1c28d825f0b7612cc64a52b39a2e4aae12f8346a537052c28b834704be341a8f8cb9b1bd71c2c8f886458cbe191256fc035004637aa53fc0f101be56ea1c1c5cd0ce61902127c85d08ba0a7c955824f070629fc56f4ae7a5564acc97e948295bf1c4c6738b8b19c617249cd825f2246215a53fc3830aba15a453f8ab1151b0e4c0cd85550d8a1c8a53fc45d053e217497e92b32556093c1c1855d0ad229fc9cd885725fa4acc955855d290644cc2b48a7504be13641a34a7fa9062ab21c1c38310ba4aac1278ce7053e1174a188ce287072174955824f053e11741c1929b293653447ad8ae714fe2b7c384825f07362a349efd3df0e295346adc949b8ade066ca5086c50aa94a6e1c1885d2556093c94d8f5b0296344c1cd90fd972e347c600825f0e120cc487e529b853e1174385814b28621914a6850458d8a4a6a7adcd130cc6))) (q (ReplayFast.packedGroup 6 0xc3c31985fb059631145738c5e97c7299c12790ff17c5433642390f4990f0c5c9744c698dc21b8c6b74be394ce0ebc1d082e5049e473c9a986cd0dba2f8c239803501e20ae422e8c690e3e0e340c58d1d0e0621d441693991a0131a653383af07420b9412791cf26a61b7453f8be3a39e19b4a7d830f2b7e2f8c643850518d12f8e1de87e910ee1c0c61f8b5d04ba4ba2573c3bd0fce1fa441688770e06366c6b990b91b110b9653383a1049e2f8c57382e50db219ac4eb8391276a473c239857301de4d4ca7d803307ea0f9c36681a1204e17ea573c24f21fd0b961278be308e2299c8e7847301e200d401982e505722b9a622c7210ae606841c64beb897e356a573d1bd26a61b340778ae703420e3439085ba95cf0e4c2b9950c85cb299c12791cf075e527c23993530d821b345f1803301de11c422e866d276a53ec2ae8573061e0684889829f05ca50c463f850518cd0b96385943115ce576c1724be394ce093c8e7950f17c5275e33589d697c7299c1d090cd0cd61c2c53383af293e093c22e91cf08e64d4ca7d83f507ce1b7418786330bf6094c5f58c4517c52fae9748beb180543fea8791ce95db097c12e8aeca19b299c127845d239e11cc07893532a1e00d436690cd0cba1c7c33682b9071a062c87f85172bbd43fea5a870b2af6340a866c24f14ce473c1d08473006a008c22e94fb21fe433294dc1c705d143fe9a986c10d9a037c078832d296a0e449da857704de43fc8b7d58b05d143361d783a12a1e527c187870b15ce433287fc391038e0b3c1c650cda96a433c63b850118cd2b9eaa58cfd1a222ff426083312af9299e1278a670e3a473c24685bb15cd346e2b08cfc96ff43fca4c4ae794ce093c32e845d15ce347c38494b51a1655346804ae7849e299c866862b0cd61c7c32e845d16fe57c4a5a95f315ce1c2ca5a954d1a112dfe335871f0cba1c2c23991cf0c5652d401980ef01e2117468284c116fe0e6c602948b1a3543361278a67296a197422e929b1a3e4bbc8668d0a972b172438588ad16d12c8e144862294cf093c591847114ce45bc5ca92b923622ac25cacb23172a1b5c533916f276a15cc5584b23972a18c41278a67172a44648e7847301be123401a802307ce09bc31b808d1a3e340468993d1164616142bf8d609647415485690a91df2097421d8b22a7a30ff464c4b95a2de299c5ca824f08e250849e88ae4a843147c51053d18ae616ea977cd890a2e35f285ec7dd217943369e8955c972b093c533845d1a02342c68f93d11a39299ea10916f049e117486692ef172a11c495c838f236219143158a672a4a17242f4884110a656e2a92cae3159e2b9c56e4b9588ba473ca5a8a7f0c560e3ca928a8317362e3c5738b94aa4b0e3caf88d1695cf19cc3738ae711261ca2866d4210dae45bc127845d07224ed42ae91cf08e603c4077848d093200cc31893a7219a15ccae1931aa19b1b5c9da855d072211748e7847301e203bc246849900664e9c31595ef2be257cc866952529ce3422af9d4e719fd57c667e8d071a2215fc3738ae71126559aaf7cb7f1a095086127929b28424bbca82c6d908e20e449da8573239e11cc07880ef093253ec01983f507ce4e9c98d82cb0bf55086127929b08e25084a8255ed95022a0c5705505a39e11cc07880ef29f600d401982b92a09579e2ae85baaa0b54141e685c0aa0b16ec39085732635508612794212a09571e42287e8aad7172412e85e8a84311748e7847301e203bc2468499006655ac38985611a062cac67e86df04ba5082ab5d3a70722571c681954b0e16220cab595c4ab8f558c32f95c6aa0b093ca8285611a09541694d824f239e123424c94fb274e0c3ca82870b10be1f9c62c83c32bb708142e04b7faa0a1c2c5bf88832ad70a7c419931b2732062c98c55058cbe345aa68c66111052b9e2e684c10e1620b442a886d27322b9c324529ba9a24a6ca828d0d049e11743128d032a4a15fc41988991a32559e33986e70e4d541628b86252a0a3422866c65f0e164332ab0c505175d54ee2c28d5eaa47096c8644bc195062f02a68c24f25361174a5a94d11a1a552c385954d1a055346a5a8517298f55bcab154b58ac2159467d54b38ac215946c0529babb634828b7c24f253645bc977cadf08e545be94d916f029615a4ab352b994fe473a959c5fb059653ea94dc24f03460e442398033239e03c4077848d09324e9c98d916f07ea0fcc68f929b29f60c3c68e94b52553300462a8d012a4633d294dc24f22de473c2468499274e347caba94fb061e170410291e910f61fb41e18c5495cf0a7c573521fab5e097457e862b15f102de08680b6a2df068c12791cf08e603c4077848d093200d401981a122de0ae453f838f0d520e341e686c7294217042bb516f849e11cc1f383f50066473c24c848d01de03c42b481a308ba0e449d3931b053e50c48b794fb059617ecae2862b16fe55ac688516f88ba15a40d191cf091a12649d38473006603bc078839126360a7c1f383f529f60b2c2fd8b7f0ad250c428d956b192a18b46884b7fa862345a573c18b065e0e324ebcadf14fe11d2127c9d719ce093c3368ae713ae2a9412789d70cd6338c5bf825f0b9219748b78c4b07362fd41988a15028a47c6a3c8342a2df1724593825f0cba0c5caf388490bd12cfe12c8b3e9bd7215c42293ee972f) (q (ReplayFast.packedGroup 6 0x2a5c366862306122c8a54bc38d060a0ae23a4d1812b06093c3a491cf08e6123401a803300460fcc61183a1152d308e2b891b1258d2a5e23980350046560cae18a9695f3343c2af8d04952f4e9c8e7848d09322f8c239803501e20ae41fa803301de0e3c88c845d03420e6c1c686cd16462a5c246849917c61914385845d18462a0ca7a95af2572097457c4c238e8a21dc8f487030dc2368a54bc6452a4a2b9c2e48c231bd51d268c09583049e1d248e7847301e2123401a802307e60f9ca7793530d9a2a5c2b885bf256613bc0dc8393071a543433682b8952f4d4c36e95c3287e2a5c2858a94a87f1c2c87f865d0cd650fc8f654efa30211cc1f383f3006a473c24680ef01e2093c36d94ef0ae216fc95984ef03720e4c391866d05724c62ae1c5752b4953be8c08749049e56eca7755c198a2157c62755bb88e615d401a958300465692a77c47307ce0fcc01991cf01de03c4385824f08ba56641c8931b053e56ec55594ef0c8e1ab48f654efa9de18ccaeb55bb8aba13a2a63c6df298d562e12f8af4a98f1b8c6ae51f18d7a522a3a4d18108ba068c3a4865f0b92473c23980f101de576c01981a123e20e44a6393530d9a562c88954c7a6360a7c32351f1a30256ea6bdd3530d9a0e3439084e89847158c2b38bbb184657046bd47498346460412791cf08e603bc01983f507ce0684add866d07224acc8f8935329f61b3436e830f204e17ec3a48c52a56703bc2b895c2a3e3068c07780f100660e4498d95db0cda0f9c1fa92b329f60c3c8f886df298e314c63cc20b18f14ace33692b2abb703bc0d1855d0ac6159cae18cfaab7711cc01981a3239e03bc0d083f3004600d40789583049e0ae4acc93530d9a0e3439092c6ab3311cc01a91cf01e20ae401980ef01be4c6c38f95baa9c7422498d51f1ab3236528c0d181049e47c48cb8ab2a3e3093ca71918123e156fe3a2948ba26621141a295bf0bd947c636d856d294219ac336865d1a2a2e642e4825f144605141cd8c03066247c242bc6e90b9219cc1c1841d10ae213c3015181a9c6522c12795db0db615b4a50866b0cda1974263870b0dbe46041cd8bfd0b922a0c93b8aeaa3031d14899918128e5576e2b686db29420e84335866d0cba345c1cd85c915062dc4372927715fd53d6385874510ee2a0ca208bd4a917093ca7a948aaabb017c208548baaba093c2b686db29420e84335865d232e549457386df291537ae5578a7504be37aaaaec24f0ada1b6ca50866b0cda465ca7a955cab470504a39557b8ada131c27483e70822017c27554f58ada131c27483e729e95576a9285671722097c1cd8bfb06620d043ec88472bb537ae6f58382a9c7093c2b6955d29c537969da866b1bc955763358de50cd6568aa71c24f098e15b42aa819d2ba2465ca71955d2b9a55aaaaec24f232e55eca7195ed29c6315c12784c70ada465cae88555033a5734a718d0d098e15b42aa818b2ab9538e12784c70ada15540ce95d1232e579ca714b5384b22d4aaf3c4c70ada5734af3943eabdf57949b9543faa4a17243898aa70dc650faaf3c5672a9b286c2898ceea9c7093c8cb957b098e15b42aa819d2ba25734aa686450e161d1442295db29c55536abd824f0e16131c2b68555232e1914ae8819d2b9a55346298745108a13a41fc8aed26e55536322824f0e161d1444188450f2a5534aedc6450ada131c27483f92931553668384c70ada15540c5954cab9b570c23780350052008c96355c381be5732adfc3f9028213baadcd479068d55ee336824f0ada568aab5cab30ace3432aaed54b0e16220c3ca954da302524aa92cd070ace2ab2a82c14127b9522e2e4943fa4ee29aa8c0c14109d52b9e687856715692b7e2b684c700c2017427742e58cd62b7a127c2e519ce2b9c172824f239e18ac318943f2a1e11746758ce50ce60e0c8c0942ca90b2e941dc4a6794ce337aa1fc65f19c52e9636b83350dee1b52573c24f15ce4e9c5d253d1a266574a8dec66123794e9e33591cf08e6123424c93a715bd4f3e604855f18152eae32f956a974b2b9c1d082e5049e44648e7847301e2123424c803500660f641fa8be3057233a41cd8bf50dca0cc42468499073603bc078838f08ba2eac3e08ba516461b341c681a1034652143ea83410686012438188730fbe0d341a58123287e1dc40bd814c974b2f8c5d24f7d84be2cfa5d5c48d09322f8c322839b01e21c2c22e8ba516461b04a50855d23d92e9638188750faa3df45d18bab25722e928dec57f13ad2f8e33693a695cf2b9c1728c4a95cf2b9c1d782e5049e2f8c33591cf08e64d4c1fa83e70dba17ec12994fb061e4ba487f8c1097c72b9c172824f075e473c9a986dd17c633a424691bd21fd2f8e3858be321fe197466f8a6723d943fea7d90cb861e1d225f1c70b1a72552c6a48d41182234b42e4855f21951d263a4870295cf093c57382e50cd6117423983f507ce2b7c2fd950504a633a467591e910ea1f5441683410d7a337ca488ce095cf43fc1278be305ca2b9a977c25d1c152b9e23895e715cd4ae636f865f279e0e0a87fc2e519c5431e32f90c729312f8e12782e517c6338a62fc4c31a592f8e66f8a6715cf56bc12e8b2694cf157c67049d787064604ab342e5849e117453383a105ca2f8c36c866b13ae4ed48e7847301de4d4ca8794fb00660fd41f386cd0dba) (ReplayFast.packedGroup 6 0x146451f54b1a2de15629f5d3eb07194ace01080312565524e018803509a1521636984cf152e00849594c898c623222a38c58519dd51ae06f85a0a8ab217c44987269b5f1c243858daea87f125c2374c898c663222533d4b514cd4fe637291eca55f076c95781dea7d3008401a840e9913322490f45cf8db2173c9fc4b618e162d829efc4c128a9251e0e58946a5e74bcc9284d4d8a2e3532979c5190a3a3332963c3310dca0d2a959c159226d4aa618b83bca4a3294c5088515146522d60e588b4a43f487ca3590ff14663964696521fa4a2353490f52519a4a35042878ca2a43f33342818d62a313473c8c0c497093219028b7c4970b4144de1c98de503ea076a87fc5250a16148450450fd8662300a85cc0d701c208b49ac50b7a16e144c2938cb0a16f282c2878a38a16b2efc9018bb6a15f0cec19e8036a15b157c50c4de583b6077c086822c9b531c343858d889b4f157c5fc4da185f60ae26cec6e30dca305a6c2c0f10b3535f60a69189042135ee1f3846e9ad714345124d098ce650b2669cd1d0cc22e62644c57518ff0e4c9f14c698cd64b4a62ad5070e512f6612c834096ef094c8e647c5aa8a1f125b0c7090e1a362a3e3c745103644cc3e38345058e029ca384ae784b2574a557c26b1fa9191e8f485bfa19221d435d8e6e83631ac4a8f419d849e1b6c0ce95830b7e067423983f507e6473c24c848d0c8e06c43368be3155e3474a878ba529f60c3c9548d1e955f06748e78499091a06c45f1866d0c8e342c55793530dba43fc62a4aaf8c8e067468086471f6a347a541c70d23d9298e85690b1086e3c0a0d8c19d08e6008c01a91190c8e117417282711eb6298c54183a1155e06c4680870d25e633d2557cd7d1b362f1c6c88d9d0c5618dc12f8d611b2e332c2c2841d20b12a0e7ad91cf1a1606c4541950f075e36245eb8da5187e1c348de4a83a39e11cc1f983f501e203bca428d1c94c7191c0ce847305ca3d6c01a91cf07ea00cc24c80ef2232093c22e8a63071e0e841cd8d0b036256ec0d08deb1a021c34440913d217235d4634857f0e95298e0ce8473006a473c07882b907ce0fcc01980ef049e56ec0d08d7b2b3106c62af8d00833b093c36d856d03620674a508b770db615b4a50866b2af50676127856d0362131c2aa819d2ba2465cae641b1849e15b48cb86470db631fc5b08ad703620e3c1cd92d30cba19ac5588d0b0ace344c510814521f906c612786db0ada31fc56b8b61232e191c557856d098e15540c58f5b1a162ac42b38a630e12220c3ca81b12a0a2a0a0d8c1b1028a28020d8c567036208245004a638ace32245ec8da704be298c5738a8294c705145314c7f8c8e342c68e8c378a1633d2573c7930f2e44cc38a86b706892b5e33693b4955f19ac6f24a838ace524a3a4c50b0a4232d2323c24f0c8e15c42dd848d08e211bc26383e702b9191e323824f0e9244648e7847301be00d401183e70c6218ac56b871d0e4215742ba919d04de123424c86370c62543c22e8aaf15ce11748b78a830e021174a73921e95cf2a0c8b78b9a955f2b9c55789e31a2219cc85790b5216e10cc64a4ae79ada334c2848d9495af1d24127847307e60f9c2744aaf998e357c6c795471af129fe12f95be93c715fcacd48578abe33f23a4c647049e1b6c2b68b61049e15b48cb8647098e155489b86db08de1d24315865d049e131c2b685550c8e465c89b846f0c6218dc36d87490cda117456b839b232e29fc2e484c70ada465c3858ae7186e215c4f194e7155d278e38589e3110252c419890c30ce61cac60d48578ace2a745538857155d30de6778d0910ae324a573cae71736097c3a2948b0662301256bc6470c6e093c3239197098e15b42aa8c23226e11bc31880f1033a104401092512909278e2e4856d098e1c2c2b3874529622b5ca458673028a097c4f14c238ada4fa256bc70b228d2b4612f8b9a94ff1c2ca92881b10b2345c1c18d108e9352849da8a7e8d7b097c12e8af68c8f093c36d91812b06191c2dfc57108e216fc8e7847301e203bc01a803300460fcc1f38c23258e13bc1c981b90e4619b415c8a9726321b349a94647a30211cc8e78ad1075e4d4c1d086cd293e1d245e983f3006a093c36d845d0c8e15d41c987230cba19b43358a9703161c2c3a28881226644f461b85c915ae35ac29f90b90d7a31fc5db4d6b977e57546134c379b0a35ac6c9464788e6473c5e983e707ea00cc24c848d01de11740d08c370cda444c354829f059617ecaa58646986f0f9c1f9803508ba0b9454b8c372a961c8427781410e161d14541913328e62dba568d18108e6008c01a9583049e570c5684647a862191c2e68da097a7340c2af8d0c95a346048e78499091a2f4c5f1839108e600cc07780f10e921174568931b053e57148c091cf093212345e98be301de11cc01980f107224c6c33683e707ea4aca5e9d181049e56ec5e94c7f84be522a5e9d1810e9211cc01991cf01de068456882e52a9600d41fa849922321174acc838f073637ac6d4870b103621645418bd2986f1c2c5708bcf1b2631fc6d08c370cc2082c2e6885f0e8a191c3f3913307860af4ae951bd84be4f7a6d4cd851b52364c5e791bd1b414e9e2ed86d495fb097c12e8afca57316142bf8d6295a32b446bf856315b12b462af856715a135ae85c8d6aa56717ec16586a89bd7))))) (q (q (q (ReplayFast.packedGroup 6 0xe846c64b5191262254610886c94932d440cd8a4896a32d446778a471a86471c6ad85810dd22f4c3a54b51a5662d4263ac07d1d792d466778575148e350c95e819b1b522efc6c48c7516a2309c6ad8c290b920c5c6a89160a57b33bc52391c7177e31d45a88c271852321a959ccef148e0ebc6c692038336471e1c986db098e465c8b78731288d42b62858525146d29265238bbf18ea36a46a18b5114922f4caa34da799de13746c5c51719d533be5238cef1a19360626e86d322dd33be523939f19dd35ae3e187e69a87198c32f8bd699df291c67444dd89ba33bc689cc891a0d33be6778c8909ba145c6714cef89ba291c6448d491912291cac44c5da3ee128a619c10909492f26aca86428f7b0bbc3de48839b52218c2e494871b11218e3a2888310c620cc9018c26955f2e746038aaf1a45137662e8a47186613741d795730e16197c5e48c6504be5582632c4d709b257ba5e4c7450a0a44cc5d795d5182d13765238d9b1792358c12f84dd075e30c226ec4bf0b92197c38583310de213744564c339a7e35045d08d251866172412f86e3219131766448f5b18ba145c6324c7da6e6136c1a34c65948e34745238c5d075e159438585c90e8a44cc632825f176e54345b74c65948e0ebcae98c0298bb291c9f28ce89867198c32f8ba6978330fc5b78c1f2566309a410c82109bd2be61fe8c92948f291c6448d07148e2be46854bb981aa20e42c34af995f217243858a4717820e6c1d08bb919f633bc2e4870b0dd2130c5c88bfb04be1afe198952089bb172438584bf0d7e21043e9937309ba0d125dccd8117722f2a5f0d4b31a852f0657c865f148e2cac5e08d0f18662e44677825f0dd216148a5889311361f543f68be1143530ce57c8a4719f52f06ae08bc097c3576c1df4bc198fa31b4ad08c64977330cc6b2825f0662130c5b0c6f1257a574a595c3af2b212be657c83a11b152be62b7819b0cbe291c36b839315f2131c8b791370de60504a23832f06861f6442386bd28d12be6a4285c90e160ebc523856f03360e4c8e3832f067a44dcadf8141040a0d0c3e987d50fce0efc62e8be118ca1bc4a414aaf8abe46f2523cc89155e291c6b4850d14b1291e6448aaf29a2344c57c8b610c8a2cac6ab850d148d2caeafa8cf095f335b42868a5a955f32245958af929a2344c2cc8bb90abe33b41c9839b17822ee42af85811b4e42b45c7816104be2aba6a8c33110c6308625e948a97731c241cd86d7184215d4a50865d0e8a44cc5dc8d51176a575460e4d518e1257ca614c25d2b1530865dc8c13a96a1404a774bb98e120e6c32f8745177257d45c68c2917ed2ee632f87090e8a44cca7347c784be0cc43e34af996560e6c68986d7191253445b08c130aea528432e8af90e8a35ac5dc8c211853097c9e84c1396c20e6c7ad8d511a761d142e48c291826140467c4d519aea14046a84c139a5e304c261886386621bc44314d3b8aca157c69d4c299aba30a469d950d86621bc4ac754d19a26362e1c9819b0ade45bc36984c72a1a2a5a5e0d3f5241600c419e8a96965753446448b2b10ae344c68b89e31eb62f046784b2b9912344ca688b2b1eb6362c2af8b612bba57d45c68b611eb6217c44995ed2be157d62af95f390be224c39555f18e56285a6c5cc590afe157c6268bc18dd21d2a595cd1329a2313c5e08ced171e2cac39583172a0d2f0657c8bc11b1557b6aa3850d165157766b58cf88d5f15fc2af838d03161d2c35784b4abb706141a355d18aca052411e55cd84be1f1aae2c86722934524ae947c58afe160451b46438b92190a163c25f0f8a0b1aa75c25d2bb953466899485a90a45baa23d447152d093e1278556a2df15bc0cd93c50ab2080c8b74b7f8e162dfaa42c4c72909529608981e0a91b09ec30252b3a40620cca6851c787264acc54b4deb892e166a689c3a11a25379612f948c9a2732246f28d131bca52941d78c891bd6157442b8ce317fa066c2639197066233c42ac85950de24b240a08a1d2bb60d0a6f5c3af0e163d6cae64de5ab8a322436b839329d615743918f5b075e5744af6819b238e16546f284c70ab256f4964846f028200d41fa8a970e660cbc6f583430fb21f5442387e722a6276450f825f27dd57b62e4855f1b4e2e3caf3c33104be5786a3c8340aba30ebc5ee8331189a1bc4ae889f72bb71f4c0b087df069953aea7595c599ea143451054618aea066ca3054eb991218dc7ad83af29d61c2c3a291330a465712aebd5d5171553ae3858f5b075e1d1489994eaaba32dccaea8bdca94b18dc1d794a4ab9b2ff45c995cd0e8953ae5c095d517cd52962698c891bca3d6cae894eb0aca1c2c50c8bf902925292ae8cf5b0e1a15943a291330a325712ae6cb2f22662b9aac8c6f3282d37961c9819b0ade5214a8693c50ab22a5c2ca8597067a11bcac88de4a4730cc426192389eb719147ad55c5943a2764aea89ecaa1b0084018950cab7f076c0ee95bb80ae0562a8fd51f193e14345035525aa4a32c42838a0aa38f15bc0cd91c70aad534638594d0ab37148c655559981de12eaac1c1392415551e10695e10e29551624b91cea30f461c3fd453ba27a14eaa92c5030a3a28e2a8fc5090a46289aa86c159255d5416386870b1a0152160cd856f07265212a7ac05b03bd53be695850d1461539e5c78bf92ba6096459554b59a56) (q (ReplayFast.packedGroup 6 0x2da2856c183140942563549093861a1a5a820c49b0851064e0c981db03e604fa7e0c6eb27a53b9e27e94369a87043c6a14edd88d64c8a6f2cee5212610dc84a4c218ade133c0cc8c211a7350fc2ac4c218ade30842aa846f0332440a5f5c88317d634e26d3d5d3244a4f4a0cac1950aa9366633586d907264d8c6cc4d9b829e065c89b4d998cd61b641c98b87243d362637e83370da9360601e8080901718fc4054c7584b231d251bca371d7a410481a4d75a1fe42da6b9c36d1abb04e436a4d4398be1aa219bc3371a85354602d92a098bf037406f8696946f28dc62f4d43867200da6a0c491097534ee0e588f09a630c2c1454d2380d63b9a689d2f324a2566c6a04cef89761aa2644c56519d528de14c82931d9927e64fc8a3698fb15d485f8037029e13aa3e2c7c5148a161451c4c6ba88a547a525ca4b18cb15ec5214c5fa0c2410476e4c5b80be056261fc7e1112930be2b992d2984f04c409986d493531b7c4d44c218ade154a605d1492b091bfe37f86d498132d5c13d8d9897c3133c2aa4bc78cd21b645e386310c664ed42ba921e978f1b645d6c66907322e1e2b98722873f5354aa4439d873a0e7a192c39901660c9417349df975a2e1c28889de946f2f1c63049f993f214144fc851f13f528a651485050a3e28da014c01b005201bc03a841508b52f5e266846e977f50845df49f998b6144c4fc4a299452144c6914bbb97762ede5db851d0a0e32da5e3cc6b0a0e280a5e0c51b0a4e289a4eecbc10a0a147c4ee4bc1973a144c4ed4bbf9a56144c5184b85977e146c2828b84977f2e742878b82977b55e4654850f1a552eee6968a330a2232aa5dbca110a0629024f3cba9176e141c4f3464784be191a485c1cb12152ed60cd8558974347e422d4b9f81ba036c1dc4b9582f239aa5b7c5bb0b8616449d64b6987ee42ba5b0c4b1097250725a8c56119cd2bd62b08bf894ff15846804a6585fe0ee2530d281281929262c693c4948f15e42e048818962170a29dc53b110126a637486eb183d1c9e37485850986479c39348d187fa326a467c3fd1921220e2608c5e8e9715d427544dd949a144c6af424f849e137468947498aca338a26ec4dd049e32242d3c52514391376644824f148e3452127ca47049e0cbc19a85a709ba366c5e38c2f04be0d042f6c7dd10f6479226ec4dd0b92197c2d3824f066a1b4c5c885750bda2fea26eccef09ba169c127833514921d245f088830e96097c2b08ba091071b7c2e4865f18ca220a3a4c65f0e922e845b48bbb0dca13045ca47498cbe1c2c53291bd1815169e127833d06761b4c52385a714fe15d427584e902a226a43a485250806233c46890ae935326ac4d48a61006e148c2018cd894ff169c677851719cd29266c0824e8b4f169c2ba8b5115ea172432f870b049e0cbc36990ad0abe29fc55745a796a22bd4127833509ba169c69d855f1491169e57a824f065e169c32f870b1bc92d46127833b0da6066c2b78d8122de4f142ac859516a2054423780292b492bd657a8a4717312bd6127832f04be2bd25a8c57525912bd632f95d8849f093c57a8d0a836306c42f44af595ea2d4436f865f0b9249dc1278b2c96a32bd4127865f0b922d445d786e324ee2bda5a8c24f1a1e097c57a85c90cbe093c1d78d9d219117662ec8fc095eb093c5238d0c94cb197c385825f0e8a44cc4228c7c910749dc59e474b9a622eec12f8c648d5f144c52a424f8d5e093c2af850b110629942bf8bb50dbe198c3a54a6591061abc285824f0abe1c345da8663237a35d41d78c1c91071abc127855f110615fc5324aaf8a162e32532c6df0cbe1d2a441c6af0a4a142c127855f0e1a369c2ba89dd0cbe097c3a29133108a0d1c9b987c78282220a35fc5c90cbe548a127ca65049e1abc57a86af1b4e1b7c38484dd22de0e6c25e850b0a2e169c6038d2b04be172435f424f8d5e1f1c36f824f24062d445de865f0b922aba5a8c25f0cc61f1c35786df0c8d093e35787c7049e2bd628585171a45093e357824f0b4d16be2c089008b4f142c28b8b9c849f093c2b2850b0b5e169c8b38c5a849f198c2b7819b0dbe1d2c2bc824e955f49dc57a47c79b4e480c3e386af075e142c6ae4a499492145c5cf4a498e12097c5248565279e169cae24a498cc646f428b8c088f8f1abc5248b510e4a1abc5b087c7173e14145d647c78e12198c3e385650a162aba5b0c393033615bc9f58203049d17b612f833106821f6442393c10bd92d466d38a658d5e292690190ac8f8f142cad38c150e1646f2357c6af07361f1a431c25f06622d82357ca490abe1c342988cef0aea291c6a183930e8a220489e88630afe1abc14f8a65031642d425a825f097a1ae48f84a658e1a217c44983932b42452c5db86b12b99218e5238a490f8e157c3868d4310c5220e1fc84f090c70ebc64587150fda454c53247c79492291c431818b0f8d218e2af870d0a62350c4418b5104be2edc26188629107350c35c85c9110635ca5a8c55f0e1a14c46a1874527a22f023e3ca471492157c3868cef0aea350c1c9838d053e1f1c2e48b5104be2dbc91c8bb68f8f350c5eb87c7187d2d462af870d19de15d45238d430e8a44cc5a895d316dd2d461c990fd2b9929265248cef0aea291c6a192031b522efc6c48d5b0b92308412f86e90736309c1988b510e5530865238cef2406) (ReplayFast.packedGroup 6 0x884a1b8db7a32236da19fc6d714821b6c513966509b61354a22862d067e28f2b32c6d91475494e92995dcab7f198cb3248a3844216f219fc5c70dc21c0c4518875067e210c2f54acb8db656fc565851f028a2ada729c443088a3922701cca302962a8a700ce031ca638023f8c7f90fe1394e2d585b11ca559e6081937aacef1b0c38b93d296ff197c5bf4dab8e2e1b0c32a86d71c5638747238e451c9618fc3008daa95971b5c36d8d2d02962b2ab3ac6e5275d4a7e36c86db253d59ce36b86db1466051455f567182922afab37c17500620a42b36c51f147556fe36d89b90296289aa43c04b2b7d292e38c86c501ca521c2cd47c58f8a292c52a548d8cd2175c32a484b8dde5232302c3310dde09ec5ec860510961f4ab35c12f270959a605982eaaccf15a48a34d738db60e649b143f387e6152c23a436d86da07fc6b9816eaccb097c0d8435f8daa188c8b4835eacc70abc88956619d8a10f482b52d780424b5a1afc30906be0a22b2fc25d036159760898226a917127ca45565b893e125c9c056598db249843379368842716b410946478dbe198c32356578db615b43914d7d8246079c6be56558ad615cc0d0560b8e3a1c8417354838aea582a9e7c04f29053cc602f84e89e5b175c9e74b6b9e5a2dac7985653825e04cc2aa56518aea13bab27c681270148de38d871903b53cb60d58f309ae306ac0d28f2c94bb35c452e85071a9d3fde24492369feb03dc0414f87891e10b27c2c5bb023616f27a1c56910bd3cce79981a9034a3d0a799cf3303563fda7bbcf771e313dc67b88f0e9f03008c0464f759eea069c7c24f779f0e069c7bb4f719ee2069c7c04f419e2e3c3c78c848904660f6c21a91549e633d040d28f3096d706a47fa49a584ba09645b54917934a097c48b5633807e58cab26c03f0101542e0c4950aac9706240bf8e8aac9306240bf8e8686bb0a3c145835d22d1591e01d80a8ac8b04a40b35643984e054ab20d0fb271d58fe094818eac7b125ca64563b848e4952b1cc75b282558de29881a0ac6b10440198152ac670a6403f563189ee14a2b17c447084d58b61f08481084158ae01d8080ac5312346bd562788ba154ab11c01f2c4556961008172a8d35694a348e76ac4b026c04c8f2eac4700cc208553f82ee3c527c1cf832a7d58863fb8762ac3f0e643348c2eac3b044c0f9822ca5cf041c9734303848e0c0c14455fbabf60a3c09c80ed02e9586e0288158ac33044c1165617892a0fb42174a958022005c13949fb93f6083410589b893f727ec1048a94a62310e4988561587ce50faad0c6672b41584e034806b069d4a2e336928aac2315ac2c685548b7f0c2c14741b18b7e1ab40d845bf8b7e1c0aa8ec1012a3a020ab07c479094909c60308270a73715c49cd43f58d9e15542ac83f5287d5146a28914aac1b125c23649e793ba279ab05d0bf09d15826a7d86850ca5581e4288896ac0b11ac2a956038ce22f8ab00c66d2941369e3758da6abff0ad4155824eabfb06fc0d0476980ce1da2afdd169051957e630b92caabef00f409281a501fe063ca238080abeb07bc27a9160abe7121ca7255f188f613dca72525b822e01bc101925aabdf044c2e155ed81460c0c07955dd89020f8420f55db888e4bdaaecc12503ca063a994c443265157362d581e92521570609a93848ee700f43b952d183de4b42adfc3db086a56ce26d83feab4f0444246919d004611b2ad2c18302fa3d9aad0c5d10ca9566e34186549f9b15b47e655998ade4b4a465c635119555960808082aa2b18dc49849918bae4ea2491c62f1245259ea8a95651322259c28688d2ab2b1b2c39893c4ab1f12241199154ab17193c2375565aaca259aabccad7049d55ce0a59472aacb142c29288c0aac301cc03886d10d920db2aafcecd0c023baaaa4c65f108621549f7864304a60a7c17153a98cd24ea2a91c61f1a61501623d9404aa3f05dca8f53cf8cca4f3a5dac56f1769190e32f8642a933197ca4c500d8406403275ac3911d69261e07d8986833315bc0cc427d80d609f28d5c06923555486034955eaa330a54a8c51558c0245541fd551f83ce45829bdc44100820202438c17d280a10ec8838871002a00149bd550d80a64562a77d3d1049d539e02f912902a95356379830d0e695346028808ca3bf046c8ef53afa75e1c0a9d8c68b276152d634580f2a96716449a9548b8602509aa43c0a1014a1562a42c5352a854c6605080a301c2038c98c5483821602ea6a9cd7719b6140c6a95469830605dc74554478f0e1d3aa22c51f0a362822a1bc39704424dfa6cdc5751b3600daa10c1e103ba04bca074d4d9a9a55929f5c1f503ad4f9633595b2a37b17548de53d38d0e19529dbc579276d4f461c98b86a79f1a0432a53c18142028c1c653bb99d2159468651bd8cd646f29cfd2390d5132266448d0ea727080c2cf52f386f628da964c053011d4af62b28c4a97c3035c071832c833306645f052b98b42155a91cc0f124714ace17d83010ca94a0602a808ea4ef036cacc519381da464a928c69d264548e606f832ca44b15d4a505203808e4eea8f8c0dd01e233ba8f3c0312725471e1cd8376a37b008401a947ca2cf059c006883ea2c3048c0b35153864e0baa8a4c3850dfd43f61bb9534a16f18fc1524d7f87e611b26add2b91ab616046bf50b58fae0d025b4c6d30da2))) (q (ReplayFast.packedGroup 6 0x509c23d80751c75390e2d28179007e11dc2588def1c7d37f60e491b4935b37f440582d70e6e1c6436d8321064e56ec6ff8ded030626b42e191e10b7a22d493c4dfd90160b5c39b86db064e56ec5e18dec90170c9c93d880b1c860ca419382bb1116068c36b86db06f6055c6fe8dec9c873934081880b0cda1c6c16b803f0dae0ca419382bb06f649ec72a80a90eba47043a88083052a386434e96a30c2e390c2fe862d1c7611fc99f85130845395636b837b0db6068cb4c81571bda06ac0bc8dff03e637d2726c6d7064e0dec9a64e3d89ee0cfa6fec1ab035237fca5d8dfc90170b5c36c86d70db60aec21886a70d3a18e42fe84451bbe39544058e250c2e387672684372d41202e14a94e10f4e1d6c43542d78db21b5c33682d71c7a202c25092370862110434e8e1d0c7148de16b8327256a49ea717c6d7246d202ea228e3d05960b5c36c86d70cda10c431c86a70d3a17f47968e1d1c5e395421b82f710163932a22c2d7256a1a9c6ef52b5864e1cdc71e92b505764d7607b9452a56b1b6ca0781871bd949ee36b837b1bad48de1bd8e38a3df0f7472551b580ae056a85bce470949392eb07863f1c8f204440384609c3b10c436182bb05965a7432a8e491c56392c21d82f71c8a5a6c30b95bd0eb2387472387b7047242da88cc061082939461a488909c7b0c9c6f042d7864e0b5c6f0c6d72b0d202eade8e5107ba202a6c9c6d90e360ca43369245248e027ca2c47378dae0c9c1bd8de11b26007c194873701fe03dc6ff92b51bad1cde012802b0e6e49146f0812f1b261b648448e0b007e1c64363871b0db60ca419382bb1c7a055c0ee82cf222538f6019801f08ee1b6436d815726ba08b40d18dd70b4a12c40548e3f0ec6206425484310882104c71c47379b2637840968df5004a00ac077873702fa4e8c6ff473781de37840968df5025e37f436c90891c16364c012802b00621c643628203274639042aa8dff01fe38f471c94450e6e1d3411987791c3246d41a491ee9c7b1b6436d927a8e6f364c012802b1bc204b436c90891c1604bc6fe93a31bfe03fc6fa8099007e019c0908033288a1d343a987790e6e48dc45083dd034e38ec71e8dd7085e44641678f2ca88b4dec9a6c6a71c7d48de0f591070f161e7c0b3934d031d26b66fe86d90db637fc91b81a5295e09744d6533f8db21b5c668825d164937b636b837b1bcd37866c98329064e1a9c0908033003e1c646f085c30b7607dc6f64def82064cfa6f6c6d90dae1b6c1bd82251c7e379c0d18103030e1dcc20a8e389bc31c64363871b0d8a3784116819304512f0e5e1833e9bc31b6484486d71bc22f0cac34d93803e0ca419396a697871b6436b8bc3288a14146c9825d16ad2f0e36c86d70db614042858bc29bc31b6419f8de31bda37842d88deead5312742174dbf8dae0dcc6df56a7a1d25a7ab52d1f709495a8ea25944905d15a862068e48ad3f1b5c1bd8dbe9bb310346ec529f80b64a7ab4ec6d90db61032b4dc86b1bb15a6636d8157044a0dec6ff81831bcd5a5e8d79521162b005420f4abb83f6444a534c9c102922aea4e5ca69139529be368864d1ebd29a6537820d041229a2537cb15040e29ba4e5c9d11396082c4d652b98b3e4ae40794b1795da2c5ab4ac11501255a4e08a80908a87150cb1e5667825a0562abbc14b2ccd4f562b893d492d75174abb824f0da255624b2c96b0abe259298bc09f01464c5a93ed27d10cd4ae607280e1014a028495c569185820afc7c95577871e4f02a36c5672aed3dfea368f6e9e773cec7f881a91efd5a3e10381451efd3dde19a93c09e7b028c050833522253cd60d48f3c9d733cd47bb4e65813e028c337968e9cbf3ae4b488e5f057a3992b48c2bf05823aeab47c39105cd5a362d0968b8ad61562aacc0a501464bea927c1a704213b66017801d08212236446924f27913ae67318eb905863b621a2d55906895a2612e9533aa6647a2b43c66d25a55a161cb93e2a9d7197ca7553a78df24e9aa74d499218e212435894e8ad070e4416782ff071a07ec07956818e26597ab3fc5d100660acc19e93a925fe444c24c819f08d959ee05180a525fd537e337840b29bd59ce15983911d6a0cce174810f2339050e1998143068536de36c8db6accb044c29b52ef908639be73786bb0bd5467e2a790f0a2c7040c0808e369efb1f3c18f4bc39a9209745a04b538dca458cae946bd8d7a2d4c5e14defa33e2d126dbc2d704d52bc635d8340959736dc36c86db15962bc26dbc6d90db63df2689c7f910452b2e12e8ba2867f1b5c19f817b030a2b2c6ff8def06b20dda565c33f1a26147c2928187030a05046db92ef288a2b2c089809123221b5c110966506f6375c22c84512c3b38fc7478e3aa88b1b6436d8d3d04ba2cf2977c113012259ecb404db7867e344c28f8525030e06140a086d70db636fc1bd8acb288a3492689c187030a05ec0a086d90dae1b6cb3992ef0292344c5a08d4904ba58746db821d2cfe5a046e08db924df0184937826ead0343a493280551c1d36de38c871b1b6e0782b3fc6db0dae1b646a48b4104ba59ecb3ec3cb1b7d59ee8c892651ba211642288e151d1e3842b0ec6d706f637d46ff961d1b7d4bbe0a086d90dae1b6ca22966506f6136c6ff8dbf1682352493292eeace70524b3956658dae51141bd8e391bfe36fc10f90dea88b) (q (ReplayFast.packedGroup 6 0x4c4c78f84fd1e32187cb5456c585ee3c841778f130c2239aa9f9d3f31e215a661818f10ac9b26b440c8782aa470a24018920aa9cb0bf4a24828f2d723c32a5dc47924b30f742304f4182d63c2c08384190862115c78b8f41135a488e02683db020e11ec036881310324704af894e508423c1c27985fd1e3e512c1008f11013608d417b873d0ede0484911817493430c2408b816b1e16079cb6090d5011a496c78b80211e3e0f6c14584fd0bfa26840b4416bac9a3c64a918f2124ca548c790816b1d0311ec34d8f1c82d7044c86f8f172d323c3ca918f212c7652eca728e8110023c1c8c19259069205aab26c451280105ae0b5823304fe0a4c932c69d1e2505ae9328f0c801f0034007816aa22b04241768309060a3c3c7888891256a3c3474b91151fcd0856b628214a447079cb58436586ca05d46aec1371ab939ae08e8f1d2d9203d408a8e57023a3c7408c8f0b1cd63c3c06e92231e325b2c145522382323c2c08a8e5702fa079c04d8067023a3c7407a80df01b610ec43884fd2c9a3c7c3a68757107e206417b8f210e66488c2d056cb806a037c21756c988f211ec78d96171e3139ae04d817d05ea0a547359117069211f423f8f151e3e3c84b63c3c925615b160be96a685470bbc151522988fa48a2b61c44d1e395a3610187330c9e5a342d151a39e2a468c78651679026203c3be9166a7ef114430b93f708515b0600e80a501ae3c6c04684591e3a11449888f18ad7f01bc08a80f2a49b0bc417a8f13249a3c42b5ed41508f611e423f8f191e363c843079616ad770fb486856b9852a3c541ad8f0ead633c541ad8f06a623531498896b11e255ade34e8f20a6235adc78f93711e2e0454083847921d2007c9888813238257c490c8f06ad6f041c23c85ad2d6b128c40991c109e65772b58d6b103ce0794b59cf0726be3c22b58d63b00da027423c8107107e203cb56c107135958ee17682ef05e20bcc7888f0f2c763c82a62c4331e2e0154218808ea6eb0a4c11982f108f601b408480df093e126478f8f1b013a4dd478581e90b5a20fc40794c50866437c78b54c588f6128a9bac09d08f601b421c94c5100247048c187fd04fe07bc0f683491e0e4dd4784566f887201b47898109053200fc041874d233259bc78782f1046648dc13f8f210692127c24c8f1f1e3650d47b9c1ef03da3dcc783566f88723c4c0848299007e020c3ab88190eaa1f443a687f92d5a17f4b578f21093e126478f8f1b2bba13f478383652cdd5abe789829902120bcca25831b057a3c42b56c477021248c478d84991e42160e2c184a8ad570f2478a56a782ea3c1ab50c47f1e41462e04480df08a200d488550eba216037c0464f23890e462c78f4e81ad323c3c178811300da437c78b83db24ca43ac0488f0d007211641198f1d08f60424af88e810ff63c243dc8f232d370e247885699aa463c841858611051600848755523ac7a548c789563d9b9a3c541ea82ff2b0f07d420b55238226437c78b94bb09120244218845929ca548c78e44a590261292a91d1c1102630caa62d5dd297713dc9aa8f068117007c04554b98206020a944c10909513f9e15e92889f970d6c78a458388761224437923108463f2c78d85831fce3c7a3dfc2f70f7d516617d832d28a70acc0ce9445892e0fca9f9c30326df0d5c78a534d8896024a759c09b1d654cfe78892c187123c2295ac293052e3c3472b9267912246dc78e489185f218042448109246e395c9328f0b135a10e44098817238220ec21084230cf60f641f084f3112148de08482f9052e487621d8ff6a317120423d8f1b1e3a029492d515d8c7619ea8aac2f100d609cc8f187cb046208e441d82bb1e2219ec1be83890c760e1454b50258006003c8c54ff9a1f23c6a7f3c47b1ff221848e0842107b2005c1ed8fe71e2d3fe60f182f3021211ec33d867d0c761c947fc84212382204c25485a5287e29ec0198f0903d63c1c1b281749ff30f64a1f4fe785e611ecb1e943f0a9e152c31d8f0926de07ac7868f071fce3c3c300829329713f9e1b28f609f970044179810908f601b48ae48918c763c6ca1f8f1e80f31224300823901360be4035915508421fec40091c1230622441a480791ec21ff27b9d3f51e1101e607f80791e163fe4090816c9ec3078c0b94f298c020f6c24484249e4708d4151c2bd05451836a62921d2819181e30686069d5711247ae4bd9a5524fcc5ec4e5581e64ec493393528a43149c2908a2a9c8716c42d4901a9c8316b48124e3d936e26f428b89c49bff198c5cd4d3d8a3e149469e4b6b96d63dca6feceab03023f2a6c9c181030e06247b04c6198c20b0415e8f2898c33c8c15f8fd294ef31840a58a9a93b754f451a49af935e05140a48a76935f276c0a589ae832b15bc0ca4bc39fce3ba239bc1032582583a16bc32705ae5a7c36b832706f637f46f38bc31bfe01bc39b833f242a2f0c6ff8df509ee13d40fa8e3b1c82126c6c94df19be2384471e8de29bfb1cdc7214bc3840a1cdc19483271bfa1b6cb0d8bc29bdb1274a91861f006a10ba5e1c7190dae0dec04892631bda47845e18e0a9c9b079c27b81689c871b6cb0d4dfd85ae0c9cb4f49ad88f64c4216bc6d7064e0dec16b480b88fe37ba16bc80b013e0b5c39b86db06420c9c4d68dfd1bda48546fa8bc31c861a9c2d28179007e1c6471f85bb1bde) (ReplayFast.packedGroup 6 0x409e78f878d8e665a3426785a288c73c3c17a8f1105f23c843278f1b0c760e2478480d3024214d49e4878d101a118a066cf0f05f23c8424c8f1b093a3c641f0849f1e3e00949268f1d05ea3c441788f1301a6033406581210066007c01590af07120df4784853527921e243c6880d08ca3efc31d8f17204e3c34119873d007e4dc472b524d85f23c8403d8493249950be397864d0da93d861ac8f60a5a307bc0f696b29773019c03a85a908fa109c03d8dcd0ffa20fc3a8880f26f64b44a0d80a507da125486d8531085e2ee40b98609003e133c6c44bb980ce16a4213807b177213d4a03c16f1e0d391e23f8f1b25a218fc1ee8e46a74f00d421796172d5210ac23b849b1e363c8478f93a71e1e091c788863f08a2112472b8f170b520f7472390c4a74f126c78f8477274d48a60f49228a74f10c422884491cae3c5c2d483dd00824314a0f8811052a201c786846104824ce631f8f10a44711349754e6b88fe12242428f1d1e323c6c0528878894301ec0b743f3852e55921b1cf1908620d8c2fe86011e1e512478692230f590d8e78c83db08f610c421091c110261eb2031c0a500f6125c03182ff2d7d018e05284970d3a3c842508f0b1e323c5c03d8dcd1cae4ce42fe86011e1e512417e92431d2a3c34031944b214a0a2c7888031006a39ac1f983631e0d4ce623d842726fa05f478a8f0706b25692250c4a102d6116a405c427101626b478c480b8862202c3d68f1e90173c5c2d884512672395c79080410312202a99cc4310b62081421384a1093a01d418784510c1e4b2c72b811f1e2e06249bd875710324b44972c0a526254b462138f1b24ab11e42515117893a01ec18096bf003a4ce27fcc09d1ff1439e186816b1e1601bc03d811507925b04a5a83b89ca303fc0c480808b9f173c0f4963d1e15173e21d8427091201b417b809b01aa20fc3b791070e9a200c2e78e510c023c3ca2490a51e1a0d2401f808329ca3c1c27e8b1525a1394604d82f70912173c036842723c6460c3b78803087601ec39f84231e0e53947878e5102e5173e03684270ede200c21d807b0bfa1cfc2118f0702de05cc19c81392d72173c8448f0c8f97026c15e87ca928b548420f48c7822e02420b4d2f50046439c01193391e2658ec0b58f0b020a0fb478d809d07ca3c5c1f7803300f6373478e84790b6210fc2518945101e20fc0f38f0726024fec0ba407b80f6395c88b843102d23c6407780db118d01ee88b807b088a3c728c5d37b1e2d445e03d8f1d03c607d478581ff03f6080c78394071e3e05fc27a81670f0620643d6506387ca4b923b0d6b71e25109e08181070ec105a621381688d3f10cc9874427a9da01ec78e81072c9a05fc34f407b80f6395c22c80db012101ee03d8f0f00d6078c0fa81ff03f6080c9d38f0b1e0e3c24a038f1f01fe0264831918b1e32445c35384271e263c5c17882970082469288bc48b09063c8488b8f1aa31707ec784809904063c7c0ff8f07274e01ec78781e3090e13f469193f2a0c710c4229844d1e2e3c6402090631141445e1f68f5ca2131a6c7904e4d82024fca4d0c10502021d86785816b1cad1a7e0f181ff03f6080c78394070ec23c7a044c1012c6501ee03d80ed222e3c5203dc07b1e0e4954790808922121a7ca7640899e0e05ac785817f01120d2492a8f211e0e036c076918b1e3226842fe828b004200d4726808ca31703b48c592658c2e0a2a884cf0700f6078c0768e57274e53b407f9109285e441c3a9808700fe10f401f8f19299e3c3292ad25501b6008487494ed1cae3c1c0be9264a9db07d478551099cae01ec07693a709ea13dc78f8f1903fa07dc6f68f091e163c8407f94cf0d3e466c01f8f0c918f231c046408981b603b4a76407b81b603b4884807b29da0224b58510981123c1c06d80ed274e395c87480211f960a22044d1090112395c9d3807aa213036c07682890042442487493a71cad442607682890042036c874807a811302242fe816b1e16184430b8f211e3205fc4d0c48901b6437c78b834922123c7422c89a0a7ef04149f9c6a71e25442624483db086610843ff81fb0406441ca0392d11e3d022606d80ed01120a2a726c16b1e16437c9fb84591e2e3c6478e8e4d221257c203dc0ed00f64dbc147407b80f605a60ff8f0680f7184479086171e32122472b816900f6080c78f416981da0a2411f8f0d1e2a05a4315837282d3395c78a829907923c4a03dcf1909fa3c842fe81e3069205a43c188030846109403d8011002a46ac17b93f2a4ab03b492a52659cae078c11f8f0d007e49940fa81ff03f6080c7858f07280e3c7c07f84f500fe46340b352659e1a0a6493253a7a83606240f98f0aa22f0d6ca91442389fa108a34fc34906063c4417b809b01da0a2411f8f0d00420a3c06d90e91cae445c24486171e31176e3538f1c850f1a7c789424986920a220b1c2471e22026c11f8f0d1e0e5b2418484fd1e3e080c11885fd1b9a5b2c79084892d9e092478d81631e3a505408e8f0b1e260a6488b424981be0a1c12382490612080c2ed803507e64e9c936854f1ebd0fce2a5941907e55b3e7868f0709fa3c7c118802d004e00840798491092e3c7478d81632d9b43a472b416387c201b401f92310e861fec0b1873aad97184401a96a909ee3c62b64c2471e2208fc7868035005a009c17b8f212d8a)))) (q (q (ReplayFast.packedGroup 6 0x3c4c11c8297050246643a68a6e8e870aa478382830fc63c3c78a87b91cae1d0c30d85fd069201a40668033003e0094015807b1b9a202c3b28f1310f20f2478e83b9084e1c9437c90af0c12183c36a8f21027a3c2404c876c8ecb1ee472b87430c3617f4066803313420a5c406849d221610c48128764901b03344d087430c3617f43dc8e57052e3acc7888f2122aa0264960480b85fe0c147898f1113420a5c75947e38c2e186a3dcc4510066007c875478181be442a3a1c61b0e863c7423f860f1e411d0e019847725d9186e019861b085d187e0208737297e3c6a30dc2a91e0e03340908477093612542478f1f1e363c740f7809d084e186c8d787b91e0d186e1548f07093613d478f42838506126c78f82a91e0e11dc0f7848f1e3a109c09080cd092a3c6c04e84f523a10a0e019910b05520a0c88387530fc6395c30d8f0f0c3e3c4c2268f1d283626849bd95f91e2d187e018807b0e860bf430f461b8fc6395c14191070ea61e048c18431019a186430d8f13018e1d0a3f1c2830f0620640b5844f08963c2c78e880b1e261d0c88b96a08c370aa422684492836462c78e4619852e0fcc003827e850710c41548f07101a030c06881ef03ce07ac3a18f1f1e163c24789816b027604f472b861b1e1e0a5cb6180cd006601ec6e6842f0bfa18641418f210f5e20643f184a90cfa1694aab461b8612186a406c2a91e0e04840b287b98f72506c72b47b982d605fc785474385fe0aa478380cd024200cc012802b00f6373407996bf01ea046472b8f0b02fa079c0b291ab220e026400187531e12020409d813d0862441230dc02b004a01ec07982a91e0e00c46e681ef03ce07ac78f8f0b1e124e2c09d861b0515187e7358f210c3e0a2a1adc2fd0062092215cc34905190aa6019835b1e4221f4a6282b906b63c841858f0f05520c1c788801f01ba0c04789874322fa0d24a5a47a7845a3c2a3a1c2972d990aa615c835b1e420c2c787806b026a3c241838f1104720c0478989a1101a03c404c80cd024200cc3d387a90f721e1c3fe82a90322120431d874290fb0d6c7908139026e3734303435b85720d6c17f8f128e8714c423a8f1a86b71d0c7878f1506b652d23a1c2b901ba007c3a18297256a395c43e8f189ccf26843008e6724ce3c32537c0870862442a3a1c0330e8611fc2448f1d24463c623a1c06b1342203415c81351e12026409c8137019a00cc8f1918301e20c14788823907f61d0c78c480d857203c406e81351e1204e409b80cd0066009401580c303da079478f8f0b262605ac9d183091e42395c7898f0f052e1d0c78c87cd887a3fda3a1cdcd0e850ae609c8137006637348ae82b91e321d0e309842e8c9b3c6c310c5fd2c2d0ae63268f21057200ac012807b22ba03cc07a86211e1e04d478480cd0c0212243a18f0b03ca20323a1c0f502d6505439cc4391fee395a326c2b900f618847878135027204dc0668dcd0e861ce431d87cd0daa19345378f11069208e48be87a70f720aa23e6c74322ba373403d8135026e04e439c924d1e360ae4015802501e603d478480cd02420da4a6783b907760cac789831f0f9a1e1c9e49026a49b192c32794cf0da91ce63a1915d027204dc0198dcd212617f430c8f190e7211bc78d4739857200ac012807b22ba03cc07a86211e1e04d478480cd090220340f28f0b02d6505421c87391cad203604c911d06924a9a3a1c02b004a01ec8ae80f301ea1884787806b026a3c2404c8139026e033409080331b9a1cbc39986d51e3e07b4a768f1b090603543c593c8857300ac012807b22ba03cc07a86211e1e01ac09a8f09013204e409b80cd0066373415c8f19220a10c4224844d08a23c5c78e8e5700820a5c78a8f1306b20f249d18b9f1e1607947288bb90e9a3c7c41f87332d410ae6015802500f6457407980f50c423c3c03581351e120264066812100660ae47908601256a122478996bf2746047472b8f0b1e3a079478a80d523c61d0c1ac83c90f1620ec78d8b9f03221c94298867f0c7611d215cc02b0c423c3c8ae802500f603cc09c81371b9a181c4068f1105721a5c34e869b0c9e3c4c78e8f1b052e395c0b593111e150ae609b81390c0e00cc018872f285e1b5415c85e106fa0ca433685f305d520360198135026e04e48ae802b004a01ec0798dcd0c423c3c303924d01ea01ac7848099019a0a7ca6786d529ca1ccc78f81ed0ede2034a428f1b29db192c23754e580f63d7c1ac8f14a99f1cbc1b48f5ea7ef125c78d515da2ba39362138f1d27ee393472b53f7884e3c740b593f71e1545768ae8f611e29457623b86211e1e01ac09a8f090132033406a91e30f1620eca678f2129ca125424b8f190c0245740ce54e5826a3c2404c80cd08ee1884787806b01aa1e2ca678f210ffa470406f8121003e3c6c9e48f1f0936124478c8f1d0c020f8491884211cae10c404654cf8242127c24c94491e3d49369268f1f090e5316b548f18a49b01ecb548f1908f63c7492684811e35493625c943f0d0616827e5c025005601ec07a842701e6124c78e46219f96493230dc61b0c421b52a5ac07b02e549360188288819b03341768031249a0a22a24d3c91e3549369b780cc88c710eca628e56819b0bb4012802b006201ec78782f105ea3c4c78880cd08c6491415c44639e1e0bd47888389019a0be4790807b08c6) (q (ReplayFast.packedGroup 6 0x94015807b001e3c7c1fd823b027e3c84142849f01e604f478e941524f2045c7858f131cae05f46fb413d827a0ce4785413d884208ec09f8f21050a003c78f819107f604f478782831e320aa47838069019a0094015816b291610e472b8f1325aa108c400880323061d5c30c815f010d108e1418f19087204fc790800f1e3e0fec24f80171e1200ccaee824984923c6a210c13f1e4204f4787800f1e3e009401583391e1605aca458e57052e3c4a19cc23b027e3c84142800f1e3e06441fd82a91e0e033409081e7067104fe0078f1f047606441fd80171e120a0c78c82a91e0e007c01284211e2649e478e813f1e1621c488f8e56827f04fc11d800f1e3e009400b8f0908423c4c93c8f1d07f604f478780cd05063c64300802b02d6509c1e684391cae125c91c93bd052a3c6c4008f0d10760b2c99c867a827f08ec0078f1f004a005c78484211e2649e478e82831e3204f4787860103220fec1548f07019a04fc0f38f0b02d61ce2210c2831e3204f47878601001e3c7c11d819107f60aa478380cd004a00ac95a813f03ce3c2c0b593891cae48dc78e423b87f604f478782831e3208ec1868f210c020bfc1828f131e224ad488a8e971e3a1ebc401943b1e523c6c8698f16847708ec00b8f09001e3c7c2a78f1b0a620fec09e8f0f05063c6430092490c7e0c1478843fb85063c6415484f71e0d04f618480171e1204f4019801f004a00ac0188dcd05120a2c3058d8886b7125c8cf42b9892e09262a7846c83230094015807b01ea109c07984911e39003e018800f1e1e0c24124800f1e1e0c241548f0703de0a0c78c84fd002e3c2406681210322474404d969a832300c41ad85fd0515003e1fd81911e260a0c78c82b91e42180417f82a91e0e07bc27e80cd02420d6c00791d087f7064478982b905fe15e403d83491e2a0f241dc864106f10ae60c88f13002e3c2403d828505723c2c1e68119032e0892142c0171e1200cc14242b983223c4c1808fcb05523c1c0f782831e3213f40668121235e47440be953f0692439c72b419185523c1c0f782831e3213f406681211342064472b816b1e160ae419cc17f235d0ae604d8f11002e4b020c8c9a105523c1c0f782831e3213f400b8f09019a00cc14b813f0c023c840c88285813602747888f1b0932193c0cf847483230aa478380cd03de0a0c78c84fd0242506c8d7413fa72e2a54212401785063c641548f0700d2033404c81eb05723c3c2108f13067226842fe813f1e3e13f4243876f1006108c2128431002e0f6c1398f17052e4a0472b413f827e3c841418f191d0204fc7908733005610847898285004a01ec4d083fb01e60aa478381eb013201a406681210ece1e1c0c8853124d9108609f8f2105523c1c0f5809905063c640668121004a00ac03d83011f960fec07996bf0232047472b8f0b1e3a05f423d8f151dce46ac78f83492d8d0fee09f8f2105523c1c0f5809905063c6403480cd08ee126424f84930ede3c6c78f8f1d10060fea19cc13f1e420aa478381eb01320a0c78c8069019a3c4c4d084210ede200c19c8499093e124c78d8f1f1e3a0fee1f084fd08c6107a19ccf1313420aa478381eb019a026403484210ede20f419c8f1506920a1409f8f21031600cc00f8025005601ec27f8f1f0c360fec1418f1905523c1c27e81eb00661c942c485310a6a11b478d461b85063c641548f0700f6062c09f8f211e260a1419c83491e2a13fc78f84fd0056009407989a103d6033404c806908421dbc41e87670f0e0484019861b0e4a162429885351e36193c23a461b98be193ca2444ff805600940798033003e532c95883c5215e1e341c6442186720d24142813f1e42062c1418f190066007c012802b00f611dc243848101e63c7c78d87332996193c1fdd0af1ebd0ce6789828505723c3c1418f1905523c1c012802b00f60ce423b847b1e4603cca0a8e5700263c2a19ccf13134219fa142c13f04770c34790413f85723c3c1548f0703d602641418f19019a1804244813f04763c4c733880b1cad08ee17f813f85063c6415c8f0f0c020aa47838121004a00ac03d813f01ea109c0798f1d0922123478f888d1e3504fe1418f1909120ae4787860105523c1c0f5809900d203348f1876f2306200c11d813f1e264ad473383fb1cae005c003842502c2469209fc2a91e0e0ae47878f1505063c6424481eb019a026403491e3107604fc300807b1bb508ee141861b1e3104fe1418f1909120ae478786010552062c78381eb013201a406681211b9e0d2419c813f097a0d6c8f1876f2356474488e9183100613fc95a8285002e08cc11d84210f6201f414e435b85063c641548f0702420094015807b01ea109c0798f1d0922123478f93871e350ae6018835b057226847498f1285730d6c3b68031057219fa3b6c2831e3200c42448f2106164dbc1484765a6de0a223a1c73324d90d6e72685fd0c1618441ad82831e323c8430dc4890c3519fe1418f190c370aa4783809903d6048406684f723a10d6e1418f191e4212241548f0703d6026403480cd024200cc018807b06920d6c78989a105120c0c3b391e301e23c443c3883b032214c4a0c84751e3618fc9e4867f26ca3c7a141c7b91cae186c2fe828305523c1c0668033004a00ac3f18f0f0e86030c0f781e703d6057c78f8f0b1e12126c1c493a31e22) (ReplayFast.packedGroup 6 0x9cc78782f1052e26843e641bd883201e41398f0f05e2018c72b8297134201ec91b8339087611ec79082391e22028c18380f300e23c1c0de889f00ce20fc3fe876925aa1d343d48007010e058413f423984e63c3c0318e5700f20a5c91b8f2108320ce4007830d047206f4783934701423c240f683fa837b003c03d8dcd03d607bc0f38f091e3e3c2c34c837f0e4606f42a281a0847309cc7878239013611ec0318e57087601e417882971342019c007807b107e1ff496a874d0f52021c13f8161280d09ce1848272850b113478c427380e601e40318e5700f609cc78e91b31e360a1c78c82f505090a1e1398f1d00e601ec24780f3005e185c226935a850b09cc78e807300f611741428f1f092257b40798f110d363c8431f869b0d42195c482428580c6395c21e8481013a09cc78e80791342018c72b869b1e420bcc143873f0ed217f401f94431e1909ce03c80631cae0a1478c82730bfa184479082f305520b3417ac29923450b364d080631cae108401c8009008200fc4378f171e1a20042fc823f0fa2495c13642a988f6018c72b843b13421d343ab87f91032160a139c2851e3201e418780631cae01eca218f0d007e0a6421087550fa25abc14582a9294d01e6789807927e63c741398f0f05fa0a1630b828484e74fcc78e8f1300f201d403d83f104e611fc23c8f211e360c0405280f284e73c4cb5b8f1307e201e403a807b04e63c6c05282ff01e509ce789836304e63c4417a93f31e3a109c0318e5700ce0b341f882731e2208e478a8f1300f201d41b1807b01a20bfc1e480f30d3a0cb40528f2105763c6c31f87be87e309cc78882f500c6395c78a93f31e3a109c789807906c6019c23b849b092a127478f8f1b1e420b347b081ef1e0d0b3631f809b28dd09ce0318e5704e63c5414a8f0d1e260f241664273a7e63c742138f1300f201d41b1807b1e2a118c92383f108ee126c24a849d1e1a3c7c78d8f2104660274a7082f9230611d413944639e2a4fcc78e84271e2601e403a836300c6395c033807b1e22026c17a8e9723060bfc23180f308ee126c8f18f1f08eb3d84a618f0688c73c4405289031e361824307865b1e4218fc48243f1a7e63c74789807900ea018c72b807b248e3fb424a8f171e3604f602083f080f31a9c78c836300c6395c78e8427087611ec03c8f1b246247042524079827a01ec05292431e1e3c7478c80631cae1a7479082f90bb60a547868079064e421c195407980c6395c34e8f211e3a0be42ed82951e1a1a8c6e682cd1e22173c78f80790e460b5413591712b4250fa03cc0631cae0be42ed82951e1a0b3478885cf1e3e11ec21d842706c6150c78b83db26fa01e4a0d42cd85f652aa09ecf1906c6018c72b8dcd059a1c74390846309fe1a743538f211e3a11d47878e952d46128430a86191e36125c78f85cf1e22516409e86d48c33018c72b843b084e48c48e088132c1d11d615d847700c6395c17c85db052a3c341658f110b9e08e423a45db80c6395c213921c89ff0c9c23144a1860645dc1744463ad5648e2166cf191b9a0b3491c86a308c50b3635182bb06c611dc0318e571b9a1a743538f211e3a1c8c16682d51e223c3411a85cf08eb1efc78f863f27ed118e9a18f14884310eca5c43f188821cda1b1c5db2d561a7479083631e1e180478c85fd07e24f9c78d848500ea018c72b807b084e108417d9247065a126c1658f1f1e1a0a5401f8423888a16a4a6d4421884e1a7479083631e1e180478c85fd07e24f9c78d80631cae3c4421091731e2d1086242844123dd0fc621883631e1e5aac34e8f2105f211342248f1d1e2e0fc403d8075248e3c442fe96171e3a01ec72385a50b621e9a1f8c49b092a3c7c78d809d08923c5c21880631cae4b445dc43638bfa01ec17e94a70d460d8c91c83912d450d8e1cd90a482d745a4145416985e61ff2031c1691e42018c78c84511eba008c047406380c63c4cb1d91db1e3a109c0b58f0b03223c1c008c47b03ce05fc21c84f706c60044b4b416980c63c4cb1d91db1e3a109c0b58f0b03223c1c0f3806908fe05a478c817f135a13dc8b3436382fe10e41f8416988a23fe4228836302d23c7a1b1d1db1e3a109c23f81911e0e01a40318f132c7605ac78581e70b5a4a1a031c16b1e165b041b180631e410d8e8ed8f1d02d63c2c03d911708423c649888f1a80c75a4c9b88f1723b63c740b58f0b08a23c641b193111e3e018c78d442189320c04b5f43fba4323c7a1f8c1e709ee251219ccf1901be3c3c1f88f0d06723c8491b8e571e8202421f8c2f100da109c23b88911e42126424f8f1b1e3e02741f0846325a21ff48e084f3083d0ce618780f100f64dd4b378e5685533c8424f8f1f00da109c23b823f048e3c3478882ef0f960a1e7b981ef2d610a169d3926485070a5c17889a1001e01ec3a887a9010e1864a0d834902e9092622693e726b60fc43508652847717442fd421587ca3aaa0c8c00f094104fe17e8764819b07a4a1a40139e16395c0668013050d03360668017801e00b400e802f014a3c6c2408f190c1e1134a69401382fa031c068800f00f601cc7878013052e072c1a4808725621d4c1dd879f042a169400b413d86a63c52066c30d00f64e7400bc73308ee1682007c03305063c6400b8f09001e11dc243848104923c7a007c0171e120aa478380cd0242))) (q (ReplayFast.packedGroup 6 0x206c38a88470fba1e323d3c66304be210c3ea878d95e217a23b9c26b04de19b490b476da51a4bea3b0c51312991cfe10187330e7e1d8424f819b0b451da623d88708ecb079c10847618726077239fc56f0ae640b239cc18525cd1cde0c292ce8d2b060cafb46118c2216fa33fc6f90b221a5439a465b8dc2473230cc619165d19360538c611fa20b0c7f0461fa6c2442a30dc0dd2655186680b8b268c2b29a40a58145145d182608680bc818f14a441188250ff21e7420f80d1018e08422edc4870b5613cc20f8d130a51173e3fd874f083e031c04045a1891a11b22c1c4830b56161a2a2c4432b9a474c7284519824a1dca27fc483282112960ee805703b5128602e805903bd11d63a286b30bcd118e159967f178e56da213c6692b2d04161ca810487f704bc0d043f180ae4a8a1b1c12f03e2068219cd36108550be612e95b885eb1264a6442cd9ab6367a13ec25d04fa0d1a151c2a3059a3aa414a901c859b0a641498ea68547404c752829720210a1e33482b307220ba2142c68113210a0e343930c85031acc864427fa98e1b8c37283af182909f6a3b85ea84e700cc011815284673964119851f0a4a3492123c0a5092e5092119ce591ac6396428c8d2c837b07f46f5419183223da40c38e8c832306040bd8e7882d305a4aef8a2a82d3145ca1c4163942a286c28b8a2282bf542c6fe414d8eea053209fc0bb03ad0416336965681a7080c2d040878cd20acc32c407b87261b6c9b14079861a50a2031d12f065900e609795fc802f04140b4401383f64faa007c10726910016009834900f23c3c0c88f07000a005c00791771e1a5b14b4c400f80c6003c0028039002d004e031800f000a005c00980399e26047c1799108802701e4787800503223c1c00b80131e225b14786823f027d004e03c8f0f0026064478380631cae003c785817d002e03d412383891e12466c01c803f1e1a0b2c134407980f20012009c00500263c3c03cc2f105f21d82009c00501a601e2007c005002e0464b1d8f12800b005c00296bd000a018c03d8017023e003c78d8013050d003e0c88f0700c61214241800e80f700140098f19002e037c06e807b023a39ac78e8f2108f23c6c1f692e280270644783801700c611ec24484871e3a5054007cf2100263c7a002c00f1e1e001403cd36f03223c1c00b80f501ba018c72b8289051e45e478682991e26047408c86171e3a3c2c78c816310e100160078f0f03223c1c0318e57000a05f478a8f0b06ae4ada002c005010e1d343db81911e0e07ac784800f1e1e0a0c03c8f1307123c448d18235054500160078f0f05060644783801701ea018c72b8067234a001401f91ab1e1a0d240de400f80c6395c0078f0d0466005c07a8273059a1d348cc827f02be1edc1428f1305463c4414081911e0e0a0c1c4827d03d63c220afc00f1e1a08cc13982cd0e9a466413f801701ea018c72b806702be0a0c41f42cd801e3c340318e57007e09cc0c8801701ea506c03f400f8322018c72b941b04e6005c07a82851e26003c1dd8f7d04e6005c07a80631cae01fc04380030599003e1428f1304e60644783801700c6395c14182cd03d607bc0f38f091e3e3c2ca0a80870e9a46640078f19246e3c84958834922fa5a6a007c01703223c1c0f38f0b282a07bc78f81eb1e1209cc06f80d901ae018c72b800f05ea0ce430f8f16867301841f2803704620a042fe92ca85eb005c0c88f0703ce3c2ca0a8063088a395a043c01703223c1c0f38f0b282a03d40318e57088a021a166c2851e2609cc0c88f07002e03d406f80631cae019c41f87fd234a348c3a687a9000e021c1408431083a17f42168f18850b09cc141807983223c1c00b81191e16079c08e8f1d01ea018c72b8067107e1d3403c427383223c1c00b80f501be018c72b8067052e3c4c08e81191e3a3c2c0be81e7050620fc3fe874d23824dec1398f17001200148d5827b10de418c78c42838136026499f4273802e03d40318e57088a02020dec23f002e0374144416582ca4634b194079888a06240434017837a3c6400b807909364b4478f407980c6395c0c8941b037a3c640318e5700f209cc787829700f601d4a058f1105e22684141874d0eaa46643e88e9706363f9c2fe82bb1e1a45c42174283850a3c740de8f1900c6395c03c82731e1e0a5c4d082cd010e3c5c21892d8802f0a1478e8017037a3c6403c82731e1e0bc40318e57052e26841418f17008211043b49025013a1932141c017037a3c6403c82731e1e0bc40318e57052e268403383e505061ff404e8f1b05ea17f48128301886243e217ac1bd1e32027478d849525950a0e0de8f190506442c1418017037a3c640318e5700f209cc78782971342127424a8f211e36027421585fd22a90a0e0318e5700f209cc787843105050b36020844129710a1634d8285037a3c6417a82cd1e363c840de8f19091e01ec03a940b1e2218fc1398f0f002e01e417880631cae0a5ca5b8e9685eb17f47c34285837a0a12166c1bd050f0aa478c4017850e005c78e4287850e3c7c0de8f1900ea11fc23c8f2125ca3c6a00bc1bd1e32005c79084851e360aa622690f8802f0a1c78f81bd1e3201d400b9312850f06f478c807500f611f424584831e3a3c8478d830d236508e6307942282bf0d24007807b02be5a9a0dec1bd1e3a44240318e5700f2) (q (ReplayFast.packedGroup 6 0xc5404c81eb025218dc1bc834923a2121c23d8ec70b6e3b1246ecd3b120e03a4073807100de544c4a0969f082e2374149951a9283061c0c082951ec52376038806f2a2d09b60138155003609bc13688b88053055469d88b900e201bc013802911ba3d047f24029805234ec483807300e201bc485c2a32c9606240bf964905263a2246ed38f04db18d41bd402992ce05543538633233600a20aac9671a76072c47780e901ce009400d826d12160b5c353836b082e23742e182070ae205547f2490b80de242cb4f826d06d629a2485c26d1a76241c07380d900e601c40c0890b052e54a4a898df30cda089474c8b86921734ec0c08189030e22e40388027233e3d9c7e4938f12820dea136cd3b120e23bc07480d900e201bc196890b062e592c1368ea903023f22136cc6904d9467e69d8907030201cc0388fd31faf0a547eb426d920e23bc485831701b203a41968d3b039601c4037801b004e09b44a9825b1d7606047e94c6981ce036411283930ae622e4634837a9283039c06c822d128208928ccc637116934ee45a86371a750fce8cc874d07e545760948f22a12f11ec20f504f8a6211b2791c531031d3b5603a807300de3b542438ed091e318bc4784d3b86f622e2483cf231a76241a7f2c07100de364c742817b1ce134ee31b8d3a94d322d447780e701b201c40378025003629a2791d209117129a6112949702a60514791497587320b8a4aec5c704f925061cc866f185d24fe0618080927b18cc01448b9917224f44ba851312b91d860e58760927b01cc038893d14d255845d2493d81d2039c87283b892771bd438349319fca13dc84b491980e601bc51b48ef926223bc316893c91df467c03a8073123224fc4779049206a180482748ef926218cc49d88ee927f006c013915d1261246633891a112320ebc49f888912814686498919f11de09ec319869d29ee53fa49fc9310c6e24fa8cfd51506f5466e2b891e0a31b1b4c267918b856e0e328c1c05f29e945f633493c727953e2626390c09eff0e2c36a4f478aea13c279dcf3b1efd2b6e56d81a9034e3e2256dc005034a3d1a566cacd158a161456d508d8c7e42328bbc0a129593cee79d81ab034a3caa8b4c56b0ae213428b3c7190b751e061f2844b0f013cde04b809d1e6d152e2a584971afd409e2d69026a2bb18cc137515988f2128c8fb80aca2af026c04b809d1ea945562b884f0846708cc0b151538daa133e26784cd006d2a265448aa4a2a3141428b8b44a27311fc254511f8b8607dc2dd4ba1a3c212cc5d040798b7a01e42dd511d810e12649d4511780b209ba88ac4b90d51442675594471ff143ae33485df05621952873c39105664a72853c569029608f2843c4992b153b8e0518ee2a0cb0264920502d89ea3182813c479020e033492550258b8e09742f5501daa76365280bc57f0af632e274ac19d1d29404e674856915654046b4880049ff300f407f818300fd333604d82ef0ff928466ba8ccd0a1a284265bcd75148232dc2918d629fef34543318b989feb1634a4f4fedacb6166a7f0c0df01de08927e8c6830e693f2e373857f2295199e33383be9efb0974af04f738ba21b527b0d2ff2b423d7e24c846c9e83364c0c28e6d82fe39b2560c3bf23e647a24edd53d13b605145604f298056054a791c2071b2639c2790c0330046056a78fc5bd03e63c6a78ec79d0efa318278dcf85044a16f2519ca33028a59c2519ca330296271278cd0c3285928c6516865f1461362e32f8d1e9a1f362c6874f17a9461e4a78aca91041a2a8a789c13724153c464d486f118813c3e6ad8d8c9a47079469148718ada21c203cc11b00f11a560f286948a8b01042a24011820e00425bdc6e916f530ce23f8c329e1b1994b044c2180623082785c56927553c2624095428d3f11ec34f4f0785a6455a4b5d46512d53bf607b962a9def0c9c9454a4b81c2292a77ac03b1fe93b9e0bd95f49d6713ccaf94eab834a576274bc6652b3537ae3368dea9d2b15b49dc436383720d8a749c6652c9d3a0604b96249cd704449c84e6780de543272cc5732765395e24b93929c9b19aca3e4c21803e3082723c66323710b1e33182c6988b15ac6224dfdaada556a6f5c39522a51f8e3f18bba9793197c5e44cc58ac24f7a546c56f151913be1f283ef09dd32be6578cc50b0232ea6edc26b04de0904b054dcf821a4e426e6c44725bd098e0868262837b153c0de4d2580ba4562691c0f9249d327e0a9815700be308a630c1eb2c89305615f96469783016c1f38410977307eca054af1878e1c8a54ac3070c9e4e92537c17f23f929a636590649413282421e8439086a3bda504ca09088610fc77e4a09a14e111477a4a07aa72427a4d6c5710b752686184828e93230f948d049458ade55e2482c66d1ae5240e3f0834a914716549a9489f8cda0c9c3b99152912343d4ae391fe8f5752f43d584ea911b15cc1cb93f090fb15cc89c48798ae6228a438cc232c524ee2425c6d92a5501e62498078904b20ec33d481b8db64fb2406c58d0c81202e1c99598900334bc28f8a428fc71f8c2878bc08fc71f8c289851f193d1f8e503850514111f366359525194628ac2888d248c9b19346308f268f97046411647bfa03e3f640be8ecc8ccf45441a5423b8cce08ea3dcc7b305351ec612e878c8f5f213c42547a9808e0ffcb1080aa8f1b) (ReplayFast.packedGroup 6 0x6c3b642478036091a2ecc01b0bb10a0e00d8282977b006c8d94bb5803639525c3c01b2d052dbe00d8d8896d3006c95c4b618036520a591c01b23bd2c7e00d93b0963b006ca454af980362da2551c01b1b350e7600d839c9543006c63e4a6980362d8219bc01b066d292600d90ae9423006ca4a4a0f8036491a4c6c01b284d25f600d940a92cf006ca0e495780364e8a4aac01b2489254e00d9394929f006c9d6494d803639624a4c01b2739251e00d93889283006c989493d80364972195c01b065503ce00d80f2895b006c2564037803600da491c01b217d246e34182b31235247e34193a905661b443649331222606f439a491b82ca1cd2410c4c11041246610383c292270cb49d4490780362dba479c58d2c222f5c2ab48f1a1f2188a477c6631701238632f8c9891a315a454e464b8d060c6432586cb1d2e0e24b0848cf84ba232e2e388c1866257a4aa048b588ba3a4a458c01b29664e74abf480b821e07720b2d33102ca3a5a388c6650bae3a4cb2d90db08da00d459146b5872a0f5a359c39122f901ce039870919390de63698bb48397141465c407380e61c2c0e58ca9196a141c50741cb86f21bcc03981cb0d6e1c3c35986830cca202c3188319075e1ad43888ca51efa2c72388c501191d1ad665187110e1e331c5518bef15f2380c35a957286f301cc3858379177a33621bcc07306f2487a454ccab11a233423f4c01b099e581401b437983960de4325c56b0b1a1b3c36485530c960c621bcc1cb0ad61a0c3328e9706320df4a7e4073839601cc9ee436f865a1b52126c5d11d2d01ce00d81cb0ada131c36d84e900be01cc1c9819b232e5184ae1833b049901ce0e5856d098e13a402f83790fd21bcc039836f003615b426384e928c61b6c1f390af1ee655ea3f4c6f300f315b403c4379839615b426383a100ea163452483b31e350dbe2ac819f193d0cb600d928c849b0e34398824c80f3006c2c6946700f20c662c6873483970c643f4870d039632ec1d08c47077e082c550870d0e163304332807b1942072c65d832d0a2e330a196c70d075e2fb41d8870b1982199403d8ca10c6218ac65e8b1f051e32fc20688cf04f6387a18cc70d0d6e1aac43b87e10e06330c31583af163e32fc8a08bec83971c343858cc10d060ec400d832d0e1a1c2c66083190742311c3798cc3129e1aac0e5432d8e1a1c2c66083190d924ea41d080df065a3c3218cc70d0e1633041d883190b224cca18cc01b0e1a0c6466183a1188e1c2c660894f0d6e1aac34186650c562c7c1d783b3197e2fb4079827b222a0d2c18793348633006c38683a1188e1c2c660894f0d561a0c0e5c665076603cc865911482cb1774b064075942232da039c70b19961c2c65a850d141d01c6646814b153901be2c685bc80c719a4391402982020592013c3cd2b0d00966ae816e8037009c031802900e601c418c836f0036230445a88a90c5e22c403784f7004a3f3a037c02700c601d40399037004b0974465401b92ce00a400d802500c601bc0a98397185e0de42b882210d42170a037c319039600a4031836f00de2384a89406f80c60c64a89806f0c6e072c014806306de2552037d513039600a4031836f004e01c403786270c5e23c448d89531282058412e8e8686f30c640e5802900c60dbc4b3802500360564a8988e10a0e0de4317894891c3018c491894c8633018c8cc831912cd009e0318027003609bc31a894691af10dc83a48d387b60ffa425c3db2b1d018e03188f282fb0e5c8e2406380c605f44ab4761872a212a0bec17d00c61d820bec063116903ae1498dba81d31a8c9a140e79da63b141498ee481b3453c127406392ce00a4039806f0966018c1ca83270cda206c06c89071bfa443c48c88d706ee238411091b1074e0a8c2bc817d11a503660148633072a036400d8573233a227a031c063096615c449e406381d2036400d802701ce0ddc13489190c6603ac35189131c16018a46bc07300de23bc46b8e75052639da46bc29505323e82073c8d701ce03ae00d802502a6009c13480290c661a8c48980eb11c2378c9a18f9481d700a436d83d32335039e00d802511ae054c0138269096600a407580e70c66244c47788e127ba26b41d385a291af00a406c8025003608848cd8159017650da0bec07300e201bca34817d1be60a5c6da417d82fa05dc6d948d391a6240446b490780520e5400d8027270654b247bc1451df523be039806f1f1e39cc14b8f9291bb3e8473b82951f25051e0a38f64863300a400d807100de0644012831902bd22e621b90328c1b0dac05d437991ee25f448f8029004a006ca89831900e601c403781612a523a2218cc22102a509b62b5914e80cb15b49eb40299a76241c07480e7005209b446e956d082e01948cf829705325442032c0e90052241c073826d11ba55b420b807300e201bc0328e8b02ab3a241498e8680cb03a4014890701ce09b446e956d082e036411281c90372068c4b38d3b11de01d4039806f00ca05547658ed11d3a3984a888319062a02640f5927f0eb220fc23d8ed50b6e40ea0aac0e90052241c073826d11ba55b420b80d9044a06e40d18155117201d40378a6905263b8474f84f70c1a0d2413d83790c5e2632534c0e90052241c073826d11ba55b420b88b901b208940dc896702aa23bc03a806f1d823aec74d84f70632)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5041fc94e880331b9438188750faa00640a1870b0e02279c33093f9069e1364a39434f8032050c38089e7069e1b9438188750faa2b9c4e7434f80320f7c1a786e50e0621ec3f6851f0a262adc10383be87bf0f7c36c81430032093c28f85130dca1c0c43a87d5225d0f7e37281430032144c28f8b9d147a1afc59c434f8a3e00640a186e516ea1c0c43a87d5162100661a780190c6623da1e1c9b50ac6286200cc34f003228721a7c1430a26149c292834f07861b9438188750faa0f7c4fc857118fd0f7e319834e87871b943858baf1aea1984203824f23da308c56285631aa90d3e6af851319e21b94198915282d326dc28289b8828705a41a783c313ee1b9438188750faa0cc4a398019295e050cab98a1482871c0446a89b70c521354abe89c080331b9438188750faa51cc5a9804910e61f7c198961310aa1c2c32f85c927b6431c12b87771e864fe443681430ac60f7c3a08019098a1fdc28783fe93ef1b943818875108615c41988efb028213c41fc9499143a4f5447bca170a1e28121e1c34f0e0205a4372870310ea1f541e18d4d1c7a55cc3858a2b0ace4fe43198a3087871b94114870106ea27dc1e1871d0e4226d450d8b53041631e44e682532029169e32f8a1c869f05a42d385130a3e1b941a78ab68b4f169c293851302d21b9438188750faa23dc31989f9a8ea2a7a47bc5710dca1c0c43a87d51532431c1fc95a309e1169e29281690dca1c0c43a87d528ea2aaa1a7c33111ed05a61a785a70dca1c0c43a87d528e6068c19895d310e61f7cb098777143a1b641b581688eef0124381887510aa1c2c2e493db218e095c436812707be1ddc96745a78aea44e41e1c6e50e0621d43ea88430e1651cc0a084f11aea169c20384dc869f27e4482851f0a261b94381887b0fda21cc3ef88750faa0cc4ae9947302f606141a783c305262ce26afc5250a261b9438188750faa210c3858d5f28e605042d349f98e0224144fc51538e0621d438585c9218e21b41fc9152a2ef1f54164c25d2ba506b60d6825905913e862b88fa096232b9c5885153897a05728a8c09129b25274a5251418ae24ed280ad015061e0a4c1718303203d16fe85285bf0d5144fe852828f0b7e47c274cc2971d3144ee2b88ad6a2730e64683461b8c36254a897cb9d28ea56fc55b8d270cd64f4263bc56913692a6656394751475064e9058173026e064a4ffca992b5227fc63b512b87de13a2871c0f721c53cde08491389e231b8c7884c1581ee3052140c6ab0501084e08382128ed303fc3b44c2180663082789c0991e6d0d861b08f12a22f019c8d24e4b88f2392a1e0c70928a10d962b383c083ff07fc1b244238206108a5c3c09f170d438e023932885031c3c140458383d2160a28cc1870a31003e0f4800e9fcf0bbc7f34a5d8cd259ca517ca2f14b936760869658842707a41094a99953226fc1068ad48b4f197ca4c85a707f215742784a3f8a4e143c51f4d078cda206a42bc8571a0d34be1fe8a148397072c287851b1a5d259e1d983b112cd169e8f686e30dca367429289ee89bb169c26e4e779cee2c9a85fca150a263372857d20b02e2132c461503b956215a467350378dc61b9460c4e9985e254724f1c9e31d313fce02e81d69ee31b943708c349d4b0e543368ea51ded3cd60ce85569ae33dc46b88f351fe5346e68d8ce29f9f3f3c67147498e92341a74fcd4b0a3e296a69ecd3d1d3d40765fd856517e93fb6542856717f52ad655a856919d53f96596856714d53f3e2b48aac9f932c9c2b48a6a9f8b3a941714fa18db62b5a7bec10d05cd3dce5c0866119313d9e43e8d51286d3d8e3e987df22553d061c8866d15760b8c17386c706d64b12798c5270a3628b2772c221049d36160768d849dc73f842e04ed58ae644ba1c1c3830af2589a6fed1511bf93b2e2b880ef093e56aa754c0dd23393a9696282e69abb0bf41ae4d2981be03bc1154a3d9aba59b46934a2f947a34a42898a2e947b147c2828a3c9d3f293428b8a2c9d3b15ac3914e9ba896510c1714e99a03a35e274ac6cf0aa539de2b28b2c8b3f036c06f859e9cc3036ca35489f872a227a72cc3b7076a380a72ac6db0da9387e36d84c70da9380e25784b701e537f659c850b167937ce1d583ad01e536d61f28f5c9b370b8c88b82e69b130b5c8c948e191c232526b2cf3109d5290e89d85c290032004282851314691abe3578d650a4a290a357c50b0d5d241e10180f2895b12b44834d7d8cfe0ed469dc94f1a7535762898505145934ee2b989070b7a164c2564d25829e00da668c3a501e532ee65d8a9c91a323446464b7786622dda656c1771af9072e0e58cac996332bc2bf85851961327634c8c9c911b0884a32888d10f123c647893808d330e8466843c58db615c487283c521ca4b4c8ea8699227d33461d7959110a5332e26188ce998f1b6c91240d9920a1b6c2ba80d89987527c1018fec90a7214c5024cc18c96163474a482b905614fa06cc39301b1214e6548c9a8c8721044298642997b594c64f4cbb8ac6324265cc0dd21c532deb248cb703023f1265bd6491d4932ce95085c2941b33445068513196532a62898c8e994b016c20849078ae6241a651c6e323d932863158c968037006c8c64c7d80363b8a634c01b22ed311e00d9152899f006c2674bd7803634925dcc01b1771223600d888c8edb) (ReplayFast.packedGroup 6 0x1c42752c0db1e81392e06f8eca9057158c4154d8b8ad6170a69fc1072451330e1ee8e4a997b0c9c7524bab8cca330a013c2ff004d1fa68f787e8970f043c5c34b3d8ada32f49ee4affacbe56fc5774a5184ba2d4a2f6d1f70bda42ba0b1c3a114a2058c59b91ab1a2e362cb2f43a58db647fa0b1d21d15fe43f41d2832723d221d438080d91d6a2cf42928162967b210caef8d3f17562cf290ed0fd15fe0e948d580d91a7927c61598a5d22d6412c00f802300ca485c36889f12795485e043911d08d943f687e8aff0e023bdc6f591c72a6a44340868a10a3fb197c59982c9180143f657f8ef721fa37aa7e4d65f1f92558a87ec7010556471ca9a821b12a612c4b018888986f1b6c8fe4a5195fe0c9c75a44d5986e29420bec37702f90e9677b839521fa0c141d2890109aa15e425891b0a3fb19a465a50fd84421c0487e4ad985022b648f651399db65a240a58a7495ff0e6c8d58647a27247f43238afea3fb46ac89c91fd173547fe2ba914ea3fb46ac8fe9139965e47fc89c52098d46331a89ccc3922722f425cdd5bf173548060109408886f3af421b90488c8f191c5774aff95fe56fc5ad51fda3d221d43ea91fca3ff47a443a87d517262b9c5fe51fda3ee597a4facc2313e947de16490aea123424459751f388d206728f7c0a1014a155a769ced313b1477e67e8663171d2dbea3184c716dd456607e9158a3a315b48e6c19f069d471620e91b99e8a2aec76051b38e0208ca8d5c63311ed32a6b4596150aa923de47b85271951469638091a29d8b42fc7628505142d468e31987e2a3430e642b793e2a33f0454175519b8a162ca28ccc6d92941465e35485c3223e088c141518da2d608ea8bec72105d545ae52e805b050d454e0fe80f2a27309645a94a438d4e4acc5214d758c6635d2897c70d1a09443e3198d98a2071a6c8699322a15f198c5b250918cc62bba846c0b32b0141de34d8a089dc34a94b054d6ba322498c1734abb9e8a3b441498ee091e31a0c37c862d1163175c47842c5858a35ac95446438c865552398c66d0e621ccc458491b856641dc48d49f195760682349c27b13e11a46349869101e515962b28b8a89ab19b426a4cef8d1218b4677507b8cca513274bc66d01ba0c841828fc49bcb2acc2b18d029ac356246a44d4f8d9e194a696c66319e1092e146830304963a5a695cdfd16ae2d2c2808b40828f09ec0b0814694a335842898a50940f37946958a0687070e0cab34cab9a5a353c20e8caa91533b5c4544f7589321cd2799cf331eea001283bc6c91d2d41d632a86570bba11b2825ca5d00ae0a1a210c03f08413e468088f90a0630a0c32a4dff9bfe345a80ac03708d61db2506c66314e9143e380850f14193ef622b84e898f71b8c3708d6695b31ab4ad64a038cc62e42106cc7b1406083456c4f0f98be4452782d5670ce655244494e83aa9634726c6c7090e1a36325b9c66316e5280e5018c7b153522e67419031088222e272fc3b914a707ec1c6429181e20a42326c64d02f2397a4e2ca5313891eae0f987aa9e03482c0c84ef9a912133c2aa490381e2567a1fbc6cb0d920fda394c6eb0e52240c44a4eed9dda10e42228f009ddb3c1421e90b29dbf1c24a2a4edb99c6198c5c548ef91de3252199c33305c53b5e76b8d4907fa345276bc3fd19d13b4e3318a1c98f708241038c7a94a7294c1058a029d9f3f7421e8e889b0f48046c34ec58a3e42fa6add4b10aa90b366ad82cd1e1e15ec6bb43df87be523a75fc43720ad39feade8f2d27cd39a64f6827b143d38f635285c29ac710f475c4baf975e39726afc27b138134e6a988fb9086e3ef2695c441087642424c1c9831cfd349e73982931ce933b6274871d0bf52c2e2ba840c946327545188b0a999f19ac2ea85fa975f3cec14a8d708c230c0c30895a094b72ebc766407580ea35d452d4cb58ae2443a658c1811fb132be76884351d9d31fe63f8ed3088641d263fc445087e3b3a63cc02308552ebe834843b20d92e8677c8e691dfd2e7632a8657014a0cb2209c05f08252dd62fc8a089623436494b4a9fa09210ec82547cf87522ed21efc7cf052e0f7a3e7d07b211a423a18fc31f1da610e4768431f887a111483b407f863e1f3c03f48d791ae2a7a57ac0dd01da089a564d3612206187a562cec11d8a10cc75f4a9f953e3b4a555ccb1195e405c6674a9f9d9e10cc76848d791ae110421d907291af235c83b4a079dbe10cc77049f9940e27e4aa88eee94b7296c54cc5230a12290252dca530a22358a20dced7083528c60b08b4a91e715ac47949f9aa5e10cc77449f78f660a7243bc87719d927d62b884f109664e6c5d0911f22d5279e6b6851314b5143e293850f1475259667885131439235653a8563171d21de2b18aa6835b1c4c8ff831703591fde6938569158d0d3e263834f07ce15623bbcc2302820fe49ec8efa884711f421146b995ea2fd223ac70310ea21dc421847480df15ac03744df8d72137a3a0c56f03360fd235fc0a3013e0ba2330d4d91d9918a6336947e89ab4c5c4aa966901e51316a31896487bf3bb4779863f1db50d3e2638d391f99006600c834f13ea144c60e434f80322884292851f0a4e144c00c86e50e0235846958cb5215e1c0c43a87d5069e51d4564434f86ea51cc0a08f4708ae064200cc34f003227b21a7c0190a262fda0a1d3dd1846)) (q (ReplayFast.packedGroup 6 0x24141354f8182c600626c3c6db1adb0e4c8ff49e39b0e278c6b64f7d84d618cc7be46818d0218e27bed2db1b3209aa7bdc4a11fc53dd69e586d1010d3d960cd95030d8e444a79cc25f264d354e96b93fc8397072c6a94f1988f24312745c7ef1f7d2c563bc87f909fa121c58a88a09d0f0104040967901fe408a742d49321f5361e4f18d869ce3482c0b9801f01b643a26adcd5b1ce23a141498abb09ee3a22742cec109ee3a1a738cf4505320a5ca934e6d830e54640c08f649b27364c736817b030a3a12736cd931cda39c26adcd5b09ee3f4c7eb8e8a93f727ec51c4f15a416560c00f803315110b1618b82c49e0f187c5044d5f9abe26c2771d301085a3e1c7714e4b8cda392a170c303214a0b8274ad4c108d9392e8c8919f0121390e04881172bdd37fe06e93249aff282438283389ab72aec821414797ce2c6c54e8c8d192e051c6474d3984f605847b24c499e2a08241038c48986f10b421580df1f012ffe37b870689df13bc2154437886e411a5eec56f1ab5221e443944e86db1b2c1b649aba0d2121c83743df814a028c48483df13552ea6446823297433e1c2169423273d10ce7998eb908662b6e56d8ffd15b63ce47bd4b9b9e6610d475c4a6392a60baa21dc43b14c52e3e1ca83cd16e510ee5d0843b088242a22eac66f0baa09942fd4b878d9e537c4914b7784e6535a5b9cf7d1f892d968c992390b451ba637495672c0e53ca587c28b292605aa57dc2b306ca226c39541b7a26a06da540cba902962a0256cc66329352b0612f95d0955f097412f8afa9393001480882c31f55260e12f825d139113be13984ee86df34e44c1414f829e0dba549c57502a2460cb28440982a21024b28436d8d9e1b4c1b64a89882213b22b2c56517212a0e828905308762b12469c4b11c961aa244fccf7083a3462430ce4320b91fc656f80648fd31994818468f8fe2234a2f7d48d0cb21a3c6bf45cb81da03bc34b434d832e0e32192c56f03321fa216ed10b25d6126c8d84279848e3dd213bc0352a01006e0cd856f278a129400d417d85ba50820b1c3a1020a178c0b1890514b9058e192816304a605f468786df23d22224480887510e6122c42187d50fbe55545998c0123fa0cc4963958d2bd643242f79613069a09e413b804b0246172c33d886112e21cf20bec70115060c9c0be8104864b178c0828397150618a43808163113e0c9431c8a890d0a0e72544c3970c522f8c257839c864b19b415983249507178c52ec26b02c529461598e5e94071fbc92541058bc604123e3c62d2a6a51740fa8af5221a380c34b8be283634fbc78c8840820b04143e381b08cb7142c50b41b180ca094c5a9806504a606c432e95bf00322fec5428bdd16ca294432d9441065e21ec1598364820b1b94082489f9e5a0acc13546e58dca2ddc03241058f8e01941298bfb1fda56bc60081051e5a3a4c340826b1e0e2f8c28b889f17ea008c56f85a0820b094c5ff95af1802145c56c944117ea42bc439810521862fe448d8fcb18091f1e3e3806504a62d4c00c866500ca094c0d890af140629461428bfe94070194129944110ea1f541c8834710361aaa3e3c7c700ca094c0d8865f16a630023e3c0650cca1f1c7968e930d0209ac7838395064e2f8c156889f222a2ef401185a10ad63a742c790448f8f019412981b100ca094c5a9806504a62ffc8579441186e21d4355902a8eef0174356d2ad02a517b622e949080cb46ac032896488eb3ad423a82d704d911d65498a5d0da2008c90b40798ad62b5a032c6ad00f21ddcb2f87c71fca597c23a8efb07f2050403295050bd91f1e03c95bf0eee1ab44f891ef1722159c23a8efb07f205040328a828eef01e432f84d50d5a198c03c89f1155e280a2f6d1ed0dc62ca203cc6ad0ae21b6c2f691ab0eee294454495bf15821bec03c87c715ae2352560ccf90a262892528c7770d5a17b452889f115811f1e23a87c71df52b06adf8b9b0df601e4541cb8d0dc62a0a528c5ed235627c452847778d5a15c436d91ab0eee2a24adf8fa12ac65a045774a8995ae3d6a3bbc6df0d5a2a244f8877695131ab40b18663151227c45b989d9040e2b02544c9f123dd1ab654495530d5a2c3c32f8b7f2cbe3bec26d8b26961f55d467346ad951217b435683af1a1d1ab654495530d592a262f68b8715120ebc55a4a89961e1c045448b8f2cbe3bec0a58b26971f197c5df4b87961e2e1c3898fc8970f47a443a881d0faa558c32f8ce70bca2ac2587c5ed161e56fc87e833515252c3e2f691ab0d5a0cd45498a5123de56fc77d814b17152a4e1438a5d27963ad45c3801f03f60684b2a911d0b1611a474a4a51875e37fa356c16323561b7cab191e90cc621ec3f686ad14a22a4c89c90909527457c75a45e582960d1c2f293cc94a3312c0a59689161d1ab60b18a9314ea432c75a45ed8d5a29440b1870106e6006412e965f0bda27c482586ab1f292c0629890da91e31994796830311e11ab658086e502c629ac00c870310ea1f54adf957315de27c459346ab950a052c5fa447588ea1ab4355945a950756fc46a8a83171d1d163848744a3df56fc53a4f419fde4e4422d4c7798ee28523bbd1e910ea210c7a0877727b943f65c5856914e93beeaa786ab0d6e3bea7a0d1e92ac621d43d388d49df313ac6b2963509d13b2e2b78ef8869f15b41a747118d02) (q (ReplayFast.packedGroup 6 0x11f473b80f51026203c8e08ec9021e41840858ecd015a41b406f8e1905e60bbc838905f0c9e11bc1ec94c110de1cbc2fe9092801741bc0058a6d20d60fb40678f4d021e3dca067d06f001629b483583ed019e3b3408a8f739f3a4182067ca6d20d6033c73b80f51f62418408c901f1ee63e8c0c181ab25f23bf27d8c3ed1f3b0bcc1779071210e417a7b9c0ad20da11f473b80f5267a3dca7cdc1a720013dce03b8e7701b63e6c77e4a6d815a41b423e8e7701b63e4c40988110ea2201c3ad8f7320c2043c08c81151e9a407c7668f6b14da3bf27cdd1bf0f7d3dce056906d05e60bbc838905f1ee63efc29a8f409f2739dc056906d00d303d4251400b815a41b4837847d00163d34085810f021a41840348ecd00ce407c056906d08fa39dc07a880f1d933b248328f930f7d3b260338813101e1d440078003010101a673b80ad251241b2005c0ad20da41bc23e8e7701ea025c0058fd900d207bc86e400b815a41b4837847d01ea002c80f81131d9a019c76490651f274d7c8004f73842a419a7b7cecd0076019c83080ad20da11f473b80f522b2128c15f880f20be41947a0c3892001002e04b80ad20da41bc23e8e7701ba3b243f7800f00ce00040058ecd022a41847a0906b22b2118415d82c3057e18ec81a93a520bd3d060338ecd08a243e2764ce77015a41b407a924a9cef02b483680df086210fc21c906725b241a2739cfa31c9f322483546078c9e0e14a228607299534c621882389913068c0d39001025e393a056c0ad190f1a6c8384b0fa70a400255dd35d130e0aec15f9035152b2a5482f4a81a37e3f62244cefd0f7e060c53340ad822e04447a6811b203e12248338ecd0076110c7288189015a40040d390e2823b113488240ad8e9e1d6c08e9061022e3b340888f4d007603d405682bf0e930e2482f4489823a418417981171d9a019c0888f4d0076025c08d901f01ea58bc8348489087a39443a68749107d29b63df8a67a37e3e8a3a4c1e503ce1596800935f1fb1137eae390f4858b137c73b825909be15945408e7714ce554c3898749203a0e4c19a819b071a0a7c162474989be15945408c871ced15963a4855d2aa60e5c2b292d32775159633284df0576093caa944df89be15942ae955327c24eec3a4c39b02c646ac3a444dfaaa629b42b293bb14ce2aec1d78c89120215e49e284df24692aee5338a6d27761594aa9855d00321ace0cd86b295034af46284a6d8aca554c2ae93e093ab29b40a289ce903f0e648a745d38982052cab844dfa8a64722155c2ab05cd067e0cf9014836f159c0a29475041206da243c81f09bd108e1778d3e860f03fc8ca417d82fa09aa17ac6330c4a3f8c7b991ea85bf0b7c38082f5135a1f8a16fc2f50b7615cc4d685c105be5994211807105ea0b7c2e089ad2cca108c1838c8c8847208424343078b8216ec38e82f505be5994183856b0ae6157439089ad0846174c410c5f90819174e24386311929121e11c90768847094c2f1842307fa01cc54e90a704d6238434e82b316e5108e2f1840d04a6055cb328fb91cf611146488821068d0c1e4d68ce905ea2eda16fc48705be34544d682f5090e0b7c454840d060e2cd412e837b208d0c1e2dd8573135a17041118157146602447cb8fbb1f7239ec12e826108450b7e17a8307191e0bd434e91670b8216ec11c83070ba618ac2b5871d135a0c344ea8b1b1ab60b7c51b49d58b7e1bdc58745d3a8021702183c5c105ea08e44d6840d060d121e31889ad237a189469882f50b7615cc390871d0b821a7464d84871b9e539c95f8fed05d62cd47fe8abb04b20c7c21c8a8105263ec2243c5c10b761c7417a8c9b0bf6174c7ae8307a802282217ac5c1135a16ec2b9905305ea39cc0ab80650ad61c8438e84871d921afc34e82eb16e618dc3168451021a0c1ca25895324e2086c1bd819113a93b262dd85c1135a15cc829863302ae019431b8a3315fa3e541e5837a890f39cc319815700ca1c8438e863708b628cc0898fef21d21a7400f802305d63b242368afd1ede3e7c2438f9a9ce718cc0ab80650ce2037c24e86851fc218dc7a08deb14661a740028afd1a2a2e6468e8f93057e190a243c5351a050bd62dd856b05ea17042b98dcf135a055c829806508621c8438e85a50d3a18cc17586371eb608545198afd1f323e4c7ce8f9f1ce63e6c24381012d69414e34e85bb0ae61c8438e89ad0b8218cc13b826b0c5a44645b9824104de014cb54845aa09700f46f74f91a09e063a483c491120d25d633689748c9b19344e4c9c91f21411601093448e7f403439f50438a62166210ec21d01e52f3e0a8892295fb2bf45ac8259179d40c6101897c9e870abc1274c3f8e2a42f48f6481d8ad2500a375c27708d917965e3918c86971bac1a58c3f10cd15a640e87d51e8615a42f250238ce6197c0d8476d8cca0e3c15983271dee439c6cd908904ee016412291250eda4474a785011a196366a7fed661088a10e47604ebb9d7610f48214fed8226437a7f2c6310c6646ac64d4fe38e0647a43708cd69faf0dec4fc42cb8d3a0b2cad04fd387220acc98d4cd58836326a4eaca3713a92de666a8cdb0ce633623fec06d013a12043fe47a385e20a4c3d14b1783c20774097961a95db2bb458b825916f13f2631b949c9eb7115c9404b3f967e2e8a57fc9051b0e178c7ad8afe9f57) (ReplayFast.packedGroup 6 0x1a4800812907f63d341b4901f00d240040d28fa300ae000c098801702a501a600390671cee02b41b4838b080a3b34743874d0fde005c001906d01b604ec0d0938500d10fee00390671cee02b41b4838b080a3b34743874d0fde005c80f800320da036c0d383fb200241ac09d81a10a623efa1c5c01706d2407c001810b1e9a0e2c0d58fa300a2446a1c5c00720ce02b4836810b1e9a0454830800306d2407c3c08e7724061d643b18785103230cc8388361070e1d0c7ec915d2001005e003906706d239dc056906d03460e2c00b90010346001c833800306d2407c3c08e77015a03d476684051d0e1d343a987850f3e04a610885a5222214c41b0818f02523f6200bc1a3000e419c0018369203e1e0436886cd0da639dc056906d01ea38642558ecd080a019c74393410ea23d34087801720c23dfca5f905f20d611e466644ab8346001c83383691cee02b4836838b822a042c8308f4d24061d8c40c8c330e7e41c2003c4ab1d9a042c7a6811520c2000c1b4901f0f0239dc056906d01ea036c2d88607034e0fec800906b002211e48ac838b0002001c3de905e8c0f181c2558ecd00060da480f8781015a41b497387a1103220fc3b483e52d5a41a241fc0ad20da181c1b4901f00061e04973879b0eb612ac766810b1e9a03d4055478183ce0d847ec476982163d3400186cd0da6035c70c8045008640d47d181311ccd181e1b4901f00061b4436680db1c3205fc0128fd889570da480f80ad20da037c2558fd90a9a418c83443fb83560fea2a6c4f70ed112ae0018137243110161b480030da21b3406d8e19004a1efa1b4c0030da21b3406d8e1902263b34255836920ce035c06f80dd131a418406d89531e9a044c7668e771dfa1d3c3ad803b00061b3436980f501ae38649ae898701560aec00890350346400403092c3035229242028f211f450da606b80df01ba263483080db12a63d340898ecd00061b343698e77015a41b407a8e1906d240042a6934126ba06a415d82c31f4640d4098805d17ae4b0c1ec85e32a6d153606d81131d9a000c36886cd1c3212ae0128cb086d3036c06e80df12a63d3406b898d20c2044c76680031cee00441b4935c80d314c40344369801632c2008c0030da21b343698e19057e0042034cfbf20d500467bf905e80170cd49fa40098b62062491f8e50800712ac83380091d9a01a47a6810d203e0624056906d0b62043c8308067001639dc07a80db01ae3864303906908f61e0483882f31e6e00446f7880f1fb2000c01e803f107e05cc7d1903503ca04b41b4900124be2f5c2a680388f0302b40348f4d021a002c06f87330e86362c06946078956419c06f90628957002476680691e9a043480f8189015a41b42d8810f20c2002c73b80171d0e1d5c40c8f371e3241c483583ed0c1e4c0a034c0091d9a036c3c0806920ce035c06f800b01ba12ac80f898d20c200247668e77015a41b477e935d0e9a1d5c15d82c3057e1fbc40c903520be48cc9d290710c76193ca5d906a80d3035c06f800b01ba12ac80f898d20c200247668e770c0e01a49ae47819962061c533460780123b3465881871f46036c8df44ab80123b3401d800b1cee02b483685b11ca21d3c3ab875b103239dc056906d01ea036c7b580ab09463e8c23c8e4e87f732247d14009801639dc056906d01ea036c08581131e9a407c2d8800920ce12ac0d181ab034e3e8c8008c8907f641ac298847914063efa255c10b1e9a02b4836800920ce044c80f85b11cee03d4901876305df2064255400980121e048344009815a41b423d8113203e042c7a6800b1cee036cb56881310224704403875b1ed63e8c1778009083e13dc54042ef82163d34089901f1ed63e8c07a80db01560bbc0d18565834e14c427fc3fb20010bbe07a80db1ed602ac7848e72819f17e451b401782163b348348e7701ea010404087570ea22064056906d021a407c087906108f601b473b80f51c32583c254906b0b4a06f4800809903ca005c66690710c0e417a005c0ad20da41bc2d4800a80d30aec16182bf206a417c0308fea801702b4836906f08fa39dc005906900d23d34177901f0226046476690610076033c8358f6f22b20c44a0f40cf82263b3401d811920c2033c056906d08fa39dc07a84a3283e204451b875b10d60aec15f8a948913484c7ec42ef812e01b4056906d1cee34fc06780ad20da11f42448ecd022a4184177905f1f262044403875b0aca41ac1f084ff1e81159607a80dd0c9e261c81a93a505760e247cd80ae891302b4836847d1cee03d424488130945122603b82051cee036c24440cfa0e2033c83081151d9a046480f8e77015a41b406d87ad102612263a88488884314c4a6440cf812e01b4056906d08fa39dc07a82f31e6e203c41f906503de1592034c00b20d201b48378e77015a41b4087810d20c2407c067906b013a01a483882f31a7d01a683583e1021a407c087906102163b3403680ad20da41bc73b8671084201a4833442188fa010478c941f1026204481382990fea201c17784010c8652ea034d06b013a043480f810f20c201b4056906d1cee01a4211905e80d3016c087810b015a41b4034842105a63faa210cecd146e108481a40698eae206403440cf815a41b423e8e7701ea033c25440699cee02b4836847d00d1033e086901f02163b3403680ad20da)))) (q (q (ReplayFast.packedGroup 6 0x10d40238003000201a40e9c8651d9903460dc901f0142011c0d180110b4a000c00080ab0eb21d7c3f7879f042203440f4906f093652fc5dc894120d6523c92c41c9808e068c00885a5000607240dc901f26121d920e4d001008e068c53080aa834f1e14a064129896643e2034cefd01ee46ea008c69f034600440d38431000601a47a684590d4e3b348308129111501a634f801100ae4efc96e8e1903a50046008806920ce017cb338fd920da1a3c2d8901f039241bc0349067034e10c4001876920d213dc22b8ecd0a9a50148838c612002153c835800f04851da603490670892069a20fc7f90ef2107c00a81668d1f000c50d42ef820e000c34741c9802207247ec812d00d2316c83341c989ea1da48364069a0da069c218800300020bbc83785a908fa072480f80691fb221947668587acf21d5c40c90c480d307a4083847d0b52000c27a87810b0e14c40349001205a4cec3c14069825e56d40d181bf00d23d323c0c1071072205425141c985de41bc83681c91fb213d43b4c5a9000628e20e4c00103e621940e442ef85de407c8fc800105de407c0fb906d03933b340e4822685df0bbc1fd8ecc85df41b42d88107034e10c4001967905de1d5a39fd3211e991a3e77e96390e9d072600181a303921a3a34fc01102ad1a3e9a08f4c8c0f0cc47b194728803534476641a780221f32067c6390d4e033a008c003034e41b400886070802282a296c4f50d1d1006296906908020f940d3906d002216a4347d2f520dd10063478ecd034e41b4008852d20d2419c6118423000659e43ab88191e321002347c01100025342303c001087e11148338ecd00be02322a6c003280a1534883901f18c20d8c800452d834e41b421c80110956323a008c1a720da134c218801120ce308c3479069095614b43038f4c8d1f000c2288ecd2cf21d5c40c84231e32436c83546078022308c8338431034e41b426980030c0e41a42288ecd2cf21d4c41384230a51181e00890670862069c83684d30006106434f845b0ffe209c29485b10b52407c83781f703925972008c431034e41b426980030806115c2248ecd20d200447a691ad203e16c42558a388023000c77e87571032004427b8fd924265ab480f401180063bf43a988270e9a1de40c6852920d616c42d4901f20de484c15c80111fb114b634f80470d1d13fe23e85a91bdd12ae27984f720de486c7ec44238b6216a480f912120dd10169038ecc880343e483543fb8002481a1c5d67907ba0da6466874e834f069c61180030626439450b8a1b0a16288a189c0030b321f148374311a43241ba0d3c453034d090e8d68f4c8427344c29641a78002373483484e700be000c70c92771bfe35045de906f20d613cc8ea93571e9a06340468ecc831b10f4007401198c24002007d2531df9000e001901f001e00420c4d62f20d104a615d82c31efa40d2007c00f20da02be22c8006815b47e480f40a982ae054c09984e8801f003c8c8800f0006407c05491ad1f4502a60c38ecc801f003c8338003203e000486f801180223b32022c36d0c25005e07e96a50155003e0078ecd0006407c008c1871f46484c658400f9e9a000404884511d1e41a2005c47f08fa41c458e906e800700040c48ecd00063f640bb92071f45000e00181851f45001e0008090800706247668865000300047a6810b1d9a043c830800720de004480f80ad20da39dc005800320bd002e033809b0845000e1c280028003001c8378011203e02b483685ad08fa39dc07a80970946204440788150eb61e7c005821301560004022803b001e40d4766926320c20c4c057400b802e3e8c008901f0016036c0d181a709fd005e056906d000e41bc008901f0b5a11f473b80f5008606ac62e80aa8023001c83780df01b603744a981191e9a418400b8fa301521e240948011200207b40d48125031904a6054875d01b6037406f89531e9a044c4358ecc8153005c7d180db01ba037c4a98f4d02263b340018e770ea23bf40bc83611fb1005e06d80dd01be254c7a681131d9a00ec00186cd0da639dc056906d01ae386409880170152090c5eb83d904de09a42f185f90576419c9b69621080102a606d80dd01be254c7a681131d9a00ec08c90611cee03d451b90351dea0b0c94c874e802f046483080db01ba037c4a98f4d02263b3473b80ad20da017402f8a37206a419c77a82c3240a4db2005c00700061b4c298800b06d240042aa871d0e42005c7a681a70352407c7d1811302324184054805d146e40d417582c315dd02a6001853100160da480080171e9a06a47d18131000e3f349664017800e000c29883691f9a400400581a3021a407c0d28fa3026246d2005c0ad20da001c837847d000639dc07a80171e9a04a480f811302323b34830800b06c23f64054963f06d24002054c03b00ce025c3c4878b0ea21d7c06a8ef5062202a21b4c38700050d8609b92148017001c837800303da07bc800800b1fb104a6056906d000e41bc23e800301ea16b40f483611fb204a42c3883d0f4205fc1084129800e13d4837406998ba480a00bc00306c202b4836800720de043480f85ad021e41840858ecd1cee03d406f8fd90f7e1d943ce87990f421d4458a88191d0e41a479b90672596183c8384007800639dc05680f506d2407c3c0800720ce0e2c76684051d0e1d343a987850f3e) (q (ReplayFast.packedGroup 6 0x68c0d4900106363f64200835b20de16a41fd4401800616941fd906f0a9e4e14019960c87f711ec58a924a863707c4ae090ed026a59542dd411d88ba0bbc0058fa3000603e40f481ab0b56005410881310f3a419c8e08eb302390bbe76680f7011341ac0058fa31d9a00f4001808909fe41b2044c00b1f463b3401e80030002123404484bb086202043a687f90ef220147738fd908a612340058fa30006419c26d8eb320d256f486d93dd05de407c2d58a2a85df18ec052800124e20bb434390710916188433d4129855241a2044cecd0112002c7d1803d0006419c22180810e9a1fe4759812920d1022676682ef206a000c00086a70d36418451b907102020bcc04487550fa246a418d8f4d05764da2177c4530016000403085f9096208bc2068ed925ae248c275422f897605362b8840c815b0f9c75090da802f10e41809068802b41b407e800b1f46010c001801720ce10fc26d92030f521d7400a814c802f41b407e800b1f46010c000822f07ca02b483584790156005c3b18431088a206476684a700aa1dac2d4904120dd02b611783e520da002c7d18043000602b483785a908fa37bc76690db00aa112c75040ad845e0c0483680ad203e0bbc766844b21f102b6117830107ca00040568311814a000c77e90db057214c40e49000845f41b40058fa3008641a421c847b002d074e04b800b1f46000c000812303de46bc8b082ed0ef631a43ad8f6b203d07260058fa3035204943a6874f0f0a1d6c0c7800b1f4606a400081ed20de125c5088957091104b60058fa3034a0494001812d259e3b340989066831b002c7d18789251d04ce86d906882630f9c02a845510fd04b60058fa303ca1ce483680ff2b9a146483790672bb6434c8348531087a1a52090c53121a50476b5d906881a33acc8c392ce808f59e49138f1880170044023811d1fb204b4068906d024208bc766800b039104862b892130b8503460689069091e04c488580d120d20484023801107de057479041318966004208ec0d120d238640c68033026204cc0e9906d091e04720e9c3fb1d9a063406890690242419c70c81d308fe1874838418d8242419c000818d0862110c200418d808e06348008311080a3b340288152880b407c0909067008e00442d2800302b61d4c3cf8d23250a3d32188c04700220004188906f0b6e41b48fc8ecd00161cfa188c18d200200442d28003000213d48168783220e20a43a9852909a6101402380031dfa07268da8f4c831b0484023818d06c6308c0ab418d831a41bc27a80d120d204848338047002216940018001203e17040e48ecd02b61d4c413852909a6055a0e4c05126590636090804700224c1c0ae815682b7010472840d18242419c02380110b4a000c21a80d109a615c4274813302b63f6427b963110461fe43bc8b152bba31848378b0f20d5056e00880d10ae20484274813309a6419c1ed84350006484c80f85db062103460909067086a011c001800126423d34068906b02b63f641178ecd21c63bf40c6874d09e61fbc909906f1e12407c100856482b703448358001008e4c847a6812120ce10d400184f7001e1012068c001008e4c847a6815b20da106400885a5000603447ec84f7039226ac2db901f083e59ac800441f9e3a348a068c12120ce10d40238003045e3b3477e874d0ff23acc83795c101a10726023812120ce10d400885a5000613dc98787ff220e209c630852f2002019409789b282b70484833843500221694000847b01fa074c2518ecd102621948e095f11fb104860238003024241a420f906d1cd63d340ad906b03923b34255818c8393107c0e4415b883e41b4090906921aa3b3421e841f20da435476680471cd63d34090906900be000c77e874d0ea61de43cf88270a5a134c0ad812d025e3f6480084f718c114b602380110b4a000cb1885291fb213cc096921320de4e14296441f824241a40238003000210e420f88130ea24c847a68efd0809107e0909069087211ec1fd841f1d9914b68008d23203d107e00885a50206128a0b3c457191d048602f800102423b34225808c82430484b17906c8243107c7a681210017000c2228efd0eae20643a9879f0e9e1d6c07b804700221694251847d08fe11e4837907120d64e140528abb20024184691800b203d048602380010e7e0f94224812d1fb204bc80081eb026604c409080110b4a000c70c852d02ce1df4883879d0ea6348c80f91cb1d9a3bf4222906d091e44122a6c6a720c1107e00080472641074e00885a50006161a023ce190022011c7a6800100ae18320d3d0d51d9902b69a68ecc808f00440d381d3083e40040d3901f015a3b3402390670142068c00180012c5e41a421e8efd0e9e1d4c3ad879f2b9a41bc2488bb9127a122682f8c1520c1107e0d3901f015a3b34023906700be00442d280031a461e743a88efd03a610f4834859d0c4a26420e9c5730b85069e05681a30372400424481a71d9a03dc3ac9412815b02b42a6906d0022011c83381d30002068c2d28003040a17043479069087211ec20f88651fb1107e0f3876509ee107c3cc468f88964bda2a6c04721aa419a121d07105e641820e9c0fd039343548364047808e03dc07c80ad1d99011e00081c91fb2011c0e980d1a00200442d2800308863bf43a9879f1a46484c80f404783923f640d180d120d2) (ReplayFast.packedGroup 6 0x19c068801720d6013c24181e9013a000cb17906902621074094830723c6160441d869b0cfa41c2098d0d501aa4004094801720d60f8486a8ecd01fe019c027848303d202743fe87670ede4704403883d084a11942c48673190d04a60fc811d8142000417680f3092641c4179854c81ab3b3407f800b1f46019c068801720d6013c24181e9013a000c29a91091d561e2c3c280d50f32083c07ec3150a99033606880fd2002028408e81f9034e005c835804f090607a40058fa300060004033803d01fe02043a687530ff21fbc066879f05da08440798493091e41c483483e12bba58b42bd867508c90476027800b1f46000c7ec90d51d9a00f407f80810e9a2c540c440fd809e005c835800b1f4614d434a81a681f300f472891d3252103460058fa3034606ac7358f4c809f005c835906f009e120423c906920da0344aed906681a3005c835804f090241a424290711a62002c7d180d11d9a00f4728874f0fe6136c1ee83fe81a3005c835804f090241a423c906d090a41c42278238818f002c7d184db00063f6409194d91d5a3d32061c1a3272102b6033844301fe45ec0ad404f802e41ac0058fa30186419c02584db07ba013c766844306d2056a027c00b1f46030c83384db20de000c000804f20e240344a08f4d01423ab40929000809f002c7d180c320ce012c8378203000202b4248897d20be081417b804f127a028404f900103ae2dac7a6889d2385013e00b906b20be18fc0058fa3000238648308459236e40d411a91f51e9a013c25d40c3815a069c05680c3087a0622061c00b1f4600f48378203000202b4248897d20be39443a7875b01863d340d58c150a99030e3a687b704060004248897d20be005c04f8d511282241c15d948f05da0a9a056c00b1f46000c83685b1015a412c76640ad81763d3483685b1020e41bc0058fa3018e030c83480ad20ce0654a4340ad88ae02ec05640c38002027c4a090710406005c835849b018603cc4be82ed05fe417c8308f37102e330c41d90670cf60f94225930a818f10c421f843920ce4bdc83440c3802e0004806820312fa523a05dc00b1f4606ac00a40ada9b23d32044c8071f7e14c434c8598809f3fbc1b593ce802f002c07c8f4d0112013c00b80bb20ce112c05640bb8186068c00b83ed092a031c80080bb20de07b40058fa3024a000c96787710f0a3e42061c0f91e9a022402780012339005e07c8f4d0112013c000919d017641bc83484f30112002c7d180c72002049400181a301a2419c098906d002e059a044c0bb20de03e47a6845d1c323b3404480fd020203fc8369061203e0aa498a9069087a030c0e881cf0d49030e279800b1f46000c735806520ce136c1098eb28177125c0058fa3018e400409280f91e9a000c000811d20ce04a405e80bb279e068c0118ecd259e14642368771018614c4978412980163e8c08e90670096125c0639001024a026407c8f4d0006000415d81330046013c02c846d287e3b3481a85310c76019c2218695203e091c17682ad20be08d415287bb0ea21cf4b3c83db025241b2099c11d20ce152c24b800b1f46031c800812501f23d3400180011c3246740d192cf0ee21e1409a901f03a204cc8e78c2107ea14c40c781eb1fb24c140b6413580163e8c0639001024a000c9678775031904ce1cc8e1900c5047607c8f4d000238649b485432c2a207c9c840c781f23d34000811d20de031c0d193772709031e063906d023a41bc24b854f2992419c0058fa3000604d47ec8123259e1dc43fc95f1026504d608e906f092e029400081351be64cda0cac7f510265ab208ec0c720da03e47a680030b5204740ca81bb203e07a408382110f42206400b87ac832b03e47a6845d018e41b47f780fc823b03e47a6845d018e41b407e81a31fdd03f676681030111031e07c8f4d08ba000470c848d01fa41bc08e8549018e068c7f7919d205e3b340448023020203fc2379061203e19a41e982d921b250ca063c11d0aa2386400080f91e9a03f483780c7032a07c47f78e6b203e3b342a29066818f04742a4800b27ba000407c8f4d1f462ef4063902f1cd64b14833806509b62afc096c3912d0d031e08e8e19000203e47a680fd20de1234052845d0376066480f80c708de04b476680ff011104b602793cf006e0c3487540c78b56002c7d1800307b20f9c1f6906720d2136c21a84f3018d047670c800101f23d3407e906f091a002c7d180032b4e532486d846d0376419c83483d9203e136c21a85da81fb02942a781fd057211c4ad380230bba071405d86692752435c34891dc81f3002c7d18001014e010c07e901f01f206ac08e801520de04b4800854f03fa434c5de906709b606a47ec8cad0b4a06f20d4c54f091a57048e78393056a4dfc0b28a7a825b03f480f800b1f4606ac00a812503ca06343ba8737025a419c3cd90d30f0e3c8a07ec0a500163e8c00180fd1d9a03dc0e99069087a3bf41779001035214640e480150242419a177c0fd08ba0bbc837854f21e6117407e82ef20de153c76681d320d210f424b80f720da00540d195c121e210047ec41d388ba03f4177906f1d9a0fb4180831081fb0d6c1f690d106b612540058fa320da00540d181a920020c6c7ec80fd297e41ba07ec0fd08fa13d40e943fb80024d321adc00708621164834800b1f46000c836801501fa))) (q (ReplayFast.packedGroup 6 0x41b2000c007009e407c000804322160fbc022906d002a011c83781f70b6e022c1134015802a419c00784431d99011e022906d000e010c885802300163e8c0078ecd009e407c0018e19008e360477e81011e9a41849a593bf24c24c7405b4047991e005c8358483002a419c1ee80030e9a1fbc22f85850d32284a022c01720d60054833800f1d9a000c2209679008e1d343a785a50fde022434c8fbf202e41ba021c01520ce003c7668007002e41ac001848f093641b483784412cf2011c647874d0af63a2a00ac00707ca442c7ae9173009e407c70c801506c201140ec4015800e126c837800f1d9a58bc836810320e211dc2fe800b1f4600f400b906b013a000c7ec81ef0086005483082f3222e28dc1c485f900c20df49a74043801e3b340819071002e41ac04e905f291e0bdc41294c2802b001c24d804f203e0f34a4f95e31205003e00383fb000e11440058fa320ce02bc83684db087e3234833801720d602bc836843f00163e8c02584db27fe14c400391550846324a003c00b1f46000c02480ab000e003c86a90671e8e136c513400f9d9a003c21e9068801f002c7d1803d000e02ac024801720d641a41f0806d009e407c04e80031c32003caee85cf1e9a200c0dd8757200202146c0812502021cec830825524c240d402c82da800f0054218800714b50056055804f203e068c00a8f4d20da010c05d8103016102ee00b906b009241a4aee88030eae02ac027901f034600547a6804300163e8c0018d81016345b47664049809202ae021804f203e07cc0008225073605ca024c04320d213cc8378049003e4862024c04f203e010c0f9800b1c3201240b9836d17fe1d2c3f1408b80161d2c3e64049a0d213cc8378049009e407c02181f31c32022c055817326be0db41d38bdd062502ae024906909e641bc045804f203e010c0f980010459022e0d1804f203e010c0f9800b1c3215cc2db817302de005422d836d00663d342758d9d08290126027901f26aa010e8348fd909ee02b40058fa31fb2048c00b906b20d20f84240806d009e407c04e80c32bba02ec3bd88070eb63c2423085310c76012483785352002022c0d181bb1e9a010c05580fb01621cec83082bb04620a846d0905e8117013c80f81f10862022c0d04049a0d2005c83583e109023f64061842501761dec40384610c7617f402480c5893e1ccc8494049a0d2005c83583e109023f64061842501761dec40384610b9a3c24aee8431015a002c7d1812300da02740008e1b20e2523c2ff863d0a6e40d4024873b046e0e2429990008177005c83590691fb2030caee843107c21204056800b1f46048c036809d000600044508c6120de400429b9035009202ec23088090e7a08d43a440bb800202844a080170175030e0058fa30246005c83583e10902000c00087fb0ffe201c88384611142318483790010142250405dc389291d02b67ec9069002e41ac0058fa300063b3401e80bb018602b4aee40c38176002c7d18ecd007a3f64091801720d641a41f0848100da0274001843114b61a6c83880c320de07bc45092e10ef61e0c118880710061184212863b291e19d48d7810101ee41847a682cf1b41030e027901f0002019a05dcfd909ee41a2056c7ff1006441c3ab893f22c1019e2db8d40809f02b405d8f4d0186013c0338660809f013c056906d0b5a041c00b906b090607a404e9287015a02ec7a680c520ce030c027906d0b5a041c00b906b090607a400180c7019a36d483882f305ee418482f8e91034623ea066c0c3015a02ec7a69069019a536452d40cd802e41ac1f091c1015a41b406a9096818f02b4027906d0b5a041c00b906b102643ba062c0c3015a02ec7a6804f20da16b400b906b0006011c33040c3809e02b483685ad020e005c835848300163e8c21880c320ce012c1ee84a310261fd4ad940c3818a41a421880ad01763d34027906d0b5a07a40058fa30002112c76680c301f10316218801720d60f8402780ad20da16b408384830946204c06a91c1212d02b6066801720d60314833804f090607a404e800b1f4600040568ecd01fa4004050811d018e07e40948c8f086a41a424780f31bfe0314833801720d6002c7d1804f01fa400408e809d090607a406680ad1d9a031c06885312ad20e4c102900b26fd047600b906b013a0314833804f090607a406680ad1d9a002c7d184db07ba000c218844f0bb641a2068c01720d602740629067009e120c0f480cd015a3b340058fa309b616ac001811d104604c421880d10a5104c60058fa3002e41ac02780c520ce03f4800809d090607a406680ad1d9a0f7406381290b0620dc403845e8253386427993f520d2123c975842d07de4fea08ec01720d60314833804f09060f743f7845e81fb04940d285350e6e3ebc75540d589e6013a068c44f09e641a2066c6a70d36090a062c04f03d2002c7d1800301a203547ec811d2a3e1df4883879d0ea60334062820f21aa3b3407e8ff8819b013c06a8fd9023a002c7d18123019a10c400b906b090607a404e8003235e37dc07f90612d2a3b3208ec4fd03110356066843101a2005c835804f090607a404e800b1f46000c70c90d51d9a019c01e80ff01aa40040fc962f025241a429883e12ad20e4c08e9117060e1ff42bd91c1084a17f406791d50c622c2a094c0cd21aa3b3406a900101fe) (q (ReplayFast.packedGroup 6 0x192c2c6856b06321b2c0ce855282e706ec30d415b9f5a39e47b48297146104e61e590e4826b3d1c7b3824e82670e6c0b14129880e15c49ea805d01510496181917905c5033e37885d280030494000806f019d047e18594a6819f46ac3188633193646ac3188625113e46ac3188d21023e46ac3188d1d000215ac36c8ad70c4a46ac3188d19026a1734339860310a2225c4268855000215ac067811f19a60e0a067c001098e04ca056c631221d00060998001024a15c42de40938efe288a017c3552415000610186250c664c0431880ad000249b491d923d2356346467b8c9b083a42cc776843f012642aa000c0cf005e19ac2c889550002048e39986a8800300bc06786310c4a18cc98080ad023e1b642d981290d362524b00801918060dcc1848d192146000413d8122819f18c409c8733235633dc05691ab0272189468c80cf0b9a2cd45cc8605075e300a067c6250c664c0408f80ad2356033c68c8cd9083a0dec8514139823e46ac66980cf015a15e43358b650c6636646f28625166a4c0468c813519ee04c410085cb1262315c18b8edf17b504c691d923d0d51033e8d580ad0cd60e8406786330c6218949808203247a1aa41e383c91036428c5db8caa819f0e8408f923b0c4a172a017c0e501c2168c1d086330c62189400e802d005e2f841348138805f18c473283910db203941b58633005e1894217801d014619ac40d90d7066604c44bc8c8f0a0a252a056c631019e038c01680e501c2168c312828b005e18cc88580d7003a0234015811f075e482c1d08373003224b405689a704f6242209cc0e3005a0a2c01780e52216035c00e808d2356269c4c98909238a2562067d1ab0c62033c09285c30c6615c45dd40cf8d4e033a098d29316e9033e338866b0db21aa42d994a10ce219ac35484b10c4a18c488a8633023e551409c83730032346406785931f0e252418480010c0242744be907f0c7e2d7413d8c00819f19c433586310c4a047c09c801906e61aa4258863316f2168c00c8d190af203b41478f870262476c06781cc827319c433586a9025212c493486710cd6445448386a882632d745af86e9169504a62c983b51291049633581250b7216d416f81290d510496335919902621a6c35385b7097212c409286332cca17e43128631023e19ac36c93e527a245c49ad815b027218cc0398c9b02e60bd44388cba82b70ecc1d7917507620dcc00c83df01e504c69f281250cd6062435486332cca18c408f813122e23d740ad8c9b075e0062098c66b03121aa43128631026105ce887863302e50626092863127c60b548878c0e82e7234417a8c9a824b18c4092416d8dce315209ac6e70dda35da092c12502531b640134125825219ac36c81250d5216e4a5041258c4a04a41d08223023e04d409280f107390496094821b023e18941d0813516461b643358125294104d607180e50d2d04a633586d927a219ac0949115263d04a68d5866b0db24f4431281310d1a4c7c089837b026a333c1458128826b189431992bf263e12e41bd811319a904c6319811f0cd6366478785cb0449047e0b68135023e2b7c099411f8ba204d40b9813100463c3423693230d36047c94181250b75047e2e8813502da008c0988f0d08da4c8c34d805300b2170434d811f2cf625020b9c135004617440988f0d0db20934341932308da0df4136416d826a18c431985d10cd617ec20587e2826b18cc04781351fc9056e2fc8fd6826b04c4335813502b605ae2dc81678b6a0b7c354415b826a04c42e88f0d2cf61b648a781671f0a16ec34d95a102d631a40ad8edd0aaa3f3426782411c99056e34d932302b656820b5c1670b761a6c15a95a082cf04d431881310c6618942e88f0d085a59ec33585b7232e0dec20d41358262189409a85c30d365684a259323097216f431886330ba23c34216967b0cd6059c235858f01e64de40b585f9081e46ac9ee8b35237e242c6ad8a4082d7174490785fa82cf1a6c99195a10db2453c0adc5d10cd6440c23685fb05a20b9209cc37b039904d62b881338c62468a098d2510ba219ac36c8131064e0b9431886250d3a04ccad0801f073652848b483a1229104ce928832705ca174433586d9026639342b88af082671a74ad082cb241d04c6928866b0ba21a749d49239026215ac52141318ba219ac23694c905ca0b2c2fd4129946e2cd2092c5b505bd048e68c8b4b083a2c9208ec9a515d6097c583410795a22d6c12c8bd082072b945708a8f29d629ca07ecafd1c15005e4c1801681f71c6c363838c81f30d9c0b540f79916367c1058ae881ab19b40cd856f15ae0ebcaca86c705ae228c54689672562423435440d186f20e32066c2530c85031e0b895830325030e0ee84a5277d02eea6c8b16816f1744043826504ce59fc2358036816319c432140af80ae04bc0df8152815709ec001408ba472464c50740898b0a31ba042c6a325a5020605a82e680db3bcc14b908e809f557c779404b86e2000a024c56f0d65011e9f788490fba0d0435b878c808b46fc0b7813909d9010e2249172802f278412c89d2802b15cc032400f929e002e1868318800f3e547d682991cf1000e001800f1d9a0004218800b1f4600f4003801520ce111c836810301021d5c40c80172c1e41aa00ac0010862002c7d1800f1d9a00f4003801720d6000c26d838b089a) (ReplayFast.packedGroup 6 0x1cac13cc93b19e507b6003893b1ace363c28486371929064600381eb1276456c1fc81910c6e18c40f68279176614245c44279832218c48ad893b03d6001c1fc81ed0c6e372464a85091acd07b66168d8f178a0cc412f8f82832318c40c886370819064638386c9032207b4213856d2992021a0f6c191000e24ec87286370cda54d419391d921290046008904d052a3bc20c8c007120a4434a9a40078e0e1b2c0038571111a18dc3188ef8800f001c0b5c6d72c0219b4a9a832702d5001e0f6888d02ae18c4135863703d624ec8ad8279000e1a9c2e095a5032109e60ec8190800f001c95382a883db18dcb4980911c86088ca2741eb83da07ac49d8ce50292287a0f6c1eb0e0e0504365893b22b613ac27687210c6e18c413f9623241606460c88a1e83d707ac49d915b03da09e415c819316710ae6318863703d61c1c0a086cb1276456c27696231eb6482c4d08003032209ec4e6427fa6e23fb41eb427983d61c1c0a086cb1276456c13c84ed1342000c13d86370c62588c7ad8f01139909e613c81a303da07ac49d915b1342000c13d89d484f324ec8ad89a104f207ac001827b14d509e60f681eb0e0e0504365893b22b622343a58ce11342000c13d850d139d07b60f5893b22b605244e6819384f6064a0f5c6310c6e050438386cb22b607ac27696231eb6482c0c889ec83d7456c5fa915b029227bc31b915b0a062f9a0e9c00104d5072e12c8bb082d355bc685414383d607b40008169039607ac0a189e703a6558a0b4c1eb02d207b66ba84dc82d307ac16581eb039600040e9870b028605a40ad8c3e83a7169c2898cf082d3074c00081cb0e1607ac0b48143074235cc00c865d076e328c4c582da83a700040e5870b03d6050c32281d300ca47b4371903718f6262c6be41cb83d6135400081ca83d707ac0f68513144107b667a81eb83d6197c7c081432ac60ebc35741eb8cbe05a40a18b7f07f209e48aa416983d6050c5148bbf0e1a469451e8f810cbe47b43d881690dc6147c59c41698e0222fc3f182332ac647b440086b10dc61b845138a2f2aee19fc1da8d3b02d107ae7628c2327ba0d3c097819b193d072e6b4851314b1050e76282b9039607ac0a141cb83da3e040e582b902861c4c47b827f0a26258467a85c905b20fe445d90c719e61b7c6be8cf885b70ed425642d99e8e050417c8b2884ff288450b85c90dc6431c1fc8f4702820be44e641eda35625920e5c1cb0572000468d41cb83962d446ac85051a6d072e85f84d70ac209fc8634143828621dc0a185130785050e0f68143147e32620a1c1ed0e260b642e4814302b63eca0a1c2b900161c040a181ca85b30ae40f682cb8002143a0f6c2b90016157416586e305b21b6ca3193dd098e308c0a0805f07f2100c2038065239a2f5c36481ed00ca094ca9941ed8e26345c08290c703da22ec6d642d985720b640008fce85b30ae400582d885970ae400582cb23561fdc16cc71300ca40ec55a825307010b2e36d946327ba131c611805f07f2100c203806523a200dc5eb82450dba33c43898105218e07b445d8d6e85735534292865a855b15ec5694155856a39b4156817b02a90ad646e8d2705320a5c7c742ad9cda545a155c2a31ab627ea154c40d139a18645e142a78cda0374a6a83210d1a1aa42d986371a810a4e19895c52a120a4c1a542a58cda09aa150c3990e3a4a6a068c19b01a10a2e198922b28e505ce0b981bb1fc109e60a08efa84ab171c164825d28f1093626f92a8815302a427841cd93b21b5c89d86d706d6273412681cd2d2618ac353825484db09dc2154255940a178c2068ee314110736502825d0bc6103469781570c5607347cb92c904ee39ec222843d1f724d6c7db41cd8c56281412e85e3049a1034697866d0dae185481288411092430c3ee93b507220d040d2832f0d6205ac0e68371075e0eac1d689db14d2291c8a541cd9dc60732126ca05139a1b5c33683951d3a40a469789b5142a052c123c25d068e09f424387da8487210c12e8e6e8473057c51b89cc846f0f3c71e423580be09cc0a9955d0be2309a118c637139a2c6c2888b2883d7131c611819b03d5086e1359048842718dc58d41f1abca084a05bd67b016d05ce0f8817280d300ec034408187320202109c6631e71084683e82e0841f125c8f941f9aab21fa209bc6db196900be09b802e80cf046c03341f3898a0b120f7c5930e6107b636d8b6e83d715ac65441e5828a3e2a0e9c253187d074601f83f30f45073e64a89eb00022fbc318852517e1072619d8d9a831f07241b583911d2e063a0e4c2b30d8e59dc0c741c5a11206820dccc091861069e3188625034e30c468c8b5704f60ddc0c941a98bf24e446f541a78e020ddc31286330326069c6648527149d069e0d3869313a1069e31981a70a4e2c820d3c27b0a4e2fba0d2d2c91c95065683e90bb1ded05fe1e589a11d4e06140bf8e7522fe3a220c9c9a10005063e1c88a50831b2a7c75e418987220c8415540b7816e17920adc25300c901be12e83170f4e27da007c50719c1002e7fa806f28ce16342b5815b0312087c0dc96110aae1b2c0058279001d06260ad8cc102ad056e1d7858d0ad6192c0ad86d72a1e2034479837f2261056e0c481f50742192c00c94670b1a15ac345830d129a2c7c4ab811306ea330479a828f000628cc9af815a8313))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c00895931daa08dc16e80c3025e503c0ac92011ab501c600391d70c5618dc0d080ed22b601c447c81ed22e63e1c05c8a051cd231fa05cc1570a22051a038c63701da01c450f85110a0e329a038c00702ae18dc0d080ed22b601c446380b902f628140b0841d27d227b4281828d04f626dc7d38ed11e9e20847a281ab07aa40820bdc0070c6e01c446381570dae364c1e890d9024a001c0ab863700e2231c6c983d501720684076915b02aa0c0c108864d135e52a4000828a82c318dc46381a122b628144f6827b13420a4205cc007118e055c0d0915b254a0444735919d00420a340aa8a05052209ec4f64071800e055c31b81a101da456c0b09191054a282450280711b260f5405c817b0c110a968c893e927220a3408788211ab5058600381570c6e0684076915b0dae0584894928127d20a341548a05083a0c7c41091b91abe0f5411b8baf054a1702154c00725020684410815482c3001c0ab8637034203b48ad82a902c20ad472185c3141205541ea83030422193415c416182ae0684076915b259241f450481611a72141c5f442b5800e055c1548637034203b48ad82b5141205540388303214a08444e482b98a0e2e0a15ac56b0c6e500404885c1074249b2154c637140a2824721940101225a4c38e856b0b821d0c88a41618d56185413d81611fba3f6c7928e8f1fbd0a960fe96548517097400b8507167d09fe0ec95a50b7909e600b850d0d79089e31793028447055c8c891f9162d084e0d080ed000e456c1ea8af5221a0a248858d5a83d718ac14641e3889a41720d0c0ed139a144410940ed965218ac07641559b260f540aa40ed8c6e03b20c2c25d04b22e4a0bfc25d143905ee15a828d051e08440108ea8826f376c17541258bee0a92076d15b19e604dc4f786ef04f60a2c09b8125137205040a58a2701da04ee215917329ad03b60038125191e04dc4dc81410296289c0bd8cf322b627bc13d813b02fe0f2c076417fa2b6323c4d0831e81db323c4dc81410296289c0bd915b01da05fc735829122aa37fc14740ed991e26e40a0814b144e05ec8ad870127ea00cc07680ef03c60a3c76791610f0620a48c7852a82ff05046b18e5a80674f740d090c1003e00cc3188a8882774f7436b80dd01b60a3c148831f1cd6046c6b88705034204ec860925f003e39542f88a8882f74a04a6c8091186e231c27680db02263e242194137991e33cc092915b00fa04dc0f5827b02fe024473880dd02260a3c0c2817b1f8d05fe003915b02fd07ae0a28a86826f323c6798125000e456c09b81eb044e09cc2159045051a088c64786d705221c1411a422780fa1b5c2918705182e09ec73a828f2bf62bd46c941eb991e4a04048949d118e037414781eb044709ec2918c1683d73ea421f8fa4826f323c03e8cf3024a456c0f58a8704f60cc41a2825d04b22b1c53c866f0a3a04dc55b41eb991e07ac94094d9012252740478c37118e036c111801f0866595472141eb991e01f4679800722b607ac28e8c0704f605fa0f5ccf322b607ac1138b6704b20d1c00087d9219a3062113c57122b6109c60e8279068e1f644239555044d09e62b8915b04ba089e3b08c1883d715c467982cb0662323c03e827b068a00040c841cba50252742784125824a18ac679419184ba072a092c637024905ae8c892bb05d504962fe81910046023c1cb86d702d6453c9f08ee5024906462fe8c8f085604d40b5c5750ae61f3209ac3970dae453cb42915127c205ac206955d026905ae8ea8a08824b0e5cb4293e104d6456c063800722b60f244d0890b142d021617580531bb500461cb915b0ae6088443e81db23b64fd46c94007810a1c1c365893b21ca456c31b8631024a001c3e684ed18460644a6e888504e6166421589a1146e0044353841b1555001e003812504ba18c404281eb0e0e1b2c446815d02d6055c1358f94824b18dc04287070d962c6c4e6851d0a22148c59c815d1689001e3188637192a001c5a385111399001e3188637192a456c0038c190a2227ca003c0071276456c0c940858c62021431b8c95127645cc872827f000e1b5c092839502d619b4a9a8629059607d4585822716220aa462f8be2824b09ac0928a3b168e31d45d8412584d6107428880172091021615c85e322b618dc13f8085072a05ac193866d024a09e46a98a3684f32c0c13c8b04810b24ec31b917322b6439413f82b9000e171c2f183f90dae09ac08e85eb1082430c1c789a1010a28dc1eb8b03161a2c6c7fe872b0d4243645824085a2b60ae431b90e504fe24ec8b985e304d604740f5838f010a1a9c2ae8ffd17e62b645b142cb872a5a1a15cc331000e171c1fc81eb068609f43ec88470bce17ac12985e3127618dc13f8b1b22e6106c84883952d0e54d46f58b0b02364e4213fc38f04fd0646b498190852332bc221843d20e507b6215842d006a0a420c8c4ed09d2472ca2740078c621c1c365800703220ae40f5893b21ca456c0f682bb04d60b2c61e8da3020e0cc43318e0d228d0b2e56c8d108573157427482c483db001c49d81ed16aa2d2413cc6370a122c6a0f6c007127643948ad81ed1256306c61e8c35185a2db412e82a91876555442090c30e5507b600381eb127607b412e958d0fb2211caaa8279133e2f146cb82a98eda109a13cc93b21ca09e42868a5f03da09740f5902b1126) (q (ReplayFast.packedGroup 6 0x43c1ac800500720d8c8ab8f271e7e395c5378f58800b004c0f1824f000a45c47b0826a800b0e4c19a801303c6043c1ac83ad071a1bdc1a4824f0dae003406480970136071c0028f271e9207643e596191ea2398c0bc802883b3455c04b800501363cfc74a81770932568400b41c7838e084a087c33507260e341d786f7049e1b5c04e8097013642047a994c11cae06ec842810f207a076402d85a1047609444ce41d9813640f404b8f53254209440ec8910821f026c04b8f5300b24a8412889a304f2265a045c10f011509fe04b809b11da0b1c47f41e38726078a128ce41210506ae315896e802706ac12886d70512004c379918123123a5415983871d01004e144827f0356094436b809701360a2c00982911d023d641c382a3239e3a5487386f714c90a8e1288097000a0e6404d848d299a3d5c0f08f3f0b5a15d4670814911910a461c482b303ae53348e7428b8132025c04d954514f60acc797428984a2025c04e809b1eaa0e24789427f84a209fc1488f1284ff06ac128839904fe0a241458473052207742ba95928523070c9f0428b850e2f1c233805d01fd0a268e7828701862f1c9c7427f8132025c04d8363299a3cbc15991ce84a3094413f86f301660e6404a8099013a026c06a866d2d0e0a9c48d9189200a0b3c1d98bb484ff09441cc8099013a19b4acc897b0c6225b44b48963271a15fc418883310b222649ed886712e2247419a93ca84f316144c44251838e4f82122d1ad1965089e1c98226846f15cc9f042278f8230ba110c099012e3c2a109c7c125a508463e09656841b06dc46c41ed8ace237a0f1c6d703c507ae003897683c71f04a8141db91c6140447241d984b223f20d5c56f27c106868d9817f820a0e4c2ba86db229e3e020bed65f15ed05ee0248c4f02b315fc4474155898e45ba0a9c01d1e5104e61d18cd0825f057c0974135818609ba097c41b1409030e01a86690bbe030a07fc66904de0914061c2b1018503b601b8a492cc5031e5418ac508823afa061c6551ebe196205cd4d9233e023201ecb1914e62d7c5ab870928d900ce10689c4805f007c01891fa8023379c391400993523c446bb40078c6e00443e68007079618ac00483970aea1b5c8a7802f001200cca6e8f4702a20e5c9ac8b6122b6268412880111e8500ce00480330bea331a019d15b006600f431789a0807b456c01992d703d500ce3158f5b005e00248ad80ed072e15d406381a1008648246ad402f805e00242fb8cc6805f3eac004c009005e4644964805324c618d46ed8f5b015100be004802f00c217e413b8637082100be00387050c62456c0768011001200bc31b80c3167a1b5c44284ed1e2a1b4c6c9910d027200cc30f8aab1eda051454e402f8c6e001c5bb80090186004436b8a050c62221427687050da600cc01786411eba41da019d10d23b23c1a017c007140a002436b8631110a13b4369802f0c5635fa017c009110a28140618b3d00220684076915b254a49dc975862b00662e6c09a400981862cf400881a101da456c1dd83a1005e02e43e2803d02e23f240a980090c6205fa004cfd520aa406c76384f701fe079c020844320b2281400481e2807b2cf43e284d309e213b438e86cf2b0617ec0bf8fd5007a13dc0b09058807b3e7c7638fd520aa00f427b844320b2281486d844d20b60e2c82e40b9805e0e8400380c3167a00440d0915b02b213c4276871d0d9e560c2fd812f02aa364c57a80b8825f00440d080ed2322476c0b0812f04ba278c7b681450a1a2b52097d4a9028a04bc82e90591e963a3c82a416188a223e20accfc90c62054c076915b02e2068465b815912160044193827882b341148ad940882a7001c822827301da456c0b8801103420f5457a910d04260a24317842f1ab500be00383c9005d04d64df89c7137627044d88709199504be5668581055900be017862b22b62682017c1351eb60e840618b3d00220684076915b025e00bc6ad890b2c5e11243e28a051d8e111482e4135a2b64a9a097c1d9221a418c6ad402f800e3d6c0d0870501860044076915b054604bc12e8637005e356c48591730c4e2932017d58302e200bc78a85f11ca904be284850d0b5616c4502825d0c5e18d42298a5713e609ec83c40e98b562182061c0c3002215b41d085988187001c36b80e90022030c2638d850b3213248ad813522ca0a24097904509e104d600880c3098e166488884c90996054c165813482a703b40a3915b2b4a06840978d5b240e13c20a3c22725e904be076915b2b4a06847ad812f1ab62684313862f07524b5c144413584d648842fc84f0825f112497a40c3800e01c4076915b2b4a06842748d6509d609cc0a9904501860d3c2ac8427092e479c097813503963be496c86111ab504d63178227051a3ef46ad412f8dae0f3c8a740c389d613a400886d721ee18dc11a4071a60e359464184ea8023001c00885710dae01c42dd85bd07a24752038c007079601c205cc62b051d01c600885710b86080c03880110ae218dc00083c51df2131c91e4071872e1b5c008857123aa21f2008c637034203b48ad86d700e20e5ca328573044221e443e915104fe2204008943703b604440fe80f30c56000419189a1260205f46ad40118c6e004450280710ae6564c16e8134802301c42b9822122b6001c076827f072e18dc8a8887d0342) (ReplayFast.packedGroup 6 0x222466b4179800218cc0d380b707420c9c1ca83bb0cde178c15d8ef705ce536431281950c6202b42fc92c5171e4a9407a859f1a861aa497f84631cfe0cbc0bc8b1b039e323c555850b1a32336c13d834a82f319c450388d7117210ec178806b059a07a40bc88890afa341205bc633234219bc36c83950e460e8419381e32c1632f40ec8625016e350a0f1d1a10cde078c10495350c4a081c0f58deb0d9e373c2fd42098736076a103c1e328ba099c13284cf0c4a07ae1d083890cde0c9c0f5855b03db53ec327909283d702dc06241e38c62078c8e3953483c70e5436c800117c649dc33791a11621076e318837683b30c9c7708ef6827f097c09f41c7876a1bec0798bb5074e48e203ac6330c62000403a41c3862e3aea0dfcbaf1d72397421e8b1a836f189452e8b85035e21ec3f688750f4e314c9548b2e836706bc43a885f2ac644ba0d7c3af0e061b8c8f48cf8835709ac032419f8526369c27c88ce800b00149704183800a37da0bcc005063905ce24f873301a502260448c8082a3240c069414faa6a0c9c508866d16e504fe331878c825b198caf3410f8406527a065c0cb0412081c63640cb93fa082c52240c9800e2caa063d4d9010902be9f78cfe8157001ca0b409d868e1c4c3ec88472b9d026668280990d32026e31b8d028133026404d809d0c4a32fc3708b1b288221cc3ef839b22862fb204ec0990c66026e67e83a702c5026604c8c910c660ebc00c87010cca18b413583730496019404d8c290342382c9e8409b984a360c0558b4e81330ebc48d8018812f09ec8bb825d0f71025604a82c10586389a04ace07057e3822045c5950b2e0caa043c5951319018e37d8c02807312448a9401380023a0a006c2b3033e4f2a002c00d075e0014009887500c500360098875000a4794006801310ea00e4497400d801a00140098875288223c44b74063a3d21c0c37189948027004c0068063000a0e44334895f0a16206c4b44079816e118a031c95b0026027404c882d27321e44006809712c63c2c02488de8027004c4b687c3012e026c723890e8073001436f8703000900a60ab86db2c85004e8d58004801b050c002c00d000a004c4bb8029122222bc2918637121900a60028013115e00140098001122a025404c8097040e05140d78793226644b41a3400592ee18c4002825f04b223fa002c977005218ac009826b0132025c04d80051e920e247954005802609ac04a800503d6026404e809b0f4a018c01c8fff207e02bc0b9944b2d1e40e4455808b1d8500e600980050f4a0254817803880c718dc4bb4039812e026c5e093e7018e22dc64a8145058d00a631889768027001446f802900c6004c04b8039132e0ebc49381b7118900e60f580630132025c01c8939126e15ec261942b041222ca01cc0630132027404b80391312130c41582071191018e4bb80630aba04b2031c9770dae1f048a08099013a01e43c9878f226644f40318029002600144738981029651cc1d7892680f301e400281eb0132025c46d8f0b126901e60028099012e01e40d98221040e22f203cc8e3114a141c4724063a73214fc261897e805300a400288eb03d6250c009899b0132027404b8995098620ac10388d88053021c4b480790052025406488350f2e0e4404c80971e16018a064c099013a15044af406392ee1b5c031857112b500a604a8013013a026c014885b1066032400080790ac650c44b640c9813202744cc8541131d00a64bb809d013600a44b84087812a07ac0098099013a025c043899b1286082c41584c31329021e04c809d001a4e843c7913d271a01e64b1801383d6026404b8079010e004c1c88211126a3c2c0a58f16802701e40098039a742082c3ca87eb077d004e009800b12d1004e04380790026032401c89a28193025c10640878026021c1c88039134608444c28501132900e61c889770f8200e2043c00b010e0ebc494408792ee1b5c3e080870ada4ed2043c3af12421404492407987220844002801311d6002c0ed88e88027003403c801312ee02549d0878f2186021a060c2b30cd20302043c6690dae0acc56b828512de1b9c04386d101834f2c2a494810cad021e9d480870ce2151cac28ba51239025600288de80f3004c3348977072225a401cc56b25a500a632481aa802700344b889770dae004c03c8968802700140f6870912ee0274009802911ca16044eb81aa80534f0c9d0401392ee197c318896c801b07ac499400592ee07ac11381e312c6001448e80130f8201ec4ad8099013a4e644179133121e2b9c47a4005800a0e240068005069203040658099013a00a47bc8f1320120d5c1ac92112322400c7e18fff172a3a8a014c0390dae0cd437b94c10052078c009824f000a19442688ba48073003400295ff066a1bdc0f180130dae0ebc1d68599032e025404c809d00723a540798f791e26403c085810d0f8a3a8c0c18ffa8073065c00f80df299a04fa014c575001a00141c49136801b004c1278005056e0cd437b86d7012a00345e78151029d0036009824f000a0adc00688692bfe1bdc1c986d70f8200a478981c325a500a60a08099013a06fcadd920d2322401c7518fff184e0a642e8827e801b004c1278005056e0cd437b81e30dae0254a608651174a309c5e784d0800b0cd40f180130726068c060800d012e026c1c683af075a))) (q (ReplayFast.packedGroup 6 0x3b5a0edc04b00221c5c3548dc7087210fc6e182151b81076602586d90db61034221843d1c89040636d815680ff040403f41a98352074e36b86db046612cc3f1413d802238dc6de813d1c6906b624e92e283531c642dd8176834f141419f40eb834e03ac6dc82971c0903ae14c80ea834f00446de8e09052a385a095c0110db21c6c38b823f0255025600880951baa374415e8dd28347046c50841859b82370c6dc884b1b7501360c28dc1009a36e2095cd9b04d5004616b812b0022012c36b86db1716146c5cc412b8db20aec135812a830b010401f8e0e82570044b4982bb02561a9c0d180110db21b5c34e86390d861b046d88db915fa061431182fd14ba48320c2c6d905761b6c008929f1b82061430c41a38022012c36c86db0346377c2208dd88347004436c86d70c721b6c0d18e15034e185c94f8e251c920a5430c41a78022012c36c86db1c39068e0088183888a012a095c6a7057604ac17d80110e321b5c36d8183287a170c90f418381fa00440258e0b0a362b2a095c0110db21b6c206812b00221b0c38b81a3030643e432c80110db21b5c36d81431151068e0088193886a012a0c1ce11058238b2095ce0f058238aa034cd3d1ac100460958011079a04646c48224802304ac0d3819303461b5c1bd969f00d2375c6db8de10db21b5c36d80111446060c4e640698dae0dec218806900231c6438d87170302061c6fa92130021069e36b86db0351064e38c871b0dae1b6c931937108a211648fc919103be4d7c6f88193034e06a61ea8ba8834f1b5c1bd8e2f2c3a49ea0c9c6d90325067e8c88b1683270b5c00b418384ba28f20bbc6db0dae08ca095c6db0dae08cc38c86a70b8503f636c86d704d603f2093cafd1bc503fe3318ac08097214c315804b192d01ce2bf81768097214c3188c951636012c0d4807311c21ec2025cc9d10a618c40258193024e51743b69596809703fc0258c4281ff323c42981270dae03fc5d68a050a0e27c464640ff991e28142868c9280972c6c1dd85fd025603fc1a4827b20fa012a095c391024d03fe5f388530c6209dc37381270d32064c095961f2b32324c64880ff00b2439c18795071f9504ae0958a9c82ef13041e0412b90a618c464a819325a609dc1dd812b01fe016402e8177191a15c450282291556166462481e482ef214c3188c9500e615a43f38a0512320c3c873412b80e615b4646856911260cd4060412790a618c40d48c9500e62c6c47787b0800b097437381a704f60cc40028da725d2067c30386670cf219dc0bb812b0305001619886e70b8e50b46058893112a226c13082570faa21b43f0884f0fda180ca3981271f820efc1f1817709f6079c00241a98352157442986d715ae2e020d4cb1b10a618c464a90f510921f7412d83470f921fb42ae819310ba4b4c1c981a9152201bc8568890835315740c9885310ba06b46214193993a06a462188530cca32640c986731941064e0c98b8116360c5c5ec86b118a906a6003885283271c7c429871d2d0d059605980b5066a37cc9e5911d032e0cb2031c165010e018c1d080750352064c6708c4b1572351410586e1275d064e03a83a100c606a4380808702ca0ebc1b981d315162b740c98a7083a7145c0a58c2b1f1a363a0d4c087075e04120b2c0630c5a06a434c41118676462a043c015075e078c341873504064cbc1d8839302ca15bc0cd88a301e6021c83d894702220772043c56f010e202a0b2c3af03c6074c1d880630342078c03a80150d061cd43888f7125fa05920e9c049123506a628d852082cb1c0c0b2887480c7018c00a83af296615cc00581e30d06199439a90750b260e244be821f222a0e4c40541659db6059442f870d19bd059668d87a7171502660828a7c80c701940e983af001600540f194b3265e1a0c39a859303de059406e897c802b018c00a819500161bec39281db0a36141404c870d0ac206a40ec95bf171907662828bb1183234b49fc41a983520762031c1950002018a0ecc1eb03d20654360836b0de61bec0f1800b0df234640ed81d91b522fac00a95e90fa655cc08141eb8de61bec0f186f91a32076c0ec8195001636a45f58afd118207a637986fb03c6005460f85071445078e1d0801883b700040ca4015832a00040ca800b0de61bec37c80151a322fac6088d49034e2d0200ac6fb074200640ca86c1002a04142b9881f03b656fc5c241db832a1bec1d08019020a15cc360881f1db6002c36e872508620264381870d10ea47b43ea95d70d71005637d83a10032065400586c11a363034699870d16a64fe41298edb002a207c03241a98d9206a20ecc5c70b9a36920d4c72f2751018e03186f31a29018e03181a90de62cd20d4c6f30df234640d381a9097e33a20d4c6f319ed069e467870f04a9018e3798062832b1bcc1194179858a08f205bd1ab0002343431891ab0c66326c31891ab153102b61cd8179016e0e84056866f0db20e54391819517c606a42f981a70baa1894318800128ba0e142bb8b870dfd073e1bb8886835306545f181a7015a000405b83950cde1b646f585fb0d9e1c8c96e84ed0aed069e05685f91cd637aa0cac63106ee06543378327074205e431281ed0d3602b4319953507123dd48498c5f093a06a44fc966529b237aa0cac67102f21894a2586310c660e842f18b1b039e076c001827b1a32) (q (ReplayFast.packedGroup 6 0x4f446bc85af1aad03ee0088d030136030c00c866500d24f440d040c39a06030c31d81428187004407d80c31a061c9403480fd1a6e53bc32e8a7f036503f6008806901f6030c68181af10ea1c2433293d1058a443c8ef885e81f703ec0a18d0281f700446b6806881d70e4c8a740c38022340c0d7809b00d20dac0618c7302f631b2061c0751a02030c03483990cda340c36f82b32021026e681813300990256008876d2c01020e3e987d521861f9c9db886680ff0ff4025406994320254034804b013603ac03f806504a604a40418acf172e06ba03fc0eb012a01fc04d40eb9552026c08281af10ea1f540a2815b068d026e034809b009501a603485271a0502ee0088ad680ff000428f8d3280d301a42888ac280d3025403f80bb0ae201a446184cb01d6486478f40eb80fe01a421880bb012a15c40e58d931fc203ac064928281d707d478d40698a2202ec04a84310ae2072c0a28b4300fa18ac67984ef00d202a402e86311aae09744ae84351d8101a60a283f912ba01a2065c011046902ee28e8cde812b2aa450c807f0196025405d8631028a03ac6bc8b4d04ba1f5c1a340eb81d603d6291804a81d718dc04a40c58c6e012a04ac095017701fc627409599f6340c04a807f0072341404181af10e6430c05d872b158502ee0d7887b0fda453204ac63321fd01fe1cd807e810704143728c2480ff01fc0038d0280ff01941298b5317f101a63188d56809b01d467e4041941a2ab201dc3ad038900e61d780650032018c135891f0d0619a40058d0705aa0b444699074802300e4008811708b2024401c40118076004438b86a8807700e436c871b0e2e00ec029826b270609046b5403b809a0504020803b0dae1b6c519823300721b5c8c8943706f5013601c87190e361b6c111871700221c6c02682eb00821b6436b8126808300ec01c80410226004436c871b0dae1c5c0b58a5d06f5010602080390e321c6c36d92c901760192020c0410af21b6c031867100721c641cf84590b86343a020c0410db600e438c871b033d01368c88038808300e4026845902020134020807f00d21b6c26d8e0119c101a636d80630db21b5c6fe80692d12343a03fc6db1c02338403f81a71bd101fe22b8038809b010436d8d4c80831c642de403b82ee1a6c71f80390e32170c88f85bb0226127c63e8e29008238ec21c803b0096000c316811e808300e410a84511c7200fe21f804a807700e408980111c6238fc08485a508f610e425488170fa24aec7f38e0a807306a40e9803b0966292c25b84910072004438c86d90d861b0438d86d70db61c5c362820301a639643e7897d0b3607e403185592b9200d41b98d9b01f900ee01c81a900221c6438b86c50d5200ec2ac8733040648ea01dc6d70db600ec01f800b046500fe00887170d52074c01c862d03da03ea01dc0a50352004438b86a9007649b44a0403b8352004438b8122807306a401c854f092e07f40e980110e2e06f409884b320f6473a01cc04d03a600ec22d81d3007206a424884b7177100ee36c86db24de025407583f900720a7c0e9862d0352004436d871708a61aa4338849f00760314031926a8077004438b81d308a61aa43388041012a03ac0268431035215e401d8e331c423844178803f2a3a0aec03f403b8022074c229907b0c7606a40fe80390e2e1aa463e804122c603d404a80eb03a610c40d4810700760f84041403b807600fc6e840838902020c3a687ef24da14c42324107812a03ac0e98431002238d47118e131bba0bc401f82c32a3903d600881d308a641ec0d481fd00721c5c3548c7d0e32016c13185c31cc1010601c81a903fa028402681d308621b0c38b8dc31b8a12041f080410c76194c14180f5096e42dc6e34041812a0a7c0e9862d0352004436c86db0e2e01041fc84530d5219c424f926b00c6031493780ea818b1b6436b8b5d17922d62020c1d30dae013404a862d086206a436d8dc1008203ac0c28dcb093e49ac0318b34808301346e180111b7a1b6438d921104d636c43b982bb26d601743ae8db30fea521a01cc1a903a61b0c31687170cb203140d481fd0142074c02680950c5a10c400886d70db61c5c3548453096e00e40838063076a0ea46d58dbf06e6010407e8e3100060aec74c410783a6004438b86a909664d9c0d440958db6074c08384b3096e06a424880110e361b5c38b812b027a018c677828d2176008411f82e3254202545cc413d820e074c25981a90922034a095c1d3020e12cc25b81a900221c6c38b862d289604ac1718a4b0406071c9b3410783a606a42bc80110e361c5c354862d24ea19c42df944b05c601fc1ab8e0a80ff1b6436b86db15fa018c03f404d83a6113402687190b86004438b86a902e606a2026c04d2cfa5a7a026c1d3089a013203fc39f020d01360e98011089218b438b86a903b21b6436b86db035a37b4b0b827701d634ac008916303a610c402680eb01061d5c40c87190b4a478410281db00fe4954724407f83a610c4008916301d6020c3ab88190db21b5c09e960f1c4a38546fd82f11d3207440c0807f057659d457e41db9bf206044e641d98352004438b820103b21aa48d381ac83b311340e9c1d303b2076a0e9c04b03b6074c00887170d52085472941db83b6012c0d486d90d821b5c36d87172d3a370421a8dc30d364c0491788b10286) (ReplayFast.packedGroup 6 0xbc0a18393001a0e94031400da3560064006864680330034017839302860acc00c8321064e397c368869d2751006615986691d6a02040248134801b00bc1c9814303c6050c33281af10ea20b401783931eee050c1cd88f7003200e4006870101120194a2582b7012a15bc0cd8f7b008215e4192801b0e8e4d449794095801a050c01788f7035e21d441680890736278c020c1af10f61fb40068901008101960d7887b0fda21d4416800d02860e6c19a88f7005e0e4c01c838d0316065c0cd800f00ca19c432a8657173a1b3c22e840927322e8c9548c4a81130e4c7bb833500920acc0b293cb001e0eb4873818b032e2554342911d1226195c367840908ba215c9cc853d1a9615fc6704065835e21ec3f6800d1112010604b8c80805f01d402083af028600bc032945d01290196006808900ca3a7a044c041035e21ec0068143005e19a41598335072201945718c8106ca341c6ca4065828601040178391066a0acc0d7887b0fda21cc861800d003231ec3348889120219c48758d9b061e0ef46338089018204f2020c00d0dca00bc60c8099181a0e442858d07185500be03a81aa803300bc312800d0c5a0062017c335005e18940a18665008209ac084806480831bf42eb80af1d26152c7e8845d097a06bc43a882d001a041470f800f10ae0102082c62d036d00be08281430cd2175c37e80af026617bc0aa81631d2604f4032819f005e45a2099c66902663cb20aac2d107320192099c16302f60b440324105828618940d785d70dfa02bc25e810500c60b140998e930aa24f2a099c875105a003400789e3116a14e2082c5d70dfa02bc25e81af10ea20b40068e1f001e215c7498bab08ba01064f1853880770ddc35a4039a33600e40068b2e80730004596400d8076010400680390722341c0998c59189a16bc628403980760e8401c400d80760eec00680398082178c4828038801b003401d80410cda0e4440d86ae801b050c01d804102fe2404444867121d63e84006800f1f6a51c2006c3351e7a05543f8800c8077010401d8f8103420044082403b808219b40bc8109036605e40d788751086056412995550076339a0d9c17902b201040b181b28077010433685e307220cd401d41b3835e21d442182532aaa0a04020866d0faa178c2b4834115620cbc1c8803ba79605ec01d417982b2094c0d7887502f24bbc26d902a82f304cc0d78875108605641299555008219b46258ce1035e21d43ea887b00c633ac6738341065e0acc1b28fb5154a01240074159808201940b181790082019498b85e3001e06cc32f804100ca06bc03185e301d605a40ac8d1e82f30104032839902f107ae2a9800e82fb3f34007404180820684adf81eb03da1c4c0be41ed858a157c2b3800f14ea05561d7815483d70104adf8b9103d6178c2928ed283d701040d095bf2ac60ebc4f485251795010602083930ae604f40a1404183d6010426385e300ca2b7c35688c28083003c38695bf020a06bc43a87d50bc6019446a825310be0d1c7698145008107ae08281af10ea1e9c4ee41b380c6003c0d98d1b0ac25a0459341e983ea255c53141d785ce0e240eb41e78ae6045a0f2c4c316f61c9c449818b105a17b47ba41e38ae604f20efc33500924f2c0b2800f0316439c8af87e70fca20b4861959d0969076e33685b501860b7c5f141798cda05e20ecc6650211074e2638e1f184635948e685d883a3139420941c78be202ba0e2c9511cf9070e504845b009506f638e917c835b03ecaae414d829a170a0d4c25f03e100460088bac81f3004407c41a780223a120cfc01129810616008833883030044309417b80223a720bcc0112a0505de0088ac882e7004476a416b80222512013c011004d0096008802482c700441b5415b8022311a09ec011229d04c600881fe825700446ae412980220d7a093c0112c81048e008835c823f0044930411780225802084c01127a1041e00893b48203004420b40ff80224d8207ec01123a903ee008925e818b004487d40c380224362057c0110da9021e008872280d3406c7f8853520310066034808700322ff46c386e4812f2f449548b5a810f3cc4025406982c62592007c0870c6202bc0078c6f001e02bc589800f015e27f4061804b00fa01a45ef8087012e18ac63840af800e021a034c08722b601a204dc42b008644aa034c00f0186012c4fe851118c5013615986691cbe240c1869074801f013450c80690b4a003c04d870901fe198c07e85a50e120b14aa38b3a80d3013407d80870c56286404d800f04be01a42b98087015e0404083851d0189041e69a90f51675040600880691082212486187dd068e052469a83931a12453c69b40af810e01a42b9800f04be178c15d862b0c6e09ac0258e43015e21243ee8347028204ec7fe86a7038608c2057c0870c56097c33180ae8107020caea40fb801e286404d87090cc6097c07d8ce101fb036403440fb89a605240bc40eb82ca0a1a007c0eb01f628640808d55001e03f40344101810e040431b8c6a820301a407d80fd810e15d49f040eb81d603ee043863713bd03ae043823700d1030e31b80868137021c0648d04810f030c68280750136021c1d78c24810f01a40618d051a062bfc043409b802201a40618d051a06021c2ba809b069203ac00c40c38022026c07d80691a06030c00c910f0cca)))) (q (q (ReplayFast.packedGroup 6 0x4b144f840338026002448f803b120600f41c8866d03120a1c72f86d1070e4bec7e680750dd50016009803b0cda001479e8335028604d404b81550b022bec0ef8104800b00f4796870f040e00ec1b989a1000601ac03a800d0286025c032800502f1002601e8013072200ec33680490d7e002479685e5040e003448f804d0e1e050c099809702fe0194019800501d605e2026c04900121794006801300760134384820b01310136009803b007a01241c8866d05c60c3c16280ac8013013401c870b00ea010401d83910cda00f402482e305d2029c1908329061e1afc009800900e6397c0a886d3070e06742ad40739be6022410780d08013013401c8075001a1724385804100760e44336803d00920b8c17480a706420c3c00980091cbe0224009804d072200f403a804100721c2c00685c900120e3402482a1017500260fc82c5065e0cd40588095001222b2026c3910cda00f402482e306520ba435f8013010200ec05d83b3075e065458f837312aa1cd44519545093615dc06682a1016a07540ba911301264dc457c4049807a004c040803b00920ecc1d78195123e00e403a80410e16030c1c8803b0cda03347b28175034e09bc1b9805d00a6024a024c03d0026028c03a803b04a6026479682070722003431485c7028604d404b817f0dce00cc024800f00e615fc19781df009900ce0a18033103a041204cc7090d6e07c404c90b5009203da051c03b002601d40d08041018600f41c8866d1eca02cc1c380a2816700ec009807503420104061803d0102444c05980b51fe5033619e834c81870b1403140b380ea0cec13740b1801e07bc0d580090781028e00780750082068400982c5007a0e441c6818b03de06ac29d4089858a0cd41c68715219e062c3cb8089036606d201ec081007a0b3c1c480a3056601d41c881dd007600e42ae8041061e1c2c056d0cf0285028e1598075008200e438580130076021201ec2b300721c2c009803b00ea010401e80858332018a01ec0a3001e00f41c48391010215bc04281dc81470acc03a80130a62067c006820d007102161598075070a0abc1c483050146004c1c8803b0e8203542b78c21016602d406c8f3501da056c206820316d2125c24d83f680c700cc94a8142807b01d41578391010219b401e806305a609bc02e81d680c700f415982af0712004c1c8866d05d602cc03180d9058a19b41c882eb016a01d400680ad0071018e1d980c2807b18b4a2582b300ea003418280a3053e004c1c8803b0cda066401e80bb0766380c35480b1163e094c0428062807b00e432f870b0f6200f2031c039001a197c38583af06e6040c0018a37037251b40314013872219b4000810902f600340ff800f019a0acc00940cd819a0404336839101760004171810b21123112085c39103910406066866d072205ec000800d1a0e042407783b31d4a0a7c1598101096607f401c81ff16fd040601c800d0d5219c48498bc90c5a07f2066c66d072205ec0848001019a03bc0fd81011eea003c0ff801300190406336839102f6042400091cf08da09dc23a40cd819a19b41c881091d2e19b41c8817b001e04240ff8001001a00ec06080138e1a004a066c00107220ecc066862912a90336a598d07002902060fa8081064200ec08040138026097403240c18cda0e440bd810900023f4c84484748027004c3c640ad818215e476581ee8103042c05681f5007619b41c8947b010232e41158d29021902c601c866d016102061c8866d022e0c140c48975010201d40664117872251ec08580ad03ea00ec336822d299a043608681e905ce439c129829f007202c603a86a901620032060c66d0c5a081c78295b10181042e05681f50076046c11640cd83764d3a061c39928f619b41d88905032a2ed2056c66d072202ec0618166807702b4066803b081a07f408581e70cda0e540258327022e1aa408f8ef705ce18e47f790890c1e26cc0db836e823f0c9c33686a90ce20334056800d053e2f243408038822f042ca2e84b1097204e419383950cda042c0f384b91f8a12c41bb8a112a69042e01d80cd243d00ee1cd80cd064e02b4336803b0d5218e43078117072a031c0258377083500ee193810b023600ea085c327039e045a066c0cd00720e5409e945d015a1db2042c10b0109033606681db17c612dc2578395064e19b4a9a814f0346047c17341db819a2f8c25784b706ee517409c40cd864e03348e386b4819b07d41e5866d064e18ec3168671015a00341ca945d04222c7c04381db0f8e047cb058deb053e0332108c3a118bd0836ad8806484170974060400d801a3452009c00d0025024e0068092841300345114009801a002201ec00d007906e600681b8806700340194103801a040a07bc00d01ed081e0068d188403003457e41ff801a37920fec00d115107e60068bea83e300346c641ef801a0b320f6c00d2025078e0068ff6836f003451941b3801a29da0d7c00d122d06ae0068882834300346d7419f801a2f4a0ccc00d2ad5065e006897882ff00346744179801a300a0acc00d173105560068cf68287003462b4135801a3432099c00d12e504160068ab2818300345af4099801a322a04bc00d1a4102560068c408113003454d4065801a2cd2031c00d163101060068e828073003468e402f8332003a00dc4c7001d006619a80ae801b) (q (ReplayFast.packedGroup 6 0x1c7401485750ae218ac0d281c3001a004c6ff86a7139a011474d8038803f000401484e309921b3c00385750ae208a4032871d04a64b2400f80590066070c0068013016a1a6c7c4800b0c56194c02b805b9e66064c75c4057937e27044e39023138500ce00084e3006318ac09d401f8e4215d401486cb28ae00c4491401589c24b5c00f826f000200cc38386f70dea588c76c84e1003e4b5c01b83e50aea0054003857104521c8438e8333017242ec028c2390d4e04ba019c00125ae1c14026862b006500e6000800704520aaa014c4e909da537400f802900ea0fc4390871d0d4e04da014c00109da5374014863700021c1c37a949d007100a6000802909da1c1403a81268053000401184e90e421c7427694dd003e00a436486f519da00e487080c68073070c139842a8053008c276949d038600a40c08184805313b400f94dd0da200a2011c6370001007e000863700023594011801f09da014401c862b0855007e6b2805b00c206f435380010c56007a024c04900d1007e0308d6500aa007c01085710aea102c02b803280bb42c40568f0280670004003870706e20cd42ba916b0065015e00080070dea1bdc382917301a100e602f805d00ae070c35381bc802b0004208962324161bdc01c83550e0d004e27092770385003600086cb1f42001c11480ab0e0e02ec27183591b25000605b8000800b02840454001802a00140ac800d000202c400940c580360332018c0310036031206ac0ad2065034e758804b1d5d03469058229025d02ceaae84e8806300c419d91250482294cb1b40a581ea1af2042c1831dd501ae72e818315b500f64c18ed30f1900e607d8b76802b0214006803900d600f400a870d027d00f60028039007901ae03582c481170294044406b800a093c05981f300d502060a481a88073004c0ec803880f303442de40398ae600141c9803900e6022c03c86d3001e0224a1f80232b264aba03cc0730ae60e4c9e0838d152e0c1401092af048a077410c894f14d201e42dd4039810a0034384866304be05542c2803902fe158401dc23d09b6440201cc08504be00e4104809901020fe401d4081a6e6210486195670101034644080928117006c0be808902ba01e46bd4085800a0562040c62d040d01ae1c9807300362a4c2ba839300e601ac0888d25255d00f6332824e802b01cc00a402f92d64c6200ac00b00ce005405280d701c2038c0729319011605cc5b440158212019c0058005049e00bc00a80850116022424f8d4e805f0e4caff838d0da24f4a00ac067000a093c0358393022200542528a49006e0e340178e6120610056002824f01020344033806b0726044406a81190236005401b80d3005d00561628005049e0e4c8c18747094208ec00681e3002a081c2e3837b040200f200ac62d06f6080400a40d583ea03ca040c217043901ae0358081011103461c990b90aea01cc00d808902222a4c0408aa2811701cc033808a819f3a340568fe8819b01940f540c38036019427540b5891a413a059c55f026902c6384813e809710e402540ad887a012a053c443009501f603e804a8147147402540998a22012a04bc41d00950256284804a812714c42d1400f8aaa003a045c557001d02262ac800e810b11a4007408188d6003a03cc58b001d01ce0cd800e80d7133400740678ade003a032c56d001d018e2b5800e809b17e46a94049840a03a2020c09f02c9006600c89a08077002c4fa4019861203e2009c00b012d00062ae81ed000207fca3184c700261bf419a80190bae074a009c10502f20cc40aa820928ea1f4c3ef9144800306640008207001a171c01d871302b2041412f85e910921f7400992aa8077157405d400b819200140058207075e01d400685c7007500f670695ac8077056409681788067138407d85e11ca9002e1d08625001618ac002400b8012002c0f9932f0c5606bc00695af0071002e316922d0c5609ac00582010d12078ca4f8009006600ec354871d0e3e38348a88084807737fc92d40338c560804135800b293e1a2400a806700961be40328a370c16185c094843707d207440988092802b012c315818d00ca185c51b400b8c5a043ca4f800b0c4a0054045859512aa18ac01983af11e100ce0f1800900721c2c0b58084802b1a8ca4f86250096002431580152cb6010409a8515001e1c34004817f01b20e840424015801618943158009033e003c386830f021e255419581e30159002e31581968013002c00780c902aa130c01981590002003400480390b921c34431801480670324000800d001200e42e4800b001e1c340b1810502aa3e840bf80cf002b0ebc0bc4013828a0822004c0090016246a004c6830cca002c00780c900020034004881b02aa0ebc0ac84c302f2097c00994b306fa41d2009c00b001e1c3406486f91196081a004c0151fa2002c06481f9001e1c34000800d03c605541d7815902f2097c1d886f106621c448c28206800b00ec0098009000a00e43858075001a197c05d89050aba018a002c013007a247c0028f2d040e0e4433680331e7a0eb419a838d00f2062c00685c70092439c143832912aa094c141865708ba11a4007819f03de14f4891882e809300241c8866d2cae004c004891f007a00cc79e816513e20cd403c839107560eb401d94e28067004c004891f00762e7c0a8803301b2) (ReplayFast.packedGroup 6 0x18c5d3405b8152016c52c405980b22882031c07f029209f202cc07d00ea0e440d2806302c60162031c5fd02ae2af40e28d9301fe03a4214405b849a279202cc0591b22572c6a34059858a1c243d88c1302d101561a4802080070d5c001405386a6000a027c359000501361a88002809702e4010403d80ea00f2021c5f5010d00fe0558055135900f600180bd09ca55741f580af066a00f201bc0d301a900860268002803f008c051401980ce0392007c07f0101000e0118085006e01247c3806d001e16cc72195a5019e006427b8002803300dc00785b70b66390c03695a50042007c35380491f0e422c775829900ea086a007c01f006e1a9c0248f8700da003c001809700ea476c25884b904d6039c117840d25ae16f407b828d1ab62cc2001c0030116007c01b86a7014a1b2c0248f8700da01d48ed84b1097209ac073822f00322c0c5798083168d003e00f80370d4e029436580491f0e003c03a91db04d600640309048801f00dc0248f8721420294365806d000613d403185851fd216e49fa800e806f012403a805b0046010c04280a50d96007c01b803f00a601b400180c9019a013c30c840d01da012c216909880a7008c042805b0046007c0218037007e01b40018075023a03340c88059052500de29b945f22e2479c029808f006d00fe025803f209245cc82340598af21614034404f801a26b427584e90b8615e40a083f9040a49f45758b0903522c1a00fc0230092013c8ed805b00b20454b4a804b007e007a02cc07500de0164042406f8a6e014c047826e80b353640de8e42809f0124021805b1f0e039c03a86a70cda1a6c0429115096208bc05d402182be2732001c02300060084353805a80430124001803f0096010c08a9695003f023463c90988007000c05b80a4800701d401180c90006024459b8da3014a021436680b9187a53ac6d6801f062e03bc5ea401f8046029436480c90006368c59b80b9187a53ac6d68f0d003e0b243ec87b504ba016414e400381922cdc001804f01e2037403a8023003e029405c828d25ae008404680e6809f013c147806d81720292027c0c9166e000e001827b009e01dc0648b3700ea008c8ed80a5010a02e461c809500de2dc433686a9017e0b7a027c04f00461a6c021805a809f032459b8a37009e01d4011826c809f000c036804f0c0253e2042c08523b6016c059804b007e029405c80c9213203b400f40b39eb602160648049014a010c05c805b1bfe49dc0594019803228da031c5790b0a018c2de404381f2012c021808481f300fc0c18ee881ef00343d540e781ce3bac053909881cf064c0568ee8811f0084047803480a300340e5403581f2037c01a80490852039c010807501ee0364208805081f3037c01a8049085201d407380f70f99004e03a826b0016005400b801281ef12e40a681c281a7060c06940e7806a037c885807501cd017602e818300963bfa073c11b02264b5c0e140398072039a07ac0ad20ad039e8dc80ad01cd035606a8eb08183012402b4007800e0302079c007263d0006118800081df001c0c740ed800e240a075c00713fd03a60038fe081cb4f8400040e3800e3c6a068c007139503360038aec8193439400040c7800e48e205fc007256102f6382800081731bdc00040b78dea000205ac007189502ce00383b88163001c11240ab800e08a2054c0071401029638380008137001c5be4095800e2f92048c0071909022e0038c4c80d7003400d80b3018501a603185ba80b7000431b805a80c32d1c12f8af280b7018402d909e80c301240308c371ddd018602480a722e6426a02dc0ad03263bbc940909a80b302b48454057801a026a02ac0071fc207dc0494051801a02a2026c00706e101165938001009a33843188ce3000e000431b804500aa01f46258cdd00de014202ac0010c6203245168a3501620732028c00101320732026ccdd00460252022cc770002337431b8098807b02ac0004039809646e2003c007000100ce03f824680632e940004015802a319452a40158b0a005200fc0010c5610b200ac57f147100360008637000218c40064013a0b202b40258ec723b64172006c001002a004c38386cb09da1bdc0b886f5001a001c2ba857104521c74a4e913f1742057c0e189cd0d4e09ac01c40138002005400680070aea15c4114806516ee00c427680131602488c885814701be03bc0b080bd1f1201146c9801e806300042ba801516ee0034003857104521ddc27190450c5610ac018949d038649dc35391bf006600a60528cb68027000400a84ed0aea2ddc00680070ae208a4032800b2086004c8ed8fef0122036c06f8f89209e007c02d8099154d007e000826b000e08a400b8f3b003d004e000826b09da15d4003857104520194386855d0386004c8178f89008a364c00b8f3b007a26fa00ac00109c2005438280290da22e9405540498c560002014c4e100520604021403380722732014c00109ce138400a870501f62a2402a800d0aea013496b857100ca18ac01891d70002588c00382291b26005c01440318ae21c74091812b24e647c2014c001000e08a46c989cd0016410c05f80390d4e464c91c9637084201ac00fc0491379005600092d72c46003400385750ae208a438e87070dea1bdc021920b04e244fc9408050801b0054000802909c6007c01880010e42))) (q (ReplayFast.packedGroup 5 0x14593400b800a00040058cea801b00041628046800b003c0058149144a003c0a4800d0bc6005400283931da6573c420884521861d14684855d027a2882002c015000e004c0078149001a097400281090cba06c2002c001058a0cd400395af1436288400293ca802b003c0a581491369004e007814b00aa2a140058055180a00040038709001e003412e805500260b145fd80472b5e42bc600801903ca2fda009c1090cba136401d400f801a003c0118032801f097404e400d803e2732004c00704f6561439488950d761eba002c18b00e633142bf883311321cb2001c0450003008c00580c10002000c08d800f018600fc10f80d88007030400080db001600340018009237e398400284e901b2004a002c021018200040018051006a007419a804b09ca017c07d8aa10035000e02880c10002037c06d800b001a012c06184eb00f2024c36780251b260054015400180a2001403d80010006005c35081c2802f008419a804b0bea06b2001c39300f6008419a800d009613c40f080fb0bea3292000c00500f60e4c0108051001a000c092802701fa00e4000400581e60084027802d02820084028802f000a005c0e1803707f2139403a80d101d600c42e2827c802f00bc002802d00164d9c00d80138996488400b8051001a01d405d80290025006e025800d019613a2002c02100160034071807900e2006c0028088805f0eb4010402d80420eb400684eb0996030c005805102de02c46c98079002a410c015c05d0d42041c009401d80420cd4005805100960284016801d0056027c06b80e11e7a00bc134817702de054c05880031b2606fc45340098012003406d80df1f0a024c00d803d02b90016032801b1aca13a400280b907ce0cdc0e3806a802f019400d8d6509d2030c0be80c5190607041f3804300d5003e0248057293a00f40e14007804217f4338800f000e008c03a8665009a09ac02d8061139a005c02980591d8209d404b819305361ecc1218a3a80a709ac02580a7030602b482880f50d4e46e4029944b01f6195c090806b0819018633885fd001e001c011805b00ea09ac04c806100c6061c05380ad1f32414401e912680c7001c007802300ea026403086710bfa016c1358665009a000c02c40618322018202dc3350cca012c12480ff0d52031c214404d8046476cb4986a8800f003c011872507560eb405d8007001a1f32007c6730ce2000c026804f1666003c00680bb0ce219cc001804d009e2ccc0078023001a072c2fe805700ea09ac02d807d00b22abc12c8bcc80b33adc3008ec0801f008c03a804b00b2016c03380630136003c05a40678146351a031c5c7049a) (q (ReplayFast.packedGroup 2 0x3392001c075000a000c50e4005803e000c000807519c5000e00085e3000a002c007825d000e3b6cae7800d1082430c00181091a1219946734007800200140228001000a02d40058007001e0024008865f17ea339c02090e7061e05b2008c001000a002c007825d2b9e0034420801121863424673400f8002) (ReplayFast.packedGroup 0 0x46012400180010006028c50f40018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39353 : (runProg 6 (evenMask 217) (s39353,get4 s39353 0) p39353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h44 h64 h76 h84 h90 h93 h95 h102 h107 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R Z7322 u28 28),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),(R Z4834 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1735 u38 38),(R (R Z5460 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2632,Z6330,Z2632,Z2632⟩⟩,⟨⟨Z163,Z3873,(R Z7646 u28 28),Z163⟩,⟨Z940,Z4935,Z940,Z940⟩,⟨(R u7 Z1990 7),Z5642,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2852 120),Z6745,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4170 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2243 44),(R (R Z5728 u38 38) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3071,Z6868,Z3071,Z3071⟩⟩,⟨⟨(R u44 Z555 44),Z4559,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u93 Z1479 93),(R (R Z5247 u38 38) u102 102),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2407,Z5822,Z2407,Z2407⟩,⟨Z3428,Z7069,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3715,Z7416,(R u65 Z22 65)⟩,⟨Z800,(R (R (R Z4855 u38 38) u76 76) u102 102),Z800,Z800⟩,⟨Z1788,(R Z5480 u107 107),Z1788,Z1788⟩,⟨Z2659,Z6422,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3931 u38 38) u102 102),(R Z7751 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,Z4994,Z1030,Z1030⟩,⟨Z2030,Z5664,Z2030,Z2030⟩,⟨(R u120 (R u116 Z2916 116) 120),Z6772,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z387,Z4331,Z387,Z387⟩,⟨(R u120 Z1212 120),(R Z5131 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u44 Z2259 44),(R (R Z5752 u38 38) u102 102),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 Z3209 126),Z6900,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z647,Z4666,Z647,Z647⟩,⟨(R u95 (R u93 Z1583 93) 95),Z5270,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R Z2452 u107 107),Z5855,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3475,Z7096,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3775,(R Z7512 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R (R Z4874 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z5508,Z1831,Z1831⟩,⟨Z2740,(R Z6558 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4014 u76 76) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,Z5020,Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z5683,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2949 121),Z6799,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,Z4466,Z440,Z440⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5155 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2321,Z5772,Z2321,Z2321⟩,⟨Z3323,(R Z6936 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z684,(R Z4746 u76 76),Z684,Z684⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5291,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5998,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3527,Z7181,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R Z7578 u28 28),(R u65 Z71 65)⟩,⟨(R u26 Z884 26),(R Z4899 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1894 u38 38),Z5615,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u62 Z2781 62),Z6718,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4082,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1123,Z5045,Z1123,Z1123⟩,⟨Z2167,(R (R Z5710 u38 38) u102 102),Z2167,Z2167⟩,⟨(R u57 Z3020 57),Z6832,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z503,(R (R (R Z4520 u38 38) u102 102) u107 107),Z503,Z503⟩,⟨(R u95 Z1379 95),Z5209,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u62 Z2354 62),(R Z5798 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,Z7038,Z3378,Z3378⟩⟩,⟨⟨Z704,(R Z4778 u76 76),Z704,Z704⟩,⟨(R u1 Z1672 1),Z5436,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2556,Z6110,Z2556,Z2556⟩,⟨Z3575,Z7227,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R Z7356 u28 28),(R u1 Z7 1)⟩,⟨Z771,(R (R Z4840 u76 76) u107 107),Z771,Z771⟩,⟨Z1753,Z5465,Z1753,Z1753⟩,⟨(R u116 Z2642 116),Z6358,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3877,Z7668,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z964 u84 84),Z4959,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z5649,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2856 120),Z6751,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4184 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5097 u84 84),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u44 Z2247 44),(R (R Z5733 u38 38) u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6885,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4595 u107 107),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u95 (R u93 Z1487 93) 95),Z5253,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨Z2427,Z5833,Z2427,Z2427⟩,⟨Z3445,Z7077,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,Z7437,(R u65 Z27 65)⟩,⟨(R Z807 u76 76),(R Z4860 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1814,Z5487,Z1814,Z1814⟩,⟨(R u116 Z2695 116),(R Z6454 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z268,(R (R Z3978 u76 76) u84 84),Z7800,Z268⟩,⟨(R Z1049 u29 29),(R (R Z5004 u38 38) u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2055 u56 56),Z5668,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6782,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4343,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u44 Z2264 44),(R Z5756 u107 107),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6906,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z657,Z4714,Z657,Z657⟩,⟨(R u95 Z1588 95),Z5275,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u44 Z2459 44),Z5862,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3501,Z7102,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3783,(R Z7524 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z4881 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1847 116),Z5591,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2745,Z6610,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z308 7),(R Z4023 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1102 u30 30),(R Z5025 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),Z5688,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z6805,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u26 Z456 26),Z4474,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1341,(R (R Z5160 u84 84) u107 107),Z1341,Z1341⟩,⟨Z2330,Z5777,Z2330,Z2330⟩,⟨Z3333,Z6947,Z3333,Z3333⟩⟩,⟨⟨Z689,(R (R Z4751 u76 76) u84 84),Z689,Z689⟩,⟨(R u95 Z1637 95),Z5296,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u57 Z2512 57),Z6018,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3534,Z7191,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R Z7590 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4908 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1911,(R Z5621 u107 107),Z1911,Z1911⟩,⟨(R u126 Z2807 126),Z6724,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4095,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1127,Z5056,Z1127,Z1127⟩,⟨(R Z2183 u108 108),(R (R Z5715 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u57 Z3030 57),(R Z6840 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z518,(R (R Z4527 u38 38) u102 102),Z518,Z518⟩,⟨(R u95 Z1386 95),Z5215,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u62 Z2367 62),(R Z5803 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3385,(R Z7043 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),(R Z4783 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5444,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6138,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3616,(R Z7250 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,Z7398,(R u1 Z14 1)⟩,⟨Z780,(R Z4847 u76 76),Z780,Z780⟩,⟨(R Z1761 u102 102),Z5471,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2646 116),Z6374,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3881,Z7705,(R (R Z192 u76 76) u84 84)⟩,⟨Z969,Z4979,Z969,Z969⟩,⟨(R u71 Z2012 71),(R (R Z5655 u38 38) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2865,Z6757,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z364 71),Z4227,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1183,(R Z5117 u84 84),Z1183,Z1183⟩,⟨(R u44 Z2251 44),(R (R Z5738 u38 38) u102 102),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u62 Z3182 62),Z6889,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4614 u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5261 u38 38) u102 102),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2435,Z5839,Z2435,Z2435⟩,⟨Z3452,Z7083,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7463,(R u65 Z31 65)⟩,⟨Z811,(R Z4864 u76 76),Z811,Z811⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6494 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3990 u76 76),Z7824,(R Z272 u38 38)⟩,⟨Z1056,(R (R Z5008 u38 38) u102 102),Z1056,Z1056⟩,⟨(R u120 Z2064 120),(R Z5673 u107 107),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2941 57),Z6788,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4422,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5143 u38 38) u84 84) u102 102),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2295,Z5761,Z2295,Z2295⟩,⟨(R u95 Z3256 95),(R Z6922 u28 28),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R Z675 u30 30),(R Z4736 u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u95 (R u93 Z1594 93) 95),(R Z5279 u107 107),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R u44 Z2472 44),Z5954,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3508,Z7123,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,Z7539,(R u65 Z63 65)⟩,⟨Z859,(R Z4885 u76 76),Z859,Z859⟩,⟨(R u116 Z1854 116),(R (R Z5601 u38 38) u102 102),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2764,Z6654,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z315 7),(R Z4036 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1107,Z5034,Z1107,Z1107⟩,⟨(R Z2131 u107 107),Z5696,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2962 121),Z6811,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z484,Z4486,Z484,Z484⟩,⟨(R u95 Z1368 95),(R Z5170 u84 84),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2339,Z5785,Z2339,Z2339⟩,⟨Z3353,Z6971,Z3353,Z3353⟩⟩,⟨⟨Z693,(R (R Z4761 u76 76) u84 84),Z693,Z693⟩,⟨Z1644,Z5302,Z1644,Z1644⟩,⟨(R u121 Z2538 121),Z6046,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3550,Z7203,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R Z7596 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z915 u90 90),(R Z4915 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1921 u102 102),Z5627,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2825,Z6733,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4142 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z5063 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2188 u108 108),(R (R (R Z5719 u38 38) u102 102) u107 107),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u57 Z3034 57),(R Z6845 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4539 u38 38) u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5221,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z5809 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3412,Z7055,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z733 71),(R Z4806 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),Z5452,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2589 116),Z6178,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3632,Z7293,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,Z7405,(R u1 Z18 1)⟩,⟨Z788,(R (R (R Z4851 u38 38) u76 76) u102 102),Z788,Z788⟩,⟨Z1765,(R Z5475 u107 107),Z1765,Z1765⟩,⟨Z2651,(R Z6410 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3885,(R Z7741 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,Z4985,Z982,Z982⟩,⟨(R u71 Z2019 71),(R (R Z5659 u38 38) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6764,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z368 71),Z4318,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1199,(R Z5125 u84 84),Z1199,Z1199⟩,⟨(R u44 Z2255 44),(R (R Z5745 u38 38) u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u126 Z3205 126),Z6894,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z632,Z4635,Z632,Z632⟩,⟨(R u126 Z1546 126),(R (R Z5266 u38 38) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2448 u107 107),Z5845,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3469,Z7088,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z35,Z3754,Z7495,Z35⟩,⟨(R u1 Z823 1),(R (R Z4869 u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1823 44),Z5498,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6538 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4006 u38 38) u76 76) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1072,Z5015,Z1072,Z1072⟩,⟨(R u120 Z2076 120),(R Z5679 u107 107),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2945 57),Z6794,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4443,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5148 u84 84) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,Z5766,Z2316,Z2316⟩,⟨Z3318,Z6927,Z3318,Z3318⟩⟩,⟨⟨Z679,(R (R Z4742 u76 76) u107 107),Z679,Z679⟩,⟨(R u95 Z1604 95),(R Z5284 u107 107),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2495,Z5974,Z2495,Z2495⟩,⟨Z3519,Z7147,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3806,Z7549,(R u65 Z67 65)⟩,⟨(R u26 Z875 26),(R Z4890 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u116 Z1863 116),(R (R Z5607 u38 38) u102 102),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2770 u125 125),Z6714,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4047 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1116,Z5040,Z1116,Z1116⟩,⟨(R u44 Z2149 44),Z5703,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6818,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4508,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u95 Z1373 95),(R Z5181 u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R Z2346 u125 125),(R Z5792 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,Z6979,Z3372,Z3372⟩⟩,⟨⟨Z700,(R (R (R Z4773 u38 38) u76 76) u102 102),Z700,Z700⟩,⟨Z1659,Z5309,Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z6070,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z7217 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z153,Z3861,Z7624,Z153⟩,⟨Z922,(R Z4928 u107 107),Z922,Z922⟩,⟨(R u7 Z1981 7),Z5634,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2843,(R Z6738 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4154 u84 84) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z5068 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2202,(R (R (R Z5724 u38 38) u102 102) u107 107),Z2202,Z2202⟩,⟨(R u121 Z3055 121),Z6860,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z548,(R (R Z4548 u38 38) u102 102),Z548,Z548⟩,⟨(R (R Z1445 u76 76) u84 84),Z5241,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2401,Z5817,Z2401,Z2401⟩,⟨Z3422,Z7062,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z742 71),(R Z4828 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R (R Z5456 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u116 Z2602 116),Z6210,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3642,Z7300,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,Z7326,(R u1 Z4 1)⟩,⟨(R u95 (R u71 Z751 71) 95),(R Z4836 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1740,(R (R Z5462 u38 38) u102 102),Z1740,Z1740⟩,⟨(R Z2634 u52 52),Z6338,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z164,Z3874,(R Z7647 u28 28),Z164⟩,⟨Z942,Z4936,Z942,Z942⟩,⟨(R u7 Z1992 7),Z5645,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2853 120),Z6747,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4172 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R (R Z5093 u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2244 44),(R (R Z5730 u38 38) u102 102),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6875,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4570,Z557,Z557⟩,⟨(R u93 Z1481 93),Z5248,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2408,Z5823,Z2408,Z2408⟩,⟨Z3430,(R Z7072 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3725,Z7418,(R u65 Z23 65)⟩,⟨Z804,(R (R (R Z4857 u38 38) u76 76) u102 102),Z804,Z804⟩,⟨Z1790,Z5481,Z1790,Z1790⟩,⟨Z2665,Z6426,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3974 u76 76),(R Z7753 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1044 u29 29),Z4995,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2052 u38 38),Z5665,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6773,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4334 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1217 120),(R Z5134 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u44 Z2260 44),(R Z5753 u107 107),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z6903,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z652,Z4671,Z652,Z652⟩,⟨(R u95 Z1584 95),Z5271,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R Z2453 u107 107),Z5856,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3489,(R Z7097 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,Z7515,(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R Z4875 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z1833 44),(R (R Z5587 u38 38) u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2741,(R Z6566 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4016 u76 76) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R Z5021 u107 107),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z5685,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),Z6800,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 Z446 26),Z4467,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5157 u84 84) u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2323,Z5773,Z2323,Z2323⟩,⟨Z3326,Z6938,Z3326,Z3326⟩⟩,⟨⟨Z685,(R Z4747 u76 76),Z685,Z685⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5292,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6002,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3528,Z7182,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z7581,Z87⟩,⟨Z887,(R Z4900 u76 76),Z887,Z887⟩,⟨(R Z1895 u38 38),(R Z5617 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u62 Z2790 62),Z6719,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4083,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1124,Z5046,Z1124,Z1124⟩,⟨Z2169,(R (R Z5711 u38 38) u102 102),Z2169,Z2169⟩,⟨(R u57 Z3021 57),Z6833,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z506,(R (R Z4523 u38 38) u102 102),Z506,Z506⟩,⟨Z1381,Z5210,Z1381,Z1381⟩,⟨(R u62 Z2358 62),(R Z5800 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3380,Z7039,Z3380,Z3380⟩⟩,⟨⟨Z705,(R Z4779 u76 76),Z705,Z705⟩,⟨(R u1 Z1674 1),Z5441,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,Z6114,Z2560,Z2560⟩,⟨Z3613,Z7241,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3668,Z7370,(R u1 Z11 1)⟩,⟨Z774,(R Z4842 u76 76),Z774,Z774⟩,⟨Z1758,Z5466,Z1758,Z1758⟩,⟨(R u116 Z2643 116),(R Z6362 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R Z189 u76 76),Z3878,(R Z7690 u28 28),(R Z189 u76 76)⟩,⟨(R Z966 u84 84),Z4960,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z5652,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2859 120),Z6753,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4206,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5100 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2248 44),(R (R Z5734 u38 38) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6886,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z599,(R Z4600 u107 107),Z599,Z599⟩,⟨(R u93 Z1490 93),(R (R Z5258 u38 38) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2429,Z5834,Z2429,Z2429⟩,⟨Z3446,Z7079,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7445 u28 28),(R u65 Z28 65)⟩,⟨Z808,(R Z4861 u76 76),Z808,Z808⟩,⟨(R Z1815 u107 107),Z5488,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6462,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z3979 u76 76) u84 84),Z7802,(R Z269 u38 38)⟩,⟨(R u93 Z1051 93),(R (R Z5005 u38 38) u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5670,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z2938 57),(R Z6783 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4352,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u120 Z1228 120),(R (R (R Z5140 u38 38) u84 84) u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u44 Z2265 44),(R Z5757 u107 107),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R (R Z3234 u31 31) u64 64),Z6918,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z663,Z4716,Z663,Z663⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5276,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R u44 Z2461 44),Z5864,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3503,Z7107,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3784,(R Z7526 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R Z4882 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1848,(R (R Z5598 u38 38) u102 102),Z1848,Z1848⟩,⟨Z2757,Z6626,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z309 7),(R Z4026 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1103,(R Z5027 u107 107),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z5689,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),Z6807,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4476,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5163 u84 84) u107 107),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2332,Z5778,Z2332,Z2332⟩,⟨Z3341,Z6956,Z3341,Z3341⟩⟩,⟨⟨Z690,(R (R Z4755 u76 76) u84 84),Z690,Z690⟩,⟨(R u95 Z1638 95),Z5297,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u57 Z2515 57),Z6026,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,(R Z7192 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R Z7591 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4910 u38 38) u84 84) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1914,(R Z5623 u107 107),Z1914,Z1914⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6730,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4119,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1128,(R Z5058 u84 84),Z1128,Z1128⟩,⟨(R Z2185 u108 108),(R (R Z5716 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u57 Z3031 57),(R Z6841 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z519,(R (R Z4528 u38 38) u102 102),Z519,Z519⟩,⟨Z1387,Z5216,Z1387,Z1387⟩,⟨(R u126 Z2377 126),(R Z5805 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,Z7046,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4801 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z5445 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6142,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3618,Z7265,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,Z7400,(R u1 Z15 1)⟩,⟨Z782,(R Z4848 u76 76),Z782,Z782⟩,⟨Z1762,Z5472,Z1762,Z1762⟩,⟨(R u116 Z2647 116),Z6378,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3882,Z7707,(R (R Z193 u76 76) u84 84)⟩,⟨Z971,(R (R Z4980 u38 38) u102 102),Z971,Z971⟩,⟨(R u71 Z2013 71),(R (R Z5656 u38 38) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2866,Z6759,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z365 71),Z4230,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1184,(R Z5119 u84 84),Z1184,Z1184⟩,⟨(R u44 Z2252 44),(R (R Z5739 u38 38) u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u62 Z3191 62),Z6890,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z626,(R Z4616 u107 107),Z626,Z626⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5262 u38 38) u102 102),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2437,Z5841,Z2437,Z2437⟩,⟨Z3454,Z7084,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7469,(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R Z4866 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,Z5493,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6506,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z287,(R Z3999 u76 76),Z7826,Z287⟩,⟨(R u93 Z1058 93),(R (R Z5010 u38 38) u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u120 Z2073 120),(R Z5674 u107 107),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2942 57),Z6790,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4427 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5144 u38 38) u84 84) u102 102),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2304,Z5762,Z2304,Z2304⟩,⟨(R u95 Z3257 95),Z6924,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4739 u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R Z5280 u107 107),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨Z2482,Z5958,Z2482,Z2482⟩,⟨Z3509,(R Z7132 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,Z7541,(R u65 Z64 65)⟩,⟨Z864,(R Z4887 u76 76),Z864,Z864⟩,⟨(R u116 Z1856 116),(R (R Z5602 u38 38) u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2766 u125 125),Z6678,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4042 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,Z5035,Z1108,Z1108⟩,⟨Z2136,Z5697,Z2136,Z2136⟩,⟨(R u121 Z2963 121),Z6813,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4490,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1369,(R Z5172 u84 84),Z1369,Z1369⟩,⟨(R Z2342 u125 125),Z5788,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3355,(R Z6972 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z695,(R (R Z4762 u76 76) u84 84),Z695,Z695⟩,⟨Z1646,Z5305,Z1646,Z1646⟩,⟨(R u121 Z2541 121),Z6054,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,Z7204,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,Z7605,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4919 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1922 u102 102),Z5628,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2836,Z6734,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4146 u38 38) u84 84) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R (R Z5064 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2194 44),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u121 Z3045 121),(R Z6847 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4545 u38 38) u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5236 u38 38) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R Z5812 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3413,(R Z7058 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z736 71),(R Z4807 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),Z5453,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2590 116),Z6182,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3633,Z7294,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,Z7408,(R u65 Z19 65)⟩,⟨Z794,(R (R (R Z4852 u38 38) u76 76) u102 102),Z794,Z794⟩,⟨Z1771,(R Z5476 u107 107),Z1771,Z1771⟩,⟨Z2655,(R Z6411 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3886,(R Z7743 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),Z4989,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),(R (R Z5661 u38 38) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6765,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4322,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5127 u38 38) u84 84) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u44 Z2256 44),(R (R Z5746 u38 38) u102 102),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 Z3206 126),Z6895,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u93 Z635 93),Z4647,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u95 (R u93 Z1580 93) 95),(R (R Z5267 u38 38) u102 102),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R Z2449 u107 107),Z5848,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3470,Z7089,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7496,(R u1 Z36 1)⟩,⟨(R u1 Z825 1),(R (R Z4870 u76 76) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1825,Z5499,Z1825,Z1825⟩,⟨Z2719,(R Z6542 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R Z296 u102 102),(R Z4010 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1076,Z5016,Z1076,Z1076⟩,⟨(R Z2078 u102 102),Z5680,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2946 57),Z6795,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4446,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5149 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2318,Z5767,Z2318,Z2318⟩,⟨Z3319,Z6932,Z3319,Z3319⟩⟩,⟨⟨Z680,(R Z4743 u76 76),Z680,Z680⟩,⟨Z1606,Z5285,Z1606,Z1606⟩,⟨(R (R Z2501 u108 108) u128 128),Z5978,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3521,Z7149,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3808,Z7554,(R u65 Z68 65)⟩,⟨Z877,(R Z4893 u76 76),Z877,Z877⟩,⟨(R Z1866 u108 108),(R Z5608 u107 107),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2771 u125 125),Z6715,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4071,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1118,Z5041,Z1118,Z1118⟩,⟨(R u44 Z2151 44),Z5707,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6819 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4515 u38 38) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1375,(R Z5182 u84 84),Z1375,Z1375⟩,⟨(R Z2347 u125 125),(R Z5794 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,Z6985,Z3373,Z3373⟩⟩,⟨⟨Z701,(R Z4774 u76 76),Z701,Z701⟩,⟨(R u1 Z1663 1),Z5312,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6074,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z7219,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z160,Z3864,(R Z7633 u28 28),Z160⟩,⟨Z926,Z4931,Z926,Z926⟩,⟨(R u7 Z1984 7),Z5636,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u56 56),Z6740,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4162 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5069 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,(R (R Z5725 u38 38) u102 102),Z2204,Z2204⟩,⟨(R u121 Z3057 121),Z6862,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4551 u38 38) u102 102),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5242,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z5818,Z2402,Z2402⟩,⟨Z3424,Z7063,Z3424,Z3424⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4829 u76 76) u107 107),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1714,(R (R Z5457 u38 38) u102 102),Z1714,Z1714⟩,⟨Z2611,Z6214,Z2611,Z2611⟩,⟨Z3644,Z7301,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,Z7337,(R u1 Z5 1)⟩,⟨Z758,(R (R (R Z4838 u38 38) u76 76) u102 102),Z758,Z758⟩,⟨Z1746,(R (R Z5463 u38 38) u102 102),Z1746,Z1746⟩,⟨(R Z2635 u52 52),Z6350,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z165,Z3875,(R Z7649 u28 28),Z165⟩,⟨Z943,(R (R Z4955 u38 38) u102 102),Z943,Z943⟩,⟨(R u7 Z1993 7),Z5646,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2854 120),Z6749,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4176 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5095 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u44 Z2245 44),(R (R Z5731 u38 38) u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u116 Z3106 116),Z6877,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u44 Z559 44),Z4587,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R Z5249 u107 107),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨Z2413,Z5826,Z2413,Z2413⟩,⟨Z3441,Z7074,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3727,(R Z7424 u28 28),(R u65 Z25 65)⟩,⟨(R Z805 u76 76),(R (R (R Z4858 u38 38) u76 76) u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1791,Z5482,Z1791,Z1791⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6430,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3975 u76 76),Z7797,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R (R Z5002 u38 38) u102 102),Z1046,Z1046⟩,⟨(R (R Z2053 u38 38) u56 56),Z5666,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u120 Z2920 120),Z6779,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4335 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R Z5136 u84 84),Z1222,Z1222⟩,⟨(R u44 Z2261 44),(R Z5754 u107 107),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3211,Z6904,Z3211,Z3211⟩⟩,⟨⟨Z653,Z4688,Z653,Z653⟩,⟨(R u95 Z1585 95),Z5272,(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2454,Z5858,Z2454,Z2454⟩,⟨Z3498,Z7099,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,Z7516,(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z4876 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1836 44),(R Z5589 u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2743,Z6602,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z305 7),(R Z4019 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1098 u30 30),(R Z5022 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2105,Z5686,Z2105,Z2105⟩,⟨(R u121 Z2952 121),Z6801,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4469 u38 38) u102 102),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5158 u84 84) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2325,Z5774,Z2325,Z2325⟩,⟨Z3327,Z6939,Z3327,Z3327⟩⟩,⟨⟨Z686,(R Z4749 u76 76),Z686,Z686⟩,⟨(R u95 Z1633 95),Z5293,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨Z2507,Z6006,Z2507,Z2507⟩,⟨Z3530,Z7188,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z7583,Z88⟩,⟨Z897,(R Z4903 u76 76),Z897,Z897⟩,⟨Z1897,(R Z5618 u107 107),Z1897,Z1897⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6720,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4087 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1125,Z5052,Z1125,Z1125⟩,⟨Z2171,(R (R Z5712 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u57 Z3022 57),Z6834,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,(R (R Z4524 u38 38) u102 102),Z514,Z514⟩,⟨(R u95 Z1384 95),(R (R Z5211 u38 38) u102 102),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u62 Z2360 62),(R Z5801 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3382,Z7040,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R Z4780 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5442,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2579,Z6115,Z2579,Z2579⟩,⟨Z3614,Z7247,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,Z7378,(R u1 Z12 1)⟩,⟨Z777,(R Z4843 u76 76),Z777,Z777⟩,⟨(R Z1759 u102 102),Z5467,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2644 116),(R Z6363 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3879,(R Z7691 u28 28),(R Z190 u84 84)⟩,⟨(R Z967 u84 84),Z4962,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),(R (R Z5653 u38 38) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2860 120),(R Z6754 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z362 71),Z4207,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5101 u84 84),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u44 Z2249 44),(R (R Z5736 u38 38) u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6887,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4602 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R (R Z5259 u38 38) u102 102) u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2430,Z5837,Z2430,Z2430⟩,⟨Z3449,Z7081,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7446 u28 28),(R u65 Z29 65)⟩,⟨(R Z809 u76 76),(R Z4862 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1816 u107 107),Z5489,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6466,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3982 u76 76),Z7809,(R Z270 u38 38)⟩,⟨Z1053,(R (R Z5006 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2061,Z5671,Z2061,Z2061⟩,⟨(R u57 Z2939 57),Z6785,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4364,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),(R (R (R Z5141 u38 38) u84 84) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u44 Z2266 44),(R Z5759 u107 107),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R (R Z3235 u31 31) u64 64),Z6919,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z667,(R (R Z4733 u76 76) u84 84),Z667,Z667⟩,⟨(R u95 (R u93 Z1591 93) 95),(R Z5277 u107 107),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨Z2463,Z5865,Z2463,Z2463⟩,⟨Z3505,(R Z7118 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3786,(R Z7528 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R Z4883 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1850 116),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2758,Z6634,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z312 7),(R Z4030 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1104,Z5029,Z1104,Z1104⟩,⟨(R u121 Z2126 121),Z5691,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),(R Z6808 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z462,(R Z4478 u107 107),Z462,Z462⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5165 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2334,Z5779,Z2334,Z2334⟩,⟨Z3351,(R Z6961 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z691,(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),Z691,Z691⟩,⟨(R u95 Z1640 95),Z5299,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u57 Z2518 57),Z6030,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3546,Z7195,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R Z7592 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z913 u84 84),(R Z4911 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1919 u102 102),Z5625,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6731,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4123 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z5060 u84 84),Z1129,Z1129⟩,⟨(R Z2186 u108 108),(R (R (R Z5717 u38 38) u102 102) u107 107),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u57 Z3032 57),(R Z6842 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4531 u38 38) u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1391,Z5217,Z1391,Z1391⟩,⟨(R u126 Z2380 126),(R Z5806 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3388,Z7050,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4802 u38 38) u76 76) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5446,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),Z6150,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3619,Z7273,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3692,(R Z7401 u28 28),(R u1 Z16 1)⟩,⟨Z783,(R (R (R Z4849 u38 38) u76 76) u102 102),Z783,Z783⟩,⟨(R Z1763 u102 102),(R Z5473 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2648 116),Z6382,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z194,Z3883,Z7713,Z194⟩,⟨Z973,(R Z4982 u107 107),Z973,Z973⟩,⟨(R u71 Z2016 71),(R (R Z5657 u38 38) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2868,Z6761,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z366 71),Z4231,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1187,(R Z5120 u84 84),Z1187,Z1187⟩,⟨(R u44 Z2253 44),(R (R Z5741 u38 38) u102 102),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6891 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z629,(R Z4619 u107 107),Z629,Z629⟩,⟨(R u126 Z1541 126),(R (R Z5263 u38 38) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2441,Z5842,Z2441,Z2441⟩,⟨Z3456,(R Z7085 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R Z7491 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R Z4867 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u44 Z1820 44),Z5494,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u116 Z2706 116),Z6510,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z290,(R Z4002 u76 76),Z7831,Z290⟩,⟨(R u93 Z1064 93),(R (R Z5011 u38 38) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2074,(R Z5676 u107 107),Z2074,Z2074⟩,⟨(R u57 Z2943 57),Z6792,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4431,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R (R Z5146 u38 38) u84 84) u102 102),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2310,Z5763,Z2310,Z2310⟩,⟨(R (R Z3258 u125 125) u128 128),Z6925,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4740 u38 38) u76 76) u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u95 Z1597 95),(R Z5281 u107 107),(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨Z2484,Z5962,Z2484,Z2484⟩,⟨Z3512,(R Z7134 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3803,Z7543,(R u65 Z65 65)⟩,⟨(R u26 Z866 26),(R Z4888 u76 76),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1857,(R (R Z5604 u38 38) u102 102),Z1857,Z1857⟩,⟨(R Z2767 u125 125),Z6686,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4044 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1113,Z5036,Z1113,Z1113⟩,⟨(R u44 Z2140 44),Z5700,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6815,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z488 u76 76),Z4494,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1370,(R Z5173 u84 84),Z1370,Z1370⟩,⟨(R Z2344 u125 125),(R Z5789 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,Z6976,Z3357,Z3357⟩⟩,⟨⟨Z696,(R (R Z4766 u76 76) u84 84),Z696,Z696⟩,⟨Z1649,Z5306,Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z6058,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z7212,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,Z7607,(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R (R Z4926 u38 38) u102 102),Z917,Z917⟩,⟨Z1923,Z5630,Z1923,Z1923⟩,⟨Z2838,Z6735,Z2838,Z2838⟩⟩,⟨⟨Z334,(R (R (R Z4147 u38 38) u84 84) u102 102),Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z5065 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2196 44),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z3046 121),Z6856,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4546 u38 38) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5237,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2393 126),(R Z5813 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3415,Z7060,Z3415,Z3415⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4809 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1704 65),(R (R Z5454 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2598 116),(R Z6194 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3635,(R Z7297 u28 28),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z7412,(R u65 Z20 65)⟩,⟨Z798,(R (R (R Z4853 u38 38) u76 76) u102 102),Z798,Z798⟩,⟨Z1773,(R Z5477 u107 107),Z1773,Z1773⟩,⟨Z2656,Z6418,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3898,(R Z7748 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4991 u38 38) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R (R Z5662 u38 38) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6766,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4327 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1206 u56 56),(R Z5128 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u44 Z2257 44),(R (R Z5748 u38 38) u102 102),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u126 Z3207 126),Z6896,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4651,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u95 (R u93 Z1581 93) 95),(R Z5268 u107 107),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R Z2450 u107 107),Z5849,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3471,Z7090,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R Z7502 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),(R (R Z4871 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u44 Z1827 44),Z5502,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2722,(R Z6546 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R Z297 u102 102),(R Z4011 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1077,Z5017,Z1077,Z1077⟩,⟨Z2083,Z5681,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z6796 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4450,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5150 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2319,Z5768,Z2319,Z2319⟩,⟨Z3321,Z6933,Z3321,Z3321⟩⟩,⟨⟨Z682,(R Z4744 u76 76),Z682,Z682⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5288,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5986,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3524,Z7153,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3809,Z7558,(R u65 Z69 65)⟩,⟨(R u26 Z879 26),(R Z4896 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1871,Z5610,Z1871,Z1871⟩,⟨Z2772,Z6716,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z321 71),Z4074,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1119,Z5042,Z1119,Z1119⟩,⟨Z2154,(R (R (R Z5708 u38 38) u102 102) u107 107),Z2154,Z2154⟩,⟨Z3018,(R Z6829 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4518 u38 38) u102 102) u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1376,(R Z5188 u84 84),Z1376,Z1376⟩,⟨Z2348,(R Z5795 u107 107),Z2348,Z2348⟩,⟨Z3375,Z7009,Z3375,Z3375⟩⟩,⟨⟨Z702,(R (R Z4775 u76 76) u107 107),Z702,Z702⟩,⟨(R u1 Z1666 1),(R (R Z5432 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),Z6078,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3570,Z7220,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z161,Z3866,Z7636,Z161⟩,⟨Z935,Z4932,Z935,Z935⟩,⟨(R u7 Z1986 7),Z5637,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u56 56),Z6741,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4163 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5071 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,(R (R Z5726 u38 38) u102 102),Z2207,Z2207⟩,⟨(R u121 Z3059 121),Z6864,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,(R Z4554 u107 107),Z551,Z551⟩,⟨(R u95 (R u93 Z1475 93) 95),Z5243,(R u95 (R u93 Z1475 93) 95),(R u95 (R u93 Z1475 93) 95)⟩,⟨Z2403,Z5819,Z2403,Z2403⟩,⟨Z3425,Z7067,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R Z4830 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R (R Z5458 u38 38) u102 102),Z1726,Z1726⟩,⟨Z2613,(R Z6254 u28 28),Z2613,Z2613⟩,⟨Z3645,Z7302,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z7347,(R u1 Z6 1)⟩,⟨Z770,(R Z4839 u76 76),Z770,Z770⟩,⟨Z1752,(R Z5464 u107 107),Z1752,Z1752⟩,⟨(R u116 Z2640 116),Z6354,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z166,Z3876,Z7660,Z166⟩,⟨Z958,(R Z4957 u107 107),Z958,Z958⟩,⟨(R u7 Z1995 7),Z5648,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2855 120),Z6750,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4182 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z5096 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u44 Z2246 44),(R (R Z5732 u38 38) u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6884,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4594 u107 107),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u95 (R u93 Z1485 93) 95),Z5250,(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨Z2423,Z5827,Z2423,Z2423⟩,⟨Z3443,Z7075,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3729,Z7427,(R u65 Z26 65)⟩,⟨(R Z806 u76 76),(R (R Z4859 u76 76) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1813 u107 107),Z5486,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2694 116),Z6450,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z247,(R Z3976 u76 76),Z7798,Z247⟩,⟨(R Z1047 u29 29),(R (R (R Z5003 u38 38) u102 102) u107 107),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5667,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6780,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u1 Z396 1),Z4339,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u120 Z1223 120),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u44 Z2262 44),(R Z5755 u107 107),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R Z3232 u64 64),Z6905,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z654,Z4704,Z654,Z654⟩,⟨(R u95 Z1586 95),Z5273,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u44 Z2455 44),Z5859,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3500,Z7100,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R Z7523 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R Z4877 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,Z5590,Z1845,Z1845⟩,⟨Z2744,Z6606,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z306 7),(R Z4022 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1101 u30 30),(R Z5023 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2115 121),Z5687,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z6803,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z453,(R (R Z4470 u38 38) u102 102),Z453,Z453⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5159 u84 84) u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2326,Z5775,Z2326,Z2326⟩,⟨Z3328,Z6941,Z3328,Z3328⟩⟩,⟨⟨Z687,(R Z4750 u76 76),Z687,Z687⟩,⟨(R u95 Z1634 95),Z5294,(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R u57 Z2509 57),Z6010,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3531,Z7189,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R Z7589 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z4904 u84 84),Z909,Z909⟩,⟨Z1909,(R Z5619 u107 107),Z1909,Z1909⟩,⟨(R u126 Z2803 126),Z6723,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4091,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1126,Z5053,Z1126,Z1126⟩,⟨Z2180,(R (R Z5713 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u57 Z3029 57),Z6838,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z515,(R (R Z4526 u38 38) u102 102),Z515,Z515⟩,⟨(R u95 Z1385 95),(R Z5213 u107 107),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R u62 Z2364 62),(R Z5802 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3384,Z7042,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R Z4782 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),(R (R Z5443 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z6130 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3615,(R Z7249 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,Z7385,(R u1 Z13 1)⟩,⟨Z779,(R Z4845 u76 76),Z779,Z779⟩,⟨(R Z1760 u102 102),Z5469,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2645 116),Z6370,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3880,(R Z7696 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z968 u84 84),Z4964,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2010 71),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2863,Z6756,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4211 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R (R Z5116 u38 38) u84 84) u102 102),Z1182,Z1182⟩,⟨(R u44 Z2250 44),(R (R Z5737 u38 38) u102 102),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u62 Z3181 62),Z6888,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z621,(R Z4607 u107 107),Z621,Z621⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5260 u38 38) u102 102),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2431,Z5838,Z2431,Z2431⟩,⟨Z3451,Z7082,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7461,(R u65 Z30 65)⟩,⟨(R Z810 u76 76),(R Z4863 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1817 u107 107),Z5490,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2700 116),Z6474,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3983 u76 76),Z7816,(R Z271 u38 38)⟩,⟨(R u93 Z1054 93),(R (R Z5007 u38 38) u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u120 Z2062 120),(R Z5672 u107 107),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2940 57),Z6786,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4367,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,(R (R (R Z5142 u38 38) u84 84) u102 102),Z1235,Z1235⟩,⟨(R u44 Z2267 44),(R Z5760 u107 107),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u95 Z3255 95),Z6920,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4734 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u95 (R u93 Z1592 93) 95),(R Z5278 u107 107),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R u44 Z2467 44),Z5871,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3506,Z7121,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,(R Z7530 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z4884 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1851,(R (R Z5600 u38 38) u102 102),Z1851,Z1851⟩,⟨Z2761,Z6642,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z314 7),(R Z4034 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,Z5030,Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z5692,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),Z6810,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z473,Z4484,Z473,Z473⟩,⟨(R Z1365 u28 28),(R Z5166 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,Z5781,Z2336,Z2336⟩,⟨Z3352,Z6964,Z3352,Z3352⟩⟩,⟨⟨Z692,(R (R Z4758 u76 76) u84 84),Z692,Z692⟩,⟨Z1643,Z5301,Z1643,Z1643⟩,⟨(R u121 Z2535 121),Z6031,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z7202,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R Z7594 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4914 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1920 u102 102),Z5626,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u126 Z2816 126),Z6732,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4138 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,(R (R (R Z5718 u38 38) u102 102) u107 107),Z2187,Z2187⟩,⟨(R u57 Z3033 57),(R Z6843 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4535 u38 38) u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1427,Z5220,Z1427,Z1427⟩,⟨(R u126 Z2384 126),(R Z5807 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,Z7054,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4804 u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),Z5447,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6174,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3620,Z7275,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3694,Z7404,(R u1 Z17 1)⟩,⟨Z787,(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),Z787,Z787⟩,⟨(R Z1764 u102 102),(R Z5474 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u116 Z2649 116),Z6406,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3884,Z7717,(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,Z4984,Z976,Z976⟩,⟨(R u71 Z2018 71),(R (R Z5658 u38 38) u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2877,Z6763,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z367 71),Z4248,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1193,(R Z5121 u84 84),Z1193,Z1193⟩,⟨(R u44 Z2254 44),(R (R Z5742 u38 38) u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u126 Z3204 126),Z6893,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u93 Z631 93),Z4623,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 Z1542 126),(R (R Z5264 u38 38) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2443,Z5843,Z2443,Z2443⟩,⟨Z3458,Z7087,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3752,Z7494,(R u65 Z34 65)⟩,⟨(R u1 Z819 1),(R (R Z4868 u76 76) u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1822,Z5497,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6514,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z294,(R Z4003 u76 76),Z7847,Z294⟩,⟨(R u93 Z1067 93),(R Z5012 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u120 Z2075 120),(R Z5678 u107 107),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z2944 57),Z6793,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4435 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5147 u38 38) u84 84) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,Z5764,Z2313,Z2313⟩,⟨Z3317,Z6926,Z3317,Z3317⟩⟩,⟨⟨(R Z678 u30 30),(R Z4741 u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u95 Z1598 95),(R Z5283 u107 107),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨Z2489,Z5970,Z2489,Z2489⟩,⟨Z3517,Z7145,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3805,Z7547,(R u65 Z66 65)⟩,⟨(R u26 Z873 26),(R Z4889 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u116 Z1860 116),(R (R Z5606 u38 38) u102 102),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2769 u125 125),Z6713,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4046 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,Z5037,Z1114,Z1114⟩,⟨(R u44 Z2147 44),Z5701,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6817,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4506,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u95 Z1372 95),(R Z5176 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R Z2345 u125 125),(R Z5790 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3359,Z6977,Z3359,Z3359⟩⟩,⟨⟨Z699,(R Z4769 u76 76),Z699,Z699⟩,⟨(R Z1658 u128 128),Z5308,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2544 121),(R Z6062 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3566,Z7216,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z7613,Z141⟩,⟨Z919,Z4927,Z919,Z919⟩,⟨Z1977,Z5632,Z1977,Z1977⟩,⟨Z2842,Z6737,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z335 7),(R Z4150 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1145 7),(R Z5066 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2198 44),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3048 121),Z6858,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z547,(R (R Z4547 u38 38) u102 102),Z547,Z547⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5238 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2396 u102 102),(R Z5816 u107 107),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3417,Z7061,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4827 u38 38) u76 76) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1706,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1706,Z1706⟩,⟨(R u116 Z2599 116),Z6206,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3641,Z7299,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R Z7413 u28 28),(R u65 Z21 65)⟩,⟨Z799,(R (R (R Z4854 u38 38) u76 76) u102 102),Z799,Z799⟩,⟨Z1787,(R Z5479 u107 107),Z1787,Z1787⟩,⟨Z2658,Z6419,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3903 u84 84),(R Z7749 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z4993 u107 107),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z5663 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2914 120),Z6768,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z386,Z4330,Z386,Z386⟩,⟨(R Z1207 u56 56),(R Z5130 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u44 Z2258 44),(R (R Z5749 u38 38) u102 102),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u126 Z3208 126),Z6898,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4656,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u95 (R u93 Z1582 93) 95),Z5269,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨Z2451,Z5852,Z2451,Z2451⟩,⟨Z3472,Z7092,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7506,(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R (R Z4872 u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1829 44),Z5504,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2735,(R Z6550 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R Z298 u102 102),(R Z4012 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z5682,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6798,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z436,Z4462,Z436,Z436⟩,⟨(R u26 Z1296 26),(R Z5151 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2320,Z5770,Z2320,Z2320⟩,⟨Z3322,Z6934,Z3322,Z3322⟩⟩,⟨⟨Z683,(R Z4745 u76 76),Z683,Z683⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5290,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2504 u128 128),(R Z5990 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3525,Z7155,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R Z7568 u28 28),(R u65 Z70 65)⟩,⟨(R u26 Z882 26),(R Z4897 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1893 u38 38),Z5613,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u62 Z2777 62),Z6717,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4079 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,Z5043,Z1121,Z1121⟩,⟨(R Z2161 u58 58),(R (R Z5709 u38 38) u102 102),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z3019 57),Z6831,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z499,(R (R (R Z4519 u38 38) u102 102) u107 107),Z499,Z499⟩,⟨(R u95 Z1378 95),(R Z5192 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u62 Z2351 62),(R Z5796 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,Z7017,Z3376,Z3376⟩⟩,⟨⟨Z703,(R Z4776 u76 76),Z703,Z703⟩,⟨(R u1 Z1668 1),Z5435,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2551 121),Z6082,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z7222,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z162,Z3868,(R Z7645 u28 28),Z162⟩,⟨Z938,Z4933,Z938,Z938⟩,⟨(R u7 Z1987 7),Z5641,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2851,Z6743,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z339 7),(R Z4167 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5072 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2209,(R (R Z5727 u38 38) u102 102),Z2209,Z2209⟩,⟨(R Z3069 u107 107),Z6866,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u44 Z553 44),(R Z4555 u107 107),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u95 (R u93 Z1476 93) 95),Z5245,(R u95 (R u93 Z1476 93) 95),(R u95 (R u93 Z1476 93) 95)⟩,⟨Z2404,Z5821,Z2404,Z2404⟩,⟨Z3427,Z7068,Z3427,Z3427⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4832 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1734 u38 38),(R (R Z5459 u38 38) u102 102),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2630,(R Z6310 u28 28),Z2630,Z2630⟩,⟨Z3647,Z7314,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39353 ok39353)
