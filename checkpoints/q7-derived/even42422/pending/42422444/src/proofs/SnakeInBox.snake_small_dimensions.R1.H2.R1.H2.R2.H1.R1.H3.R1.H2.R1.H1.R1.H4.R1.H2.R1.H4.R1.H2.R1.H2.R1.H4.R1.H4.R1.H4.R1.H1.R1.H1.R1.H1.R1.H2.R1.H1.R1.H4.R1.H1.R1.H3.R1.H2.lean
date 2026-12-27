import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s15206 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 720657312494387220) (lf 57349) (lf 57349)) (lf 3154468903) (lf 57731273498665) (lf 119852807651339)) (node (node (lf 81605370723245044590002182) (lf 127555697967208) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 140200686117047) (lf 1007707) (lf 1026915279751708696)) (node (node (lf 1269787) (lf 828759099465662500) (lf 1269787) (lf 1269787)) (lf 14832672909) (lf 3457325) (lf 105559559241768)) (node (lf 12013838499) (lf 6510321755) (lf 3416479) (lf 981884780365283382))) (node (node (node (lf 1597579) (lf 747678911131074580) (lf 1597579) (lf 1597579)) (lf 864788446912544912) (lf 1071986469458690218) (lf 105558753935371)) (node (node (lf 1187857) (lf 7453178237092054122508) (lf 1187857) (lf 1187857)) (lf 106115288670369) (lf 141304358887615) (lf 688152)) (node (node (lf 10478164982626875818004) (lf 999900283755282474) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 16040730831) (lf 3547567) (lf 8043600165833586163756)) (node (lf 1026915284114751620) (lf 140202699612367) (lf 9060286488) (lf 9371999931821271629878))) (node (node (node (lf 13221798021) (lf 101165808287776) (lf 13221798021) (lf 13221798021)) (lf 1499191) (lf 131407411994831) (lf 14630469643)) (node (node (lf 14027202705) (lf 6493974571253223391252) (lf 14027202705) (lf 14027202705)) (lf 15235375299) (lf 3260685) (lf 10469310492)) (node (lf 2214846487) (lf 1728659) (lf 3539285) (lf 125355869110316)) (node (lf 57727649128485) (lf 1876069) (lf 85771235786780) (lf 15301640264))) (node (node (node (lf 614411) (lf 891803994811842598) (lf 614411) (lf 614411)) (lf 12953526455) (lf 1859795) (lf 15704342539)) (node (node (lf 85771907383428) (lf 7010456384819777716246) (lf 85771907383428) (lf 85771907383428)) (lf 57729796874311) (lf 3375389) (lf 1035913683048071196)) (node (lf 35736342732825) (lf 1794139) (lf 3506533) (lf 688180)) (node (lf 26941055082509) (lf 61029942616103) (lf 6442778635) (lf 14630518874)))) (node (node (node (node (lf 77978150488493595035746308) (lf 693631317556019212) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 16040468655) (lf 15638249700) (lf 139646432870411)) (node (node (lf 1433745) (lf 936856483760046148) (lf 1433745) (lf 1433745)) (lf 17114325167) (lf 1711434936395595868) (lf 125351036878872)) (node (node (lf 120407194837147) (lf 828755801064947750) (lf 120407194837147) (lf 120407194837147)) (lf 1062970472298741900) (lf 3424565) (lf 688168)) (node (lf 15235080355) (lf 6510321693) (lf 3539325) (lf 1053942375477051446))) (node (node (node (lf 7158066364012550996100) (lf 891794099207192596) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105564995944592) (lf 7315742821) (lf 9060384840)) (node (node (lf 3288604689) (lf 7453232280287582666764) (lf 3288604689) (lf 3288604689)) (lf 1153027619828400288) (lf 140754602934462) (lf 126450683084824)) (node (node (lf 88521223397525) (lf 909831590682116158) (lf 88521223397525) (lf 88521223397525)) (lf 16040714439) (lf 3195211) (lf 94563637723180)) (node (lf 88858040197222780681601030) (lf 1585320401457348640) (lf 119852807421963) (lf 12885590080))) (node (node (node (lf 581639) (lf 747687707224096804) (lf 581639) (lf 581639)) (lf 101717107957927) (lf 1144045712696787118) (lf 1106016)) (node (node (lf 10403094675) (lf 828752501322055700) (lf 10403094675) (lf 10403094675)) (lf 15369543875) (lf 3244303) (lf 94568469331996)) (node (lf 6375596059) (lf 12544308438262509879316) (lf 3490139) (lf 9371999926323713490988)) (node (lf 10994466657705893576714) (lf 107598678058756990325784612) (lf 1035913685531148316) (lf 1026940568519524436))) (node (node (node (lf 1663115) (lf 1071947979906990118) (lf 1663115) (lf 1663115)) (lf 12819194011) (lf 958565) (lf 1026906483658555416)) (node (node (lf 85771907383428) (lf 936849887629803542) (lf 85771907383428) (lf 85771907383428)) (lf 12175328513094792527882) (lf 3490077) (lf 819749693805658152)) (node (lf 87046201075363972919820304) (lf 104576584825608357357895706) (lf 3457387) (lf 1144034160575987764)) (node (lf 11068262641749675245580) (lf 128108608643239) (lf 1105960) (lf 128657491050586)))) (node (node (node (node (lf 1335429) (lf 765688911594078220) (lf 1335429) (lf 1335429)) (lf 12819226791) (lf 109412288176133265261609002) (lf 100061195714571)) (node (node (lf 1695883) (lf 1044943974328762438) (lf 1695883) (lf 1695883)) (lf 35738356162593) (lf 17181802716) (lf 12214255640)) (node (node (lf 14698143899) (lf 891813892429758502) (lf 14698143899) (lf 14698143899)) (lf 7449747535) (lf 3359031) (lf 1144039658134208552)) (node (lf 55528357437477) (lf 1810589) (lf 3441023) (lf 8486484158687564480566))) (node (node (node (lf 9463472261) (lf 891795198718820374) (lf 9463472261) (lf 9463472261)) (lf 12282388643) (lf 1941739) (lf 126452897726536)) (node (node (lf 10805715085) (lf 909828289194442764) (lf 10805715085) (lf 10805715085)) (lf 13356277955) (lf 3195139) (lf 15435874328)) (node (lf 121506572230797) (lf 1513254010252492816) (lf 3244369) (lf 1026915279752036396)) (node (lf 819750800901554310) (lf 7181492323) (lf 1138712) (lf 125357211287616))) (node (node (node (lf 1630343) (lf 891802895300214820) (lf 1630343) (lf 1630343)) (lf 105015642841255) (lf 974899) (lf 1035953267681312868)) (node (node (lf 12013756563) (lf 828753600833699860) (lf 12013756563) (lf 12013756563)) (lf 12027628456416746422278) (lf 3227927) (lf 100066027552796)) (node (lf 10805829787) (lf 1827027) (lf 3318163) (lf 12214255668)) (node (lf 15772000427) (lf 125909316706469) (lf 94567328481320) (lf 1144034160575987796))) (node (node (node (lf 9887652990688889487364) (lf 891809492369981488) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12752076954) (lf 8523800631) (lf 3489988632)) (node (node (lf 84022336846697872777953286) (lf 8191210137324945391642) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 15772246211) (lf 3326241) (lf 1144008871808172072)) (node (lf 864779649745649808) (lf 122610245066907) (lf 3482023) (lf 1053967664244621364)) (node (lf 1062946280693907620) (lf 131407143526567) (lf 1035922481624170540) (lf 15435874400)))) (node (node (node (node (lf 1335431) (lf 936825697434468364) (lf 1335431) (lf 1335431)) (lf 35737416622125) (lf 131407411962027) (lf 1026920779659116598)) (node (node (lf 1433759) (lf 1071984263790706792) (lf 1433759) (lf 1433759)) (lf 175926222913568) (lf 14093884496544902529086) (lf 119852807815192)) (node (node (lf 18143888236565) (lf 1044936279760633894) (lf 18143888236565) (lf 18143888236565)) (lf 7449731143) (lf 3408193) (lf 981879282806980652)) (node (lf 125905692565637) (lf 12913288357932668928030) (lf 85763786211339) (lf 12214599734))) (node (node (node (lf 10000375941) (lf 792718205939744794) (lf 10000375941) (lf 10000375941)) (lf 1387172460461703204) (lf 1941677) (lf 126452897726548)) (node (node (lf 11879456905) (lf 8781559983183671934988) (lf 11879456905) (lf 11879456905)) (lf 13624729795) (lf 3383707) (lf 85765396955164)) (node (lf 990879889489084564) (lf 1728595) (lf 3391829) (lf 119858310889516)) (node (lf 8486322024707295297670) (lf 15369789603) (lf 85771235524636) (lf 688200))) (node (node (node (lf 1138699) (lf 765703205245239334) (lf 1138699) (lf 1138699)) (lf 855785096552530070) (lf 811091) (lf 1053968765970890854)) (node (node (lf 29139004497941) (lf 936849887495585812) (lf 29139004497941) (lf 29139004497941)) (lf 15503843527) (lf 3522841) (lf 981870486714220572)) (node (lf 12819095707) (lf 1826967) (lf 3539297) (lf 139646433034292)) (node (lf 1417261) (lf 1062975421309026468) (lf 9060384808) (lf 15435874388))) (node (node (node (lf 11611021453) (lf 108864000294982) (lf 11611021453) (lf 11611021453)) (lf 69823350956087) (lf 1908921) (lf 864785690750451736)) (node (node (lf 12282224791) (lf 909828290536620064) (lf 12282224791) (lf 12282224791)) (lf 14027415693) (lf 3424553) (lf 426024)) (node (lf 2885984291) (lf 999920078253801626) (lf 3187075) (lf 15704342580)) (node (lf 3288719403) (lf 1044962122311188646) (lf 9060286516) (lf 128658162139236))))) (node (node (node (node (node (lf 155653) (lf 101165002874900) (lf 155653) (lf 155653)) (lf 11879702699) (lf 57731273269289) (lf 126452897726516)) (node (node (lf 1187979) (lf 130854232850542) (lf 1187979) (lf 1187979)) (lf 12819292335) (lf 1007725) (lf 1053936877918584856)) (node (node (lf 10404098780955983101962) (lf 936849888569327652) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1062970472298791108) (lf 3522861) (lf 12885426216)) (node (lf 15235063971) (lf 6241869909) (lf 3441021) (lf 12214403126))) (node (node (node (lf 1335443) (lf 792714907404861460) (lf 1335443) (lf 1335443)) (lf 105564995961004) (lf 1071986469458493610) (lf 981890277923356683)) (node (node (lf 2214731789) (lf 6272613637970259607564) (lf 2214731789) (lf 2214731789)) (lf 1153027620231119024) (lf 140203773386943) (lf 1026940568519524376)) (node (node (lf 10478164982626875817996) (lf 909828291610361904) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 13893198023) (lf 3211591) (lf 8412535047308448284716)) (node (lf 125355869642884) (lf 17114587343) (lf 9328721944) (lf 12885491776))) (node (node (node (lf 1105927) (lf 855771899257929760) (lf 1105927) (lf 1105927)) (lf 11437512784544503578662) (lf 1144045712696983758) (lf 14630871130)) (node (node (lf 1543675923) (lf 828750302298767380) (lf 1543675923) (lf 1543675923)) (lf 1613893) (lf 3293453) (lf 774704901304713244)) (node (lf 6375612447) (lf 14698569923) (lf 3359067) (lf 9371972904725949218860)) (node (lf 1333122667058085924) (lf 59930162274341) (lf 981870486713761803) (lf 15435874376))) (node (node (node (lf 1155211) (lf 909818393321357350) (lf 1155211) (lf 1155211)) (lf 12886417590) (lf 1859763) (lf 17046683659)) (node (node (lf 85771907383428) (lf 8191048005539336503318) (lf 85771907383428) (lf 85771907383428)) (lf 57729796874309) (lf 3391773) (lf 10469769244)) (node (lf 53328528777241) (lf 52232909840411) (lf 3457383) (lf 139646433132596)) (node (lf 59926672416805) (lf 57731273252903) (lf 125353386082344) (lf 8634103167064992415834)))) (node (node (node (node (lf 1106053) (lf 720652915320291340) (lf 1106053) (lf 1106053)) (lf 11745452199) (lf 1925227) (lf 100064618414134)) (node (node (lf 1695889) (lf 1044942874817134660) (lf 1695889) (lf 1695889)) (lf 17114325151) (lf 2105581) (lf 426008)) (node (node (lf 10537361555) (lf 828759099599880230) (lf 10537361555) (lf 10537361555)) (lf 5436465227) (lf 3473717) (lf 14630469672)) (node (lf 15235113123) (lf 6241820701) (lf 3359103) (lf 12214501430))) (node (node (node (lf 1409392645) (lf 1044916486538067988) (lf 1409392645) (lf 1409392645)) (lf 1466419) (lf 7315742765) (lf 9328820296)) (node (node (lf 5436088337) (lf 828755799320117260) (lf 5436088337) (lf 5436088337)) (lf 4765294659) (lf 2105599) (lf 786456)) (node (node (lf 88521223397517) (lf 936856486981271620) (lf 88521223397517) (lf 88521223397517)) (lf 16040845519) (lf 3342667) (lf 981879282807144492)) (node (lf 88859811084653856798556166) (lf 12986944728738600452128) (lf 6442647563) (lf 119859653066816))) (node (node (node (lf 1122439) (lf 765702105733611556) (lf 1122439) (lf 1122439)) (lf 101717107957911) (lf 1144045712428351662) (lf 786443)) (node (node (lf 12013707411) (lf 7231862348601457147924) (lf 12013707411) (lf 12013707411)) (lf 15369543813) (lf 3326223) (lf 981870486713958428)) (node (lf 4228112407) (lf 12544308434414017740820) (lf 3539291) (lf 139649520484396)) (node (lf 11745468587) (lf 107598678076771388835266596) (lf 10469212171) (lf 1035947767908483156))) (node (node (node (lf 1155085) (lf 792727002032767018) (lf 1155085) (lf 1155085)) (lf 12013887643) (lf 958549) (lf 1035913683047514136)) (node (node (lf 10470203524) (lf 8191210135125922136086) (lf 10470203524) (lf 10470203524)) (lf 14698537163) (lf 3522845) (lf 94563637493800)) (node (lf 106113677893777) (lf 104576584816600607743361050) (lf 3506539) (lf 125351037239348)) (node (lf 11068532859376786292772) (lf 131407277777095) (lf 1138728) (lf 9371999951612480929882)))) (node (node (node (node (lf 1597573) (lf 792710509358350348) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 109412288167125515646877738) (lf 981884783385329718)) (node (node (lf 1302663) (lf 1071965572093034566) (lf 1302663) (lf 1302663)) (lf 175926223028272) (lf 2089087) (lf 1144014369366392856)) (node (node (lf 14698111123) (lf 909828290939273254) (lf 14698111123) (lf 14698111123)) (lf 5302214727) (lf 3424567) (lf 17046683688)) (node (lf 55528894308389) (lf 1826911) (lf 3506559) (lf 8634058111277509328950))) (node (node (node (lf 10000343173) (lf 1044917586049695766) (lf 10000343173) (lf 10000343173)) (lf 12282388627) (lf 15906726061) (lf 126453166161992)) (node (node (lf 11879456909) (lf 936849886958714892) (lf 11879456909) (lf 11879456909)) (lf 13624713411) (lf 3350935) (lf 15704342552)) (node (lf 121506840682645) (lf 1513262256791076880) (lf 3260753) (lf 1053936877918912556)) (node (lf 1035923583015338118) (lf 15504023779) (lf 139646432641035) (lf 126456722931776))) (node (node (node (lf 79174032212100) (lf 936838891574001700) (lf 79174032212100) (lf 79174032212100)) (lf 105015642841239) (lf 1007715) (lf 1035953267949748324)) (node (node (lf 14161240211) (lf 828755799856988180) (lf 14161240211) (lf 14161240211)) (lf 12027736546106405347334) (lf 3408153) (lf 8486367050803601473564)) (node (lf 10805829783) (lf 1728711) (lf 3408225) (lf 12885426228)) (node (lf 15772016811) (lf 128108474179749) (lf 9060122664) (lf 786516))) (node (node (node (lf 9887652997286160605194) (lf 936845488643768368) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 11946770586) (lf 7986798647) (lf 125351036780568)) (node (node (lf 10256524826167014998022) (lf 828752502127362080) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 15772377291) (lf 3211559) (lf 100059182432296)) (node (lf 105563922088080) (lf 122610245001371) (lf 3359091) (lf 15301640244)) (node (lf 1062946280693907596) (lf 127008828350631) (lf 11543085067) (lf 15704342624)))) (node (node (node (node (lf 1597575) (lf 693635715602530324) (lf 1597575) (lf 1597575)) (lf 35737416605737) (lf 131407411765419) (lf 12214919222)) (node (node (lf 1695903) (lf 6272559594774731063308) (lf 1695903) (lf 1695903)) (lf 106115691389105) (lf 14093884496544902398014) (lf 589848)) (node (node (lf 18143888236557) (lf 1071957877524906022) (lf 18143888236557) (lf 18143888236557)) (lf 14027448523) (lf 3440961) (lf 94564442865708)) (node (lf 94569074278532) (lf 14967070927) (lf 85771235328024) (lf 8634103147273783115830))) (node (node (node (lf 11074117765) (lf 101165405634586) (lf 11074117765) (lf 11074117765)) (lf 1387172460461703188) (lf 1957999) (lf 688139)) (node (node (lf 14026940553) (lf 5903651739295679725588) (lf 14026940553) (lf 14026940553)) (lf 14161600707) (lf 3178765) (lf 864776894657396764)) (node (lf 990879889489084556) (lf 6107603027) (lf 3424597) (lf 9371927868729675431980)) (node (lf 26940786663461) (lf 15772475619) (lf 864776894657298443) (lf 1053962166686400584))) (node (node (node (lf 106507) (lf 792724803009511462) (lf 106507) (lf 106507)) (lf 828762948696850582) (lf 811059) (lf 15436144742)) (node (node (lf 46731190542357) (lf 8560172037099036901396) (lf 46731190542357) (lf 46731190542357)) (lf 1035941177349128326) (lf 3277083) (lf 1026906483659014172)) (node (lf 14966579355) (lf 1630359) (lf 3391845) (lf 119852807913524)) (node (lf 26941055131685) (lf 1062977070777794724) (lf 9328820264) (lf 15704342612))) (node (node (node (lf 10537246853) (lf 111063023550538) (lf 10537246853) (lf 10537246853)) (lf 12953575607) (lf 17181769912) (lf 94562832187416)) (node (node (lf 819742003734659206) (lf 936849888300892192) (lf 819742003734659206) (lf 819742003734659206)) (lf 13624713357) (lf 3195179) (lf 139646432870440)) (node (lf 2886000675) (lf 990912328639266970) (lf 3219847) (lf 1144042956669141044)) (node (lf 3288719399) (lf 1071984270166769830) (lf 9328721972) (lf 9371999957110039068772))))) (node (node (node (node (node (lf 286725) (lf 1044925281758674980) (lf 286725) (lf 286725)) (lf 11879702695) (lf 57731139051561) (lf 128652189450292)) (node (node (lf 1187975) (lf 1044939576282251326) (lf 1187975) (lf 1187975)) (lf 12819292319) (lf 1007709) (lf 11543085080)) (node (node (lf 10404368998033136959498) (lf 1044936279626416164) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1062970472298791052) (lf 3375413) (lf 589864)) (node (lf 11476983971) (lf 6241869853) (lf 3473789) (lf 981884780365381686))) (node (node (node (lf 1597587) (lf 101165002981396) (lf 1597587) (lf 1597587)) (lf 864788446912544912) (lf 1062978719843958954) (lf 12885426187)) (node (node (lf 3288473613) (lf 7453205258689818394636) (lf 3288473613) (lf 3288473613)) (lf 1153027620231119008) (lf 140754603065566) (lf 14630469656)) (node (node (lf 10478164980977407000588) (lf 936849889374634032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 14966972619) (lf 3227975) (lf 100067101294636)) (node (lf 30239321546787) (lf 1144036915530023070) (lf 5637341195) (lf 981890277923520576))) (node (node (node (lf 188423) (lf 891800696276959264) (lf 188423) (lf 188423)) (lf 11437512780695877238806) (lf 1144045712696983726) (lf 1144034161180262490)) (node (node (lf 1812127763) (lf 7453205263087864905748) (lf 1812127763) (lf 1812127763)) (lf 55531042054213) (lf 3326221) (lf 774704903452196892)) (node (lf 2080595991) (lf 14698569875) (lf 3391835) (lf 126455380754476)) (node (lf 1333122667527872548) (lf 107598678076773038304280644) (lf 85768349646859) (lf 15704342600))) (node (node (node (lf 1269899) (lf 936839991085629478) (lf 1269899) (lf 1269899)) (lf 12819259563) (lf 1728691) (lf 774704900767711256)) (node (node (lf 10470203538) (lf 828753600967917590) (lf 10470203538) (lf 10470203538)) (lf 1663051) (lf 3440925) (lf 125354795368476)) (node (lf 53330676293661) (lf 104576584825608357357961290) (lf 3359083) (lf 1053962166686400564)) (node (lf 59926672416781) (lf 61029808136231) (lf 126452897726504) (lf 125358956118106)))) (node (node (node (node (lf 1138821) (lf 738667313829806092) (lf 1138821) (lf 1138821)) (lf 12819226795) (lf 61030076801099) (lf 100064886849590)) (node (node (lf 1302667) (lf 909835985507401798) (lf 1302667) (lf 1302667)) (lf 9371810785588483047582) (lf 2105565) (lf 981884780365135896)) (node (node (lf 120407060603027) (lf 855785095410728998) (lf 120407060603027) (lf 120407060603027)) (lf 5436465223) (lf 3506485) (lf 125351037239336)) (node (lf 1351717) (lf 1810651) (lf 3383707) (lf 1144014369366638646))) (node (node (node (lf 2483134469) (lf 747680010642702358) (lf 2483134469) (lf 2483134469)) (lf 3691421747) (lf 7315693613) (lf 9060483144)) (node (node (lf 5436219409) (lf 7453250294686092181516) (lf 5436219409) (lf 5436219409)) (lf 5033730115) (lf 17249067201) (lf 1053967664244621336)) (node (node (lf 121506840682651) (lf 936857586492899398) (lf 121506840682651) (lf 121506840682651)) (lf 1712209) (lf 3178833) (lf 11543314476)) (node (lf 100617059360931) (lf 1585320401323032608) (lf 1105944) (lf 1035933474257371200))) (node (node (node (lf 1237127) (lf 792723703497883684) (lf 1237127) (lf 1237127)) (lf 105015777091751) (lf 9372022478413690945710) (lf 1138784)) (node (node (lf 14161191059) (lf 7674584206371291693076) (lf 14161191059) (lf 14161191059)) (lf 125357547602052) (lf 3162391) (lf 1026906483658752028)) (node (lf 6375596055) (lf 102762974726246480931749908) (lf 3162463) (lf 1026920777309929524)) (node (lf 11611234467) (lf 107598678076773038304034852) (lf 10470121500) (lf 1053962166686400596))) (node (node (node (lf 80999653353768227677749252) (lf 891806193835098154) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 12752142506) (lf 958517) (lf 10469212184)) (node (node (lf 1237015) (lf 6272613645666841002010) (lf 1237015) (lf 1237015)) (lf 15772278987) (lf 3178785) (lf 94564442800168)) (node (lf 88521290514576) (lf 122610379350171) (lf 3539307) (lf 786484)) (node (lf 11068532857727317475340) (lf 131407277777063) (lf 981879282806915083) (lf 139652607492186)))) (node (node (node (node (lf 1138823) (lf 101164466110476) (lf 1138823) (lf 1138823)) (lf 16040583343) (lf 109412288176132714901618730) (lf 981884780365135883)) (node (node (lf 1433735) (lf 1044949471886901328) (lf 1433735) (lf 1433735)) (lf 175926223028256) (lf 69826438225983) (lf 1035933474257109016)) (node (node (lf 8043492070650799079562) (lf 936849888703545382) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 6375989323) (lf 3350935) (lf 819749693805723692)) (node (lf 55528894341157) (lf 69825498701915) (lf 3539327) (lf 119858981978166))) (node (node (node (lf 11074084997) (lf 720660611901685786) (lf 11074084997) (lf 11074084997)) (lf 1466531) (lf 1941733) (lf 1138760)) (node (node (lf 14026940557) (lf 7453340366678639755276) (lf 14026940557) (lf 14026940557)) (lf 14161584323) (lf 3449251) (lf 17046683672)) (node (lf 121506840682637) (lf 12396644407632502259728) (lf 3342673) (lf 11543412780)) (node (lf 1035927981061849222) (lf 15772459235) (lf 774704907143184412) (lf 128655746220096))) (node (node (node (lf 9195012228) (lf 1044925282631090212) (lf 9195012228) (lf 9195012228)) (lf 100617327796375) (lf 1007699) (lf 15301640203)) (node (node (lf 7748434236364146507923) (lf 882806691967041556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12027736546106338197510) (lf 3424537) (lf 105563585773596)) (node (lf 12819112095) (lf 1728663) (lf 3490145) (lf 119852807815220)) (node (lf 15771984035) (lf 1062977070778040516) (lf 9328558120) (lf 1053967664244621396))) (node (node (node (lf 95118293082253) (lf 1044931879700856880) (lf 95118293082253) (lf 95118293082253)) (lf 104465551409306) (lf 2105577) (lf 327704)) (node (node (lf 10256632915856606773254) (lf 828753601639006240) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8634058124478159274122) (lf 3227943) (lf 119852807651368)) (node (lf 105563922071696) (lf 999920078253867210) (lf 3252619) (lf 1144039658134208564)) (node (lf 1062944631225090188) (lf 1071984270166999238) (lf 100064618266676) (lf 17046683744)))) (node (node (node (node (lf 1204363) (lf 720657313366802452) (lf 1204363) (lf 1204363)) (lf 106114751783085) (lf 129207851638955) (lf 12214255627)) (node (node (lf 1695919) (lf 6272586616372495335436) (lf 1695919) (lf 1695919)) (lf 106115691389089) (lf 14093884496544365527102) (lf 119852807913496)) (node (node (lf 15944730714125) (lf 909828291207708714) (lf 15944730714125) (lf 15944730714125)) (lf 14027448519) (lf 3506497) (lf 11543150636)) (node (lf 125355869642914) (lf 17114587355) (lf 9328459800) (lf 125356540198966))) (node (node (node (lf 11074183301) (lf 909811796251590682) (lf 11074183301) (lf 11074183301)) (lf 11363716796102272647188) (lf 69826438324327) (lf 139646433132555)) (node (node (lf 11879587985) (lf 6272586620770541846548) (lf 11879587985) (lf 11879587985)) (lf 15235342531) (lf 3195149) (lf 85768349745180)) (node (lf 990878240020267148) (lf 1794259) (lf 3473749) (lf 1026915279752134700)) (node (lf 57727112241189) (lf 15504007363) (lf 864776899690758172) (lf 14630469704))) (node (node (node (lf 221195) (lf 101166210940966) (lf 221195) (lf 221195)) (lf 855785096552431766) (lf 679987) (lf 15435874315)) (node (node (lf 46732801155093) (lf 8560181044298291658772) (lf 46732801155093) (lf 46732801155093)) (lf 44535120453701) (lf 3293467) (lf 10469670940)) (node (lf 14966841503) (lf 14967005335) (lf 3424613) (lf 125351037141044)) (node (lf 26941055131661) (lf 1892455) (lf 119852807553035) (lf 17046683732))) (node (node (node (lf 11610988677) (lf 114361558433872) (lf 11610988677) (lf 11610988677)) (lf 12953575599) (lf 1040507) (lf 94563637493784)) (node (node (lf 18143619768341) (lf 8781695102167609573408) (lf 18143619768341) (lf 18143619768341)) (lf 15906463885) (lf 3309867) (lf 1026920777309929512)) (node (lf 11208532131) (lf 999919527894007962) (lf 3375485) (lf 17046683700)) (node (lf 4228259887) (lf 1071983720075411622) (lf 5637570571) (lf 139653278580836))))) (node (node (node (node (node (lf 286739) (lf 666609719791747084) (lf 286739) (lf 286739)) (lf 12819243183) (lf 15638257893) (lf 425995)) (node (node (lf 1302673) (lf 891820487486259268) (lf 1302673) (lf 1302673)) (lf 17114325175) (lf 893021) (lf 119852807651352)) (node (node (lf 10671595675) (lf 8560172045895129923620) (lf 10671595675) (lf 10671595675)) (lf 1062970471896088716) (lf 3391797) (lf 125351037141032)) (node (lf 12013854883) (lf 6510321749) (lf 3506557) (lf 1035927976699134006))) (node (node (node (lf 1597603) (lf 855765302188163092) (lf 1597603) (lf 1597603)) (lf 105564995960976) (lf 1941613) (lf 1144019866924613643)) (node (node (lf 5435957261) (lf 828753600296828940) (lf 5435957261) (lf 5435957261)) (lf 1153027620231053472) (lf 140754603065534) (lf 1144034160575987736)) (node (node (lf 10478164982626875768844) (lf 1044936280431722544) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 16040714443) (lf 3162443) (lf 105564659515436)) (node (lf 56628540153895) (lf 53332689952801) (lf 9328820248) (lf 1035933474257272896))) (node (node (node (lf 319495) (lf 1044923083607834656) (lf 319495) (lf 319495)) (lf 105015777091763) (lf 1076488969238724782) (lf 1144034160575987723)) (node (node (lf 10134659219) (lf 8560009907512451268628) (lf 10134659219) (lf 10134659219)) (lf 55531042021381) (lf 3162383) (lf 8412490002516081475612)) (node (lf 4228112411) (lf 12544308438262509879364) (lf 3440987) (lf 128654404042796)) (node (lf 1400875) (lf 107598678076773038304280612) (lf 85771235885084) (lf 17046683720))) (node (node (node (lf 1400971) (lf 1044926382142717990) (lf 1400971) (lf 1400971)) (lf 12819259547) (lf 15168323762) (lf 85767544340504)) (node (node (lf 10000416900) (lf 8560036930209727168534) (lf 10000416900) (lf 10000416900)) (lf 12175256455500754599946) (lf 3473693) (lf 126454307012636)) (node (lf 53330676293657) (lf 104576584825608357357961242) (lf 3441003) (lf 14630469684)) (node (lf 59926403915789) (lf 108203214782563297027211302) (lf 126453166161960) (lf 126458467762266)))) (node (node (node (node (lf 1204357) (lf 747674513084563468) (lf 1204357) (lf 1204357)) (lf 16040452267) (lf 61030076604459) (lf 100064618512438)) (node (node (lf 1433739) (lf 936857583271673926) (lf 1433739) (lf 1433739)) (lf 1581121) (lf 1941725) (lf 1053942375476805656)) (node (node (lf 14698127515) (lf 882806693175001126) (lf 14698127515) (lf 14698127515)) (lf 6376005711) (lf 3522869) (lf 786472)) (node (lf 29140078370853) (lf 14832853149) (lf 3408255) (lf 8412697182392592056374))) (node (node (node (lf 4630618117) (lf 101165137199126) (lf 4630618117) (lf 4630618117)) (lf 1499315) (lf 15906726117) (lf 125353386082376)) (node (node (lf 9731940489) (lf 7453277316283856453644) (lf 9731940489) (lf 9731940489)) (lf 5033746499) (lf 2105537) (lf 15301640216)) (node (node (lf 86322065875085) (lf 999913478834339920) (lf 86322065875085) (lf 86322065875085)) (lf 12396644407632502259728) (lf 3211601) (lf 981879282807242796)) (node (lf 127005875298467) (lf 7181475939) (lf 196619) (lf 12885688384))) (node (node (node (lf 1368199) (lf 101166076723236) (lf 1368199) (lf 1368199)) (lf 105015777091735) (lf 974931) (lf 139646433230859)) (node (node (lf 12013723795) (lf 8560027921910960783380) (lf 12013723795) (lf 12013723795)) (lf 1630279) (lf 3211543) (lf 10469408796)) (node (lf 6375858207) (lf 12544308438262509764628) (lf 3244383) (lf 1053942375476805684)) (node (lf 129204227498147) (lf 128108474425541) (lf 1144000075715018763) (lf 14630469716))) (node (node (node (lf 9887580933094851559428) (lf 101166882029616) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 12752142490) (lf 8523800679) (lf 94560953106456)) (node (node (lf 30238247673875) (lf 828753601236353050) (lf 30238247673875) (lf 30238247673875)) (lf 14698504387) (lf 3277089) (lf 11543085096)) (node (lf 105563922088092) (lf 121510733373595) (lf 3285391) (lf 139646433230900)) (node (lf 792728653582860428) (lf 131407143526599) (lf 94564442800139) (lf 15301640288)))) (node (node (node (node (lf 1204359) (lf 891789701160681484) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 130307900137643) (lf 100062001020939)) (node (node (lf 1695879) (lf 1044957168468295774) (lf 1695879) (lf 1695879)) (lf 1441187619047604256) (lf 14093884496544902529118) (lf 12885426200)) (node (node (lf 1286173) (lf 999900283486847014) (lf 1286173) (lf 1286173)) (lf 6375989319) (lf 3375425) (lf 94563637559340)) (node (lf 125905692565667) (lf 12913153249393756454942) (lf 9060286475) (lf 1035927976699232310))) (node (node (node (lf 13221568645) (lf 747682209665957914) (lf 13221568645) (lf 13221568645)) (lf 1466515) (lf 15906676909) (lf 119852807913483)) (node (node (lf 10805715081) (lf 8191264172823892541452) (lf 10805715081) (lf 10805715081)) (lf 15235326147) (lf 3514795) (lf 774704900767809564)) (node (lf 720662262378037388) (lf 14027440272) (lf 3375445) (lf 8634058105779951190060)) (node (lf 1035927981531652230) (lf 15369789635) (lf 85765396856843) (lf 119852807913544))) (node (node (node (lf 9664798854) (lf 1071946880395362340) (lf 9664798854) (lf 9664798854)) (lf 855785096552530086) (lf 1007667) (lf 15301959780)) (node (node (lf 1220629) (lf 891813891221798932) (lf 1220629) (lf 1220629)) (lf 15503777987) (lf 3490073) (lf 10469572636)) (node (lf 14966595743) (lf 1827015) (lf 3514795) (lf 589876)) (node (lf 8633859947400709554314) (lf 1062977070778040484) (lf 9060286504) (lf 15301640276))) (node (node (node (lf 10537279629) (lf 107764488667204) (lf 10537279629) (lf 10537279629)) (lf 1564735) (lf 2105529) (lf 94561490010136)) (node (node (lf 12282159251) (lf 828755800662294560) (lf 12282159251) (lf 12282159251)) (lf 14027415749) (lf 3408169) (lf 6442876968)) (node (lf 2617548835) (lf 999920078253867162) (lf 3449251) (lf 15435874356)) (node (lf 1062946280693858444) (lf 1071984270166999206) (lf 105557411659787) (lf 126459138850916)))) (node (node (node (node (lf 1335435) (lf 738671711876317204) (lf 1335435) (lf 1335435)) (lf 106114751766673) (lf 1071986469458690250) (lf 105562176553024)) (node (node (lf 7600842271574581133446) (lf 828747003226963980) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 141300197744817) (lf 141304358887647) (lf 125351037141016)) (node (node (lf 18143888187405) (lf 936849888971980842) (lf 18143888187405) (lf 18143888187405)) (lf 14966989007) (lf 3522881) (lf 1144008871808237612)) (node (lf 125355399856260) (lf 14967070879) (lf 9328558104) (lf 128655075131446))) (node (node (node (lf 13221666949) (lf 792721504474628128) (lf 13221666949) (lf 13221666949)) (lf 1387172460461588500) (lf 69826438291503) (lf 119853210615819)) (node (node (lf 14027071633) (lf 6272613642368306118676) (lf 14027071633) (lf 14027071633)) (lf 14161633475) (lf 3244301) (lf 1026906483658653724)) (node (lf 990879889489035404) (lf 1728707) (lf 3490133) (lf 11543511084)) (node (lf 57727649128487) (lf 15504007331) (lf 85767544340491) (lf 786504))) (node (node (node (lf 352267) (lf 882796795557085222) (lf 352267) (lf 352267)) (lf 855784546461073558) (lf 111830139851395718072385586) (lf 15436177510)) (node (node (lf 46732801187861) (lf 8560226080294565445652) (lf 46732801187861) (lf 46732801187861)) (lf 57729259987013) (lf 3326235) (lf 119857237147676)) (node (lf 1318945) (lf 122059885166742) (lf 3457381) (lf 128649974677556)) (node (lf 24741897609229) (lf 61029942616135) (lf 119856096297000) (lf 1053962166686449754))) (node (node (node (lf 11611119757) (lf 122058139828318) (lf 11611119757) (lf 11611119757)) (lf 17114341567) (lf 1007723) (lf 981879282806915096)) (node (node (lf 153933775577108) (lf 828753601907441700) (lf 153933775577108) (lf 153933775577108)) (lf 14027366541) (lf 3440941) (lf 12214255656)) (node (lf 11476967587) (lf 1810525) (lf 3391869) (lf 105565330604086)) (node (lf 7449485359) (lf 1908841) (lf 9328820276) (lf 139653681234026))))))
set_option maxRecDepth 524288 in
private def p15206 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe541b3452b80d2019429549b5936a12c24e6c9cd068d27de10581850365079e23685070a4e079c11f458b88fa10ac21e858a93eb119c0c5827293e715142a983a893e30294054880a93df11bc24c49ed817a055404f49eb817a055c04f49e9875e0f2a252c32909490af61ab82bd094a0fbc16d44c383ba130a4f3c03d01cd130e03684c303912796044817293c715542c149e180ce083404f49d3808200a20bcc17903be0722191c32313a508a62088277038e09b2111c2290112088a4efc9590a35277613d89db845e09b24ecc39100fe04fa4ebc3a90aaa164a075c4af09210396075800f01c92756106828c93a70ae416d49d1847a116c1e549cf845a143c11c49cd8a7e160a4e5c39507020ea24e4c38d00fe271e087813c938b15cc2b2841293870e4c1bb49c1876a107a4dfc38d05e60dd24dec38f021e0dda4ddc3b9005126e61ca8368936f017403088e10676151c4dac53b069126ce1dc83b7005123c61c488f09363043c4d7c33d06ed23861c188e0824b037c09245038a0607b24d6c277052926ae0e8826c935305fc0eb49a780c2017c47148f180ba016c475c1650245238e1d7841291c30cec1b5414f80c602c404f414b801e066a0a4c38d06f5051e0a381450291051e0a388e1029a23c20a3c14b028e053c47141498292051c475431f82ae02fc18f44cd899a12ea4d2c3bb083d0dc621c830681a70dc40694449877611222c6c42f0b19268e23b849093430fbc23342bb857a0aec233499f863a0b6a4cec0b900ad266e060822681030c3c04049998a2a0cd24cbc431084926561da83d492eb08bc139496d889611241dd8424928b0aac1684933856e0b322c3c32b0b0d16361da84248b0f128c2c34589804e067a2c3c215089516160c0819a8b030ca415882da8aff10cc0f8457b886607ca2bcc4890a3e0a5215bc2b7056a119a250c21509420a322bbc0b70ae300cc2a6449b88fa126a2a8c30f0aa115be05e894481e30504078456988fa25b220ac47f0829104e23f8412882311fc208436989020da21b2c48106c90f2623483c8879711a41e5410380ba040a0d4c047035101c602d8070820b0174082406d80b601b2174c06105d10b4602482d085ab012416a42d380920b4a07ac04501e90b9e03082e680df016c037407380b601ca11ec46d047908ee236823a847f11b411f434b88d60d2a1a7c46b069d0d36235834c869311ac1a4423988da08e224bc47d092d0dae240836a86cf12041b3455d890224ca1a3c46b068d126623e8498893b11f424e43c588d20f121e3c469078d144e2bb851289ab15dc26a45578aee1572293c5810afd138e2c084e2810315e404045218af2149a28fc5210a3d143e290850e8a07148428144eb8a4213aa26cc52109b115562ab85548a93155c2a4453f8aae14fa274c55709d115962b885688ac715c42b1455f8ae2157a22fc58d08bd14d62c685648a2b145429a44ef8ade13ba004c57b001112262c484888b07161c244457f8afe12222b9c585091112c62c1848888bf15cc22f4009896200224abc06712ad255603389548363013c0d841b9809e06e20dac04f036906ce02781b2836f013c0db41d780ce075a16dc05105b503ee02680fa80af012c02b40d380ca034a08ac0650229054e0a9804d12e914062b88500806300c4057854c93270e94295c33d06f5014e28a852a806b00d402940f1818603f40784991841e113218fc31f013d14a62bd852885eb01a417a498f8116089a263c3a71281020626380808aa30e9c19a44fd8aa213f24c6c09d066d262e0bf81f28997132c040498982fe066a4a0c081066a250426341c980be072227cc21b053112d625a84f8930f02f411349858a6a145426244c389fa154426144b3896614d24c1c58f0a8b16042a245398b0214e24c0c321089125fe190809e926b05f40cd457581161122292c03500a913d62ba84f481e7011407944fb817e05ca25ec57b097912e622f8489126a15ca24dc4b9093513ce279857b09f505ee023817a8997131c2bc84ba8967020425984ca8993132404041ab8aea14920bdc17b035525f635886b5087a1aca268c57509a113362bc84cc92f7064c38e4979809e09340d844db8ade136a4bbc21104b525d606380fa8347046c2da419d833a00440d1458b88de126425cc58b097215f62be8488830f061c0c4846682d70e440b5497380ee0c22283c5810a0d12de2aa84b712e3147414a496f830600a24b6c471093525ae0b3829492d3145c288c58d0a21259e29c85810aa5259623e849a8a13142414a84b5896a146a4a3c23b0912251c284453b8aee14ea2a1c5430b1a13824b1c0ff09af12dc26b49618a6e257e2c6854292bb09bc138823503ad256e27289598aee14224abc18b041e075a0b5c16b00ee04ea4aac20b03ad254e255847a830306040bf827292a309bc139806702fe08340eb4053809602e4029405580960152070c0cb01c1253e034832305720bd24a6c4ad092105b6045809b02d9252e048809700510f3623483cd129312242ae89478aee160a0c1c1810306119a2a6c04b00a505d62bc854c82df05d4043816e928b089c04c8170928702f411249418af214b249fc209089524f618f8337010e0e9249dc15702d924e621c89378722124249ac58d0af9156e2c0855a92670e041b349318b1a162a069c0d30229) (q (ReplayFast.packedGroup 6 0x28e625584a8946f009400980e6946b08b411e4a2f81ba08ea00dc01b145d238e21488e29467117411c4a3188e209e424c4a2f812e0bd2160c2c105e9062e0c5817f07ad28b605f8336945314242e04a27864e1a7c17a4a23880e0ecc1fa4a2182ca049a199c4070665287e115826e941b10f43e149ed887a1fc24f4c43d0fb1278e15f802506be1a7c11780fa938b10f43bb49c186760d924dcc029046e26de1a0846681ab03dc1a080d49363004c0cf49a7813205ca20ac3b1087a10524abc04106112556165819907b122a64ac85c0911f0b2c18448898406089a443c0df108b0d3c41aca07047d1b3623486cc90630594090480b88521f5a366c47f08521b32404c45d04751b361d789c4800707f4001406d815201b2363c46304dd01c601680708d7f029c0374207840e27b235cc3811371154605585508c530e3c31445e38616178a1b9c15b06e5136e0ad84da898700ac26140178722005a35bc42913d1196e13c85688ca30e3c4d84631870626da078c04501e118be21789c08ba70fa42e940d382b6034a20cc41912ad18b625584a68a07140c3034629821e0de230dc10f06ee1194139456d82fa06c2281c4350caa109c02d805f087210c433085f3134e0654281856c8c3308bc12b460f840a06da305c023001e067a301c46307f117e61da842f07ad17a6232825a8bcb0cac0ae84a307490efe1df80288bc70ab4173410387d6040a2ecc18512a9175e05b805686e70c941b983a4888b11142eb86c303261b1a2ebc18f03221b32222c6b70d7e065435c44438886027422245d388c2061c10281b28b5b08b425c45a1872204fa036c11f00d9165e1c1833b068d148e4f183ac89b70dcc08a414180b6018445440f38282030c079406d83c201b2261c11f014601ba259c87910ee0b7443e41198232221c44782e31121046608c888b05ba225208cc2e1023101c60f0807086670ecc1ea41a989660cca0bbc479105501460bb81a8809b0144026846106bd0b1e287823e840311941af4179840205e20bdc20102f5069608784c0823b0e0c506411985be2222077c3b307ad012e316886680870bcc20f4017887201fc184400b8016202c08e88348017047c08c88088013130c004801708f2010c26d8095010a013c025801b00160b7442e8877059a17a41e982271441010e0498009010a05cc00b84790096168442040178012130c2d68093010a05cc028804b002e002c07381a5008603bc07e882b05c220a20d2c0170016039c049808502e6168431481a50bf109761c383a8834b037451140ef80a20134025883305c220c2021c0510096211c1708844801316b4027804d0ba611e4004827b04b900262e9860f0036002c2618619059a11e400485d70096176432885e2801318642f283dd0c36006c00582cd00a201340258043034a20bc43b887901de0c3415582dd05a6165c314862f0a460b1c00445e58036002c166805100961794301860b034e21dc43c82dd0c61182e025860b0ca30b1443b45e58bca176230cc6190bd1183e2e98479009e012c42e45d38ba617d61308a148ba7130c02580170016194450f82e10bea174c0738a270bb117d650f804b05c20b74445801b001628a40258a1f05c2013c4338017001617d432d81a701ce289c3074a1f80a2013c025800b003221844488a1f080606f4428819f09fa196a50fc04b00a2005c00585d301ce176406e88288ca319443054853886e1242328c04f0096005c00586290bf2039c06e88210bf2175c025800b0032069c31884fd0c5e067c0c9881e8c7303741a74619880e186c0d3865a8c0718640d386508beb17d40d386028bcb18e40d3860e88930fe422483fa8987130c50f847910a61792515c2790ad221d614988658a3e1652316c1bb10e9187e1c7810f0271168631685a102ce187a2f2c5d700a2013c025801b0016223c44a886505be0f8c44485e5145313f41664a2781ba20aa429c051009e012c005801910a6067c27e888f112a21941f1865a944b0e3c2484a2380962072429c04b1446214c027804b037a2192511c04b1129288642781bb10dd287e025887c8db710dc1ed44fd80a2013c26ec3b307f1136e028804b10f1130e04b8085066d1306117826e865300dc02a41c992960b6a081c32905b5001e04d808b02e500160c381b08007077400281030006001c261400589ba136c27e84c10392001403644c383f2130a34fc33f0582119a334ca1f0d3e19a406e86da8d3f036406f869e943f1a2436680db0eb9048e2a1812293a300cc02a434b858a27441a5845908ba0f2c44d823a93a314f42a0855f0a1e274250ec3af0789286e22784511415280e1408a0293c305544f0436587020e541b24a19887201fc0f94a1784f20a5250ac4af08f5284e2588a1192b208e2507c01f036127f64f183a8917b039c09e430587220c12451c06300ce07cc0f7843713f9226e2af850a8bff08b406c823a8b8308b411d45b981ae04f22d3c067117a169c08d811d117d169e45e806300ce226c08c88a28b3f16e42e0859f01be169a2e0c0db01b217fa2dcc59b0b7203742e04a0d86760d22505c349141308ec503c50f0a812816031801d001a01940738136940712b425448ed844e07ba45ec06300ce019444e88ed023e22f2500c08f0106089a4ffc3b308cd27f6006801f033d27ee19b830493f3) (ReplayFast.packedGroup 6 0x8f455780930202164c032801b05861914164810b020e10d423687df0b1602542318a9507ae184c0c68a6c812b08f4236857d0a6a160c2a48435155e2a94136828d012a26ec0c6879914da08a43c8464588da0e0429385830b1e15243d28381072a27e452f89e90f0e28c43d3404d886a16e42ec818b045e25440808593045e025c00d82c3155e10d411e804d0f961f443228387156a22f23e5c3810f4b29743ee401b955e0e4421a801b156a0f52026c435045e25440808aaf047a11b43d287df0afa14d43e5804d117b0f5453582c311791f2e39782290f951f7e1c387ce8f4b08bc04b8381072a160c0048549156a0d9c19c8a6a8b171cbc3e587a5147e162a2dcc5d90b72062a250c4fd076610d41c88413155e06041eb83d513f6041c1648a97155a05f425083f68c9b093413642d9845e025c27e83b3086a2abc1eb83d505922a9454b8aad02fa0a0c16c45b988da252c557809302021f7c3e68ab114e2296c1ca89f913061932049c4350b7206041648092929711b4117843512a2040455780970f9a1f7c5588a7114b627e40048547156a14ec1ea82c30b2d1f7e3e6823d0b0615243ed87e913f21ffa3a2c27313aa09ba2c9c487156229c452d842b13f20e543a285490b251e661c389f90e711e5e1c087ce8b0b00442c2464d8f3e196c3da45d988ea104a2c2c023151d062e0c584198956104a1aec4ab045e0a1c2ec8a83148618b420c835d08cd062e32487f508da062c3cc87f308fe113c293858f0b0a27841c980090fbe297c0c0864d080e125c23887968b0b10d40c58aaf0b0a16e44a88181059208bc049c093012a0a3454e4585955e062c23687990fe611fc21a844f0a4e163c55384070b0a27b41ec82c9153a09dc4f787f08f33062c3e9894b13c20e4c3fa8799129506061c884350b720b2c4fd81808f331f7c3d7873f0f321c3c10d8a2a8c9b10d44f6864d080e0ccc16581808fbf2a9c19e8a6a8317062c324c4af082516b606e8946881b037411f418b821e10d45578ac50fa61fcc236810f0fbe113c2c185490a4e163c08087e10fea1ebc19d88e103161e642388a31081a16b20c5c0650c922ad439f87f5021e1f7c227857d0a6a08bc5358229067e1fc454b8407035e062c1fb826d042a0b62562c10f1587252c3e94a8d84fe2a32560c28d12b92afe06e811c957b08b44a3468d81ba1a3255dc393095108a62c5843d076208a255cc1670531080e10182a6956f0cec2ae48bd867222f23efc48108fe1f7a4a8caa712a20f5a11ec47f047927e619d89f8956b0ee41db8a9695670e743284181954e10d41ea83d70592060454b4ab18fb610ac39a496d80f600f409e488f872210d403d888e85b30fe41fb894f05b225b2557c391086a004c03d82cb14752ab64c4819b155708d4136494b87061f82026c10b020e043c03283b9076e252c0268a96954f118c1dc8a72953b09bc1388aa7046a2a72547c0e7151d0a4e10d829295530e1c42249e1886a278431449fb80c601a4041809113f52a9e032801515352a960c58a9c95472a541364a9d953a2a5a04bc065003e29ca00dc085012e006c19b830295431dec1ca8764953f120423f8764809b0e940264a9d812a075a547ca8f04de055409c4a9b84de09c40338a94953301940338270952f2a54014810b14e52a5611a823700512a4e0b9813a951b09c40338a8c928f11b44a34a9184fe0a92547c139027a02c40b94a3b94760c1a546c4ad04fe25741388a8b841e129a2ecc22f050e176412f4a8984da10642334a87895a09fc2544a718ffe10ac3a5480990120d9a52dc7e908561ce243ac1c714b5126643a849894a3063c11c45b987aa29441ed444f88561cfa209c435126d0d961c0847f0afa257c2b98565072a1ae41b2810108b2113c209849b038e29c211ec47d09021faa0f6c46d096215cc4ac8501047a07b403585b8950b08bc143826e950708bc143826c94bb120452e4a818a4e29fe28c829894eb059453a81268f9b0e1c1c087cc879b06541e64a7d83c208fa53dc16313f929e63fc842d0e8d273e0ca89ce8243058c0904a778e9210b43fd4a7588da139427589590912115c11d4831871220c2376c19503261bb2475c0d902c223aa2ecc5d904d91dbe3b483810edd29ce139826f041a075a538c27704e129be231826c8e1b063c3864a5394a61ada536c46d139d29ae117846694d325645244275845e09d24b9c39112e5299e06e834894cb0b141a34a6380820b32530c42b0b05164e2c98a5f887a11bc24b4a5d867622f252dc10104e125260ca89488e0f063c3834a5994120d3a4eec22f13ba09ec13085d904ad1bc60c986f094af098412b4a5585862112239c22d08e6117a4ddc3db07ae0b2c4dd46eb83261baa529c89b047d148e0b3852293c30e3452382eb021e186c1bb846108ca254413783d9041a0bec16581d7027601dc00c89e094a3118c4a84a4f845e096a4e6c51f09f122f623589cc80ef01dc45e4a4d8a82136407f4a4b832a292611682388c370e3c30d42c7858e12224e7c9cf091128a613c857891d709e4514429789d6147c0b2827304da040413b88eb052e01ac10b81f2935f04044d74a47868a044c1bb4a4580d607da521c28709512906404834c947f1e1413c87d0947b05440aa8270929311fc1d7842912920f1a18dc31b066d28ee17a831b0611))) (q (ReplayFast.packedGroup 6 0x87e080826715760da203ac1d1076a10cc2128421064e01d410f806900fe0e444aa8a1905e207d44a68a95127e13f41e983370611070e0d381c2843f09b4209829f143101d603a821f03e50b66087837a85130654375427d8a1e28ca12ec2d90af908f61448a8b04d9080e23383bd077d07b64b1850c82732614197401b88c60fd200cc01900361fbc00c87f3003204e439f87e10eda1f4c0ca838308d211fc21485730abe1adc16287be82d701ec2d041398032043c1c78ab30a56194419e83a107360e7c4c9822b00120b9409c84af092205ac17e809f027a09f406b8271038e238c2b3895904761db209cc651067a043c1d08237045e2acc1c7839f0a562b0404481730271057e4f687f48033006c00c81ed13ba057c10187fb0ee21e6c356847d045a08f43f180950fa908f64ee879b0ee208b4257855d021e0e3c19e849106f60bf409e87d501ae0e1c4a3420382be006c0f689dd095e157410185ad0ee611fc23684b10a7608f43eb8abf0d5d08f63c786a309421f22101c01b03da12bc2ae847f02be043c1c7833d074212441bd822b05fa04f406b8773128e0e1c3eb415f83da2774257801904ba08f41ae815f040615743e6846913ba12c44ac853b0aae0f2c55f859287971e245258732840708341d7842908d215f4258895f0a76080c1ca83cb06762afc4fc8101081a1a421e5c469085212c44ac878b14961cd2101c95904060f2c0ca87210cfe126e1168a2e87972564508823f045a1a32101c72f0a921e120afc35d0032097411e846903da2774257852307961d9455086050e9e1574238849b04ee1d7c2be895f13f204044fe827112ba057c10143cb875e10a41ae801904ba08f423481ed13ba15f42b9895f0abe0f2c1ca8761067627e40808751081b149c2c784710ad212e413b8a1e87971c643ad83cb03221bd21e5c3af08520f2c162875486bb006412e823d08d2006c0f689dd06ba103453b87eb0e921e841c089ce881b10a423485350962256429d840d093a08b45088365832a0d9224ec693157e1e32206c73b0d4e1f440ca840c86bb1dec3b4876f08521d8c52e82c50eb109760f684af0032043c1c7852b0ca20cf4248839307360e7c1bd83a1084e0024172822b02d60bf404f813d027609f406b815f04e2071c12e847d06ba08ec4a3850b070e159447187da86bb12741c3876084bb0d7411d850d0aaa09743ee435d8ef60d743b1455d884e24da2abc79314961cda2a4c19514d114d61c383810fa112763bc88e30ad615541d44419872610464eb896486cb1bc438f41eb832a086c0f541ed8032155c11e801b0aba07b43fe87b10fca0e541c087730d5e11b42dc41ed8032155c00d855d093a08f429a8395070211a42c181ed0b721aca0f6c0190aae08f41c8801b0aba127429a8583072a0e0423486450ce20ebc1ca838108d2006c2ae84190a4e0d9420885490b1e103c4fc865b02021614115822f03da1d42338c5b90d0919161ca838108d21a842dcc16713f9160e1c084690d2e1d4c258853b157e1ea229ac7390ece06543528469041a160c3e7449d88d208f43f6874b0ffe0e042b9855f0efa065435b87dd058a1f1a208c3950702149c2be858f12be14d424e89f9082209dc43a458b870e160e06e82c68abb29e421584290e8107b60ca81ec8aaf0e3c08780190a56194419e839f0292002417783a1045e2a5403d8ac113ca04ea1d0c9f514e50d761c386cc8033006c255835d126e109c00c8a8d150e040408783930aae0e843ce87e50d5e06043eb43a1841a0e842c5855d0e7216e439a455d832a11b42c184b10a7e15242ae87cf0d4a0b1431c45ad870e0e043e4458b8b5a162c33d872b0e52037455b861392c204722d6c38707021eda2c5c19508da162c2408583096215242aec55d08ba28422c5c6990f021eec3db822d08fe16b22abc7730eae1d9c2dc87608a470e1c1c0875a83af06443384019895624dc213835d0036184c236864500320e8429181d70fca162c357452388da12ac39c858b0d09075e1d081d7041b0e1c3cb41d7832a11b425889590aae29243cf86910f06252435b82e30a45006625589370722043c00c84650456075c0a4827105fa09dc09d813d02be035c10682948c8b184c23684ab126e109c1ae801b0f621ed4393877f08fe065411682390a1e12241c387a88c2712ac49b842700362acc54f87530ee61a2c3b384690b17059c1c0852713fa14642c545d989b215622dcc2c50b7108d605b813e83af08d413281d68743120423f87e8851725ac106c9df0475025e255862d00ef0cac254401987220e8404b8a7304e609bc0088019004608341458077013d0e861d082eb06f116162c28a728b73062c55b45938d06292c347458b872626b425444a181ba2af20ebc62d041e075a09cc139027600e40734005842600120c0c22d0129006e00d810f0826002423a8180883311fc530401b8832006a1a3c167139a1222026c33f08cd006e2ec804d0eda01343b08435072227ec00d82c3009a1d9c1c3833b068e14dc4af84a113f200240808180894329c452e42d992be0d9a026c649009908a6008802301cd062e2a3853b0b2d025606e8a090239013620c804c8127098c4a9404d8bb201340878009030101362ec804d05b21282026c5b90bb2062c0268aaf012604042c98065047a006c16186450fda) (q (ReplayFast.packedGroup 6 0x119a053c23104b1029605280a70d8a037436140a781b2036c38b40a58cfa199406f867681470e3c084409380260b6a048c9850661023615982cc810b220442e81bd109d01a6139815904d9018e0428880809706f442b401f803e059c0b186ba803f1c040b086bc803b0e94005809e802b012c00e8015109a007602581c1037a216a00ac1bf1091004600880270599003635b865a80170244046806900ca1422001c00b00420074006801f0392020c001800d011a00540b9806300ca04dc00e80e680a712342914003801a00740718015011a020c0b8808f00c6019c00f83ff0b3e000c23d848b044e029c0294003802a020c0478227002a098c006801d01c6167c04980830a9a02340b8800b00c6007c0328053033e0d6c1a9835713fe091c0a3881b103a208c05188270006201a029c00d010615340294093811a020c0b880670b4e22fc2cd85bd02ce171a029c06700c607bc032881b103a05140d18806802b00840058015010601a400e800d00ce007c03283ff142a15341398a9b06a60d5c115829d05360df40738a051146167c0cd8053103e070441140538baa16742ed80950bbd002e05281050126014c1ff80c50bea023c00f81b3011a020c031801d001a019c0bd84db072205c40cd80e9028a002c2f8417b886a27ea0bcc3e311250416049808f01060ffc2fa8226814f07cc0cd400b80c6019c0328105014e0f8c4368851001620a2053c06300ce019442c88491042002e0ef800b0b69024e04983ff014e2a6414d8a14814f2804049c0c51532029c13f83ff0125041640b83e3101d029e0bc8a9900a61634048808f011a018c03283ff051a0854082840f014e285414e85e7140a06fc2e488131072046c41f4179811e007c1ff81b100ce01943018272828b018c033817b028a20340ed8812828b07740ef884c820b023c029858d0122113400f81b90e320f8c053405380a60316041800d0a99014e029806700ca25d2029c0a500a605e2053c08f0122112c047801f037221a41ef865e80a7014c1f186530c6610142f34053811e007c0dc808d003a014c07d882c80a7023c00f81b900ca20dc0a280c500a6008400680a705be0b3442f40a78c1a168c2fd81810c55014e0348863055e0c4c0328837020a137c02982e6814b0ffc0528221014e023c00f86eb0a550886048808f0891029605280a68007046c00140a780ce019413a8083011e0244046801500ca0ffc35386c707f1029605283ff12a5029613f82208147023403180a3102627c405684fb1031028e05280a7014621cc27d883e84430ffc255822107f6128c52182628443023c00f897882f7204442581e110d505e62008063011e020c0068067003e0ffc0bc85f5033e21444768063102e019c43681df044217440e0887082f30f74047801f03622184006865900ce21b40de817909e605ea0bcc06710da018c0bc881688031c5432b84010bd51c6644983e110c11c562f3808f001a007c0d98861037a19660cf8850881f1634033886d00d22234449840f14461962386c43507a91bde01481131535163603380690b191bd613584668ddb1bdc3b581910e35162602085890599116e376870d0e7908e622d8238816702cc09f45ad84fe164604b8a390c5a12b42c885ac8de3073413946eb84a206c2370c43707ad15f62be802882bb0bcc314415b82b60572025c04b10a905a61d3816889b7123c0f940d188660744138826d08c6034426d84248da710d41ed40cd819203341bb4077888601dc22346bf8d7e241449381bb12311afe35f81c1037a242a35fc901037e23fa35bc865142d149e235838b0a4d1ab6356874d031e1c8a356c19303221c52353ca0f013d061e0c381b28d4702ec02b466b8dc219ac0b386d284170ecc20383d6830b061410581b08d3300cc0734693816e05ca33fc42f0cfd1a4617981488d1f084c0db468d949a0d3a341c041097113360e981cb003104d609a849085a30c4c15782d081e3130c26680f08cff0ed4210467b84ee2aea338c10f04dd191606f85c08c0b058c07f45b981fa211a036c02b00d903ce07e80f28b5b12b454842fd80fe0bf216cc38f05b1164e21c8954896310a450e4071814a01c2133c38f04cd0ee621b83b883cf12c40f2c48303ca079c53f44b18a4e12c428c895914fa0a622c8c2a3041227aa2c7c16507120ea22c2c3950ad115d604485748a47019403185228b0703dc12d457d846226da14fc06500c6020c046829e8ad7119412c43b98772065c1eb4567819a04f22aec089134d155e09f813b0192279a2a4c02902162a6a29ac1550e89062e0c589c08a57019403382728a47020c0468a92897301a425c4373874a0dcc0aec15d04dd0886041808f0441099e08682668a270cf4233450993260de21e5c3b507ae0f2c27ec04107a900be01786be8297008c0a544b9856600a2250c5090471085610a844c86070bbc181410982120dda1dec3bd109d1276170887887970ed4212898907ad08c611883ca881b0d5423343bd877a21ba1e5c23300510efe10981b2877b06ec42e4341868208cc23343a180fe0c121cdc03f01cd0da6289859086bb032c0668466810b021443742fd87220dc214fc173026d099e1a28376810b06fc42e407580ea0ed421981d1084a01a4210807f0722255450c82f103ea08240cb8227010a02f4014810b0275) (ReplayFast.packedGroup 6 0x3442544591831e1d02076c39301d9096e230825a835b06b40dc428185021642329c0b903ed193621b81f685270744149462993ee193226dc73f070e1cd224fc62904bd0de6179838d0d220de4230849f00850d9e1c884da86370c6c3f74217842e2912195c32b06cd08361068ac28c671c9c21687b08b030c8c2c0841e888f111c415431b885a1cfa183c31b060d18ae3ee89e90fb516e61ed869485af0b5c00244df8842110c02543f9818a0fe2101c9b7040600a2166c0250599111e2dc88328843111c3e2417982f221841ef8868837306e421043e1807e0b320bcc3e102f10fee1cc83fa863b0c7426f449d893a22022ecc4071429111e50687c684130824223458f89ee071222cc5d901fd0d3622c834c8893163c22488308c530d642544303886a0b24181461b83262922306c64b11e2172a301c161074517ee1e980168beb27642f8c2570b3e11fa11ac0570062274411a44b9802e12e40e445098a12089c350442b88561c9a1d1c6d502ce1b8a15ec3a3057906c618781b082d302ac0b445e7871e271a156c0bf0559174e1db85d28ae701742b94133826603920f3c46d03cd04161308104852f0e2414b43c7880e0f1a040c143010106c60a181b08b8f2a642e3447388da11ca0b4c14302d10f2e21783ca83d710b40f545ad953216b203ec01300fa00fc51d45e584fe01da2efc5df0dba0e243e945df870e0e2c371437b845a176a088c11106f60de4232815a86f704441bd403d807a00a22edc38b01be296224ec49d10f917563e2842b0e59174e164870c83e327dc0f8403b807600f409f457587a201320f8c1b3040a07c21ccc575073117461da8340842b27dc10a43db8cd605840b286a8850b149419483da81470cf4051428385060a1404f45678ca21c2a19fc1651062139426a80fe811b072400b80410119080e19f820286d701fc1c8813a868f159c3e04343885a0d1a091c12306d501de03b84a6801300241a1401b8012006a026c009009908460048210811f0024047459180121642101c0090405172600486828b8f002437b45bd801226ca00ec009003916d600489b88b5b002455145498012152225cc009097108c600482308b4f002454a42078012081a0a7c009029d0c7e004831e813f002404f4029801200a22d1c4ab0791161e21487c48acf10b439644b7873a280a242c43901d511fe21c807f03e910ce0e88a6f03bd07760ee82690d21108e195899283bb10c417981dd08460eec2c34417937e1184219437188fa1f1c1b8847f0f890dc61b8839d082d10ce1c682f303ba09a41bc441786e212ac20b87b90eae121422b84550dae037c50544178c52289420b861a86e312043de42bf873a28e215ac4b70759051e0e6839100fe051c15a82bf06e1051e0048549005209a42b34069801210cc29581d103be108c2318069028d167e05e88888b3b281c51a459b908221fc1d3887c84af01fc12b401b84fe2a642d6400588c611941fc80050035165608e818d1069162e243884488b7116c376457d845e09622bdc43501dd15ce02d806111410136026857c86870d141a180288ab7266c04e84de8aaf1254331452b83a215ea291c46d0716037c163415f82be1fca023c045008e239a1b2c3650df606440c9871e8a13089c33680df0d1513ce111892489bf030419b44dd83a219fa26dc07f087228ea18cc31905291326503811c898f15544e543a98726163a053c5530a32059c4b5867b0751023e047823112ee029a110c2210d3a037c343422b81b20e2c115845d128d096e231825a894b102423d44a391521392235c393135d1136355869702ca19b2224c10113850e8e1d184a487930c4c1e44425870e2992156c15702e504961c58124828b0c340a2412982520ab2207c42f1329100623e8a2886e70c941b943f38572278a181c38d06050e0e1c189f8842300f44b741b7842206da1e4c93900310f1e51184dd01de084c2b640ed81da0d7a1d0c07f0aae07da115c46b04550e7e21c849087330c8419b40a3873e028a1bec18f03221dca1b3c425083e083c2254335817a05ca198c38914f5096e12c825b0422061a193c46b13690c664b48242862710c449b419f885e067a185c33d137d0c261868330847311b42b984890abe143c11c42fb885a06542ad8507047308e41e342ed88da162a174c59512c90b9e173813b021e1792173c38f0bc90b4e01f8a3705990ade1c58886855f10cc075411581920452156c0c902a2045214dc381072a27cc1b34293884a0bec0fa40438862010a13ac19304ea08fa025c899009621a204bc27f012d0a36246830884eb226c1e44257887207da115c38b01b626d2113c22701b6037436742278dba03643b0422184421b6406c875a8443036c06e86ca842b0efc2104105895e17d452b82590546174c206404f809e04120f7c43707b1077e21981d108490776179899683b710c421c8018839310e41d041a388c6095a054c0a903450706246813e810302ac04041bf871a0c220dcc44308960c9c212417d85da10c44d2410582fa04120d8c3a70731068e0ff84c8833f0ed41ec41038562040a0a3c0c1028d05c61f9846682b30fc42334109828604220a3c20912fd051616e8944826f0c2c15682e882130c3c2634105856e274a056c0ad066903a618c82d281cf0a4c4ef8a5081c70e9c47b40c586a6)))) (q (q (ReplayFast.packedGroup 6 0x66403f8391021a0d14133813d055a055c0658017066a119c1e8825683330e4421b80ea832f0b240e68028826b0cdc0e4413382ca147c2758299042e2882093c1630855048e1c480d90bfe058c09341218a7e0d32088c5070a8a202207bc0dd0b160d2a01dc03b03350266259804c8043008416b8202812b09dc1ed404d8d3602543e387bf009a0dc43dc80f70dae058c06d842b0f7a0e3404c84310eae0d1c090409981ee1b5c3dc869b0f7e026402687c106e21e8c3ab896b0246146207bc7b90f7e1a6c06887a302ce0e1c04a87c7013201343e0846906e215e415a8587068e0cb421181c905e61ef204cc0950f8e02643c182790f4612bc1e486d70f7e01343e080990f061d5c07b872d032a0d1c116846906e20e2450940f7812a1f1c04c878304f21e8c3828757045a11c402687c108d20dc430d850501ee07443e283af0862117c3dc833b0f7903de07b86d70e0a01343e0875703260dc408885870a461ee2088c0950f8e02643c182790f4609dc138810104da118c382804d0f821d5c30d850512be0abc0ef82e506de1ef447087b881ef02543e380990f0609e43d180d1895e0f2204cc277009a1f041b8822f0d361d5c38281930f72037411f850b0aca02641ed826d0f8a161c0e38a5311c6148c16182e505fa1b5a04cc105009a1f043ab870503261a6c3dc80dd047e142c28087a30e5a07ac0e389da809b1a6c3ab80950f8e1efc04c81050f46059c026827712d6145c49880d107660ed43e1842113dd01363df8099020a1e8c0b3822f009a02543e387b901ba10ac3de867101ca03b60b788c281331e0c11680950f8e1efc02687b901ba02643d184af064a1f0c38281a701ee09dc0db80ed11a20e4c1ca80e50ca21ef207bc2a3054a183c468813301ca1244429854c81db11c412183690ad1026611682790515013602683b301321a6c13087a30eae1efc0b380d0809b1d5c04c804d0f7e09843d187050e5a063c34d816703f61464283820f047d01363df809904c21e8c34d816708f20132068c22f012a1f1c28987b90f7a0374215404d886e026404a8635077203441da85d10bf2103c02685c90b021194125811106bd034621b8099050a0ee404a87c70f8609843d187050c6a110c210822f0c52013402583b7037603dc12f8277052a21944f7409981a21f0c3c18705034e04d43968095041206340cc8197048a07cc3c180950f8e11c43ab822d0a0a14441218277126204d4396843701a21f0c31a837101da125c3e28393076a074421985b5037202641f942458d361e0c3ab8a35041f03743dc420984c612bc06887c30f061c140d3869b026a1cb421b8757012a1f1c1b882090f8a10841d880ed0bfe1b5c51287b90f7a0cec2398537157d03b61d88471045a142c28285631262144423983e714be091419c82cf01d9082621b83b50526067a0f9c43b09ba108209ac69b0f061d5c09a850d0a1e14fc3dc875703b211b41b884790f7e0e1c24484250c7104d624d87b881a3101c2bd875706e2063406884270d361efc17687b881a306343ab833305861a6c3df87b901ba2aa204bc5f909bd02563ab85390f0608b429387a3150e1a6c1ce87b9012a1ef203bc097150e12ac21b807706ae0f1a03bc27f01a210dc2538a8700ee0824044820f054e07cc09a893a884b10942ea407781a201da2a6c42f003114e629c85270f4514e6130801a8a4f1a6c3df84ab0f72029e1c380dd014e0fb6283853907d90a061308280824714e428385270716048a068c07501a10fb611d845d14cd092639c821b0e1507ee2a68704837706640cb802882b3084c0c3815907da0924002405183f606ec028428d89160a3209fc13f0276032434c41478cd6051c0b187ac8b07015c02a8087001e03ea1d1c3a302c6180c3d7446b880e1b82198c7310e0e1d72163c87b10fe0d8c41d421588da0b1a090c38908da1224275833108d604820d6c9f7035a08522b5c0e511850c2616e83088ac3158433c821b0d09158610d86968a9b13e43964549813a263a29ac3350132261a237c53504dd0b3600782cc889700c432980568893001c5164151891a070409e81510d250e96190844a864b101c23d427b864a0e920fac1f50b3e07da047c0f704f6023c0d94431871a1212215c9cb12ce0472195c32b002d08ce255893881ab08cc06a44258586103a1eac46f08210b2e21587b4809b0f541eb8041009908c616482cb0461049e4ad812685370cec14d4423802e072416182e50315107e10d871c832306444bd86ee832306440ca86f883af075c33781930ced09ee119858281f303e40ab856b06bd0416117827b02090aa624582a885e30bc417e4417871a11221edc22f13550f161ed83c4847b08bc20b823d050e01da1edc45507b6158220bc22f050e26aa0ebc19503ad0f3621683cc844b27143bc40b3844a250c05943db8a7e10921e1c1cd15550de61c8807b12ad0cae03f839113b20b6616c813a839f073c23f41118656107a021c37902221184021437988620e44248810f06f105760ae854c85b303241cd415d817625ca088c2f305b1010e1c882f30086057408781110845009e01389b0870b15240ea85ac83bb0bcc0ef843308c20772091c0df047e0f0c5204109870a048a055c0ab0211079624381e4828f0a3c1ed406780ce051a0eec1dd082d088608b822081a3) (q (ReplayFast.packedGroup 6 0x3aa051c48b03ea0702035c4c90b8100ce38786750066059c0b1870301a21b02019c6750e121be406e870f016e028c25580a70e0600cc058870b057e12dc14e86ff100601aa058c6f90bd6060414086fe80671c2437c870f0956029c01940a3816e19d438486f901ba1c3c005871308fa10ac38580a30dfe02e438184af01d201ae37c822d0cea1c3c360816d0456048c2ed8a2d084e01ac16181be81471c3c38486f90cea0374389842b0e1602dc00580a3020a05ba051c47d0df2028c05884af144a109c06340b182e602c42f340b78cea1c2437c80dd0e1e230c23b80e10e2610ac38580b704c21c0c30f80bc816f1c3c38486f90cea0374215870b1002002c37f80ef0d82258c05b40ef8df203a651284271579038638486f901ba1c3c461847701c2029c360803380661c0a070c4ab0df21c2406e870f014e230c38182610dfe07b42ff40d382aa03e2067c3b308d50336220817c818f2af408286fe817b1b040b0828f0e1e05bc1c4870901ca2004115842712c6143428e823f04760a640c680bb08ba1bbc1a481330a8102ee1c481e103c629d205cc70904f211c4387800b02ce10441c983950e160cf432886c101b6285c28c851d09c6155420b40b78a1a191437c4021876610dc1dc80830b6a080c1178020816712ac11e40af891a02ca056c0d30de902ae223824f110902862b086748013002403c82eb050502460c9821b05f6163a043c0dd0b3a18e2041c4fd07ad01ce35686f30dd2065437e407186ca1c443a1818f0ee900de0eb80368013052423286f1001101be018813e80930cb4181403d8a4a112a01bc6810d12063c3394035889e1fca019c4ad079100b6063839a8003000442e402b89a603fa000c057026a012448b808311ea02ec48a83a7061e040c050805b065e14bc2968533097a13bc015816900de0004016808111fe217401a890b043201ca015c02b11a2020c47a8033010e045c08d803c805702ec48a8049122e020c47a83a7061e040c050802b023e04e4037403386c204d401b8071022e217405b88f5023e234401980e080e3033405d89150092245c1878037010e0e9c0a18091121a01c447283970a9e134407988d113a22172048c049122e02ec48a809102d20a4408640918092245c05d8915074e0c3c08180a1133213c2038c0cf04a603ea024c049121e0d5c056891080930ca442e403d822a23ba01bc0bb122a02840248911006e02ac487403790ba02e448580af114e02ec48a804912220c3408180a1006e23fc0488070806f217401e803706a2119c1e88932815b02ec48a80a101570c2429881ab028901261ab803d8176245448b803d074e033201ec917007a244405788a7019a016c02480bb122a040c05580bd01762454187810310ba02e448581fd03f2243448480ad0a6214bc0d584bd01d20b4448940e98142022420d807111fe26a40ec8269028e01ca05ec91b01de242c05e88f50092040c05d8915024e1544298852d01d205d421f81b081d3040c0d580e8824f23d402d80bb122a040c05540ef80b6012405d8915020607fc05580cd91ea020e05b885c807b04d448b80bb122a0c3c01e84c50a2a050201ec917024e03bc48982b90106217405c80b7121623d40ff81f91236242420d894f00e2130c1c688ff11a203340bf803c828f046c47740ef8176245418781410a5e14a425e80ef021b242c05c885c81df02ec48a81fd03fe07e4486891b121202bc453807111fe05fc086890f0082217405b814701de23d2086c5e306c604320a3c08b01060ac401482db07de0d720a0c10301762454050832e824f049c09ac8a7015f02bc42e40ad820602ec0568914824f02ec48a8917061e040c050805b06b62394022814d1281040e05d8915011604d4081891905c6217448780b9015e02dc15883571216229c47a82db06b60d4c48b83a702862394022812703fa07fc0fc890d1236242413289a0824f02ec48a830f00b602840d44103826a02ec48a808b028e040c1f5890f06b60d5c42e832311ca245c05c80af016e244c0a080451216229c47a8127097614840ba8081026e06c40fc840b092626444844147826a246c0a3891706b62394022814d10ba02ec48a8311014202e4057890b114e07fc02d84cb024d051e1ab81358176245442e891105ba0ca4487412780e2149447f40bb81762172086c26911dd03be26188d0812f114424c400b801608340ec80430bbd002e26d800b00eb10c4106400b8016136a021c0430031002e10685df06fe0194119800b021e272403a836b045e17c413980270c1625b4033821080eb0194087836b0be211bc013896d0b4d012e032850900ca0394369843701de17e414283b9021a124403a81f1071a08742f2804b0e261c2436086750e1e049c385404b8bf2110c042804b012e0a8440e882b0806057c35881630dcd043603280e50da610dc14280750ade2074064c3a3089902fe0a385b880eb124418081f680cb01d44ec836b019201944f3847e80cb01d44ec836b0192019405f81bb05920bf4135869e817f01d44ec836b019202fc032810d155e16f40cb81ee821b01d4087836a817f02fc1da85930b1a06ec0e78028817f0b24178407580ea066400380bf034e174c08640bf839202fc09a410d872205ec0cd8199000e043417a41a7833228b42fd85f0833706640dd85f0821b) (ReplayFast.packedGroup 6 0x1eac3b388eb0d4902be3ca80a70f561f8436f8767045e02bc13b826f02021a9406c833e815f029c3d586df02ca0a5428d84d50d4a142430240a7820a029a054c19301d1029e3f0800b0d4a1d9c36f82210c0a134c28380490b821e12051c1910b21026e3fc843d0ff90076117801c81030b4c4ec407d8902097201cc1790071016e005819500b501de4a3845d064d0186292832907b1002600480a880bf0024040405d864a122c105405b885a08e200dc479112100163f686a50ece12ac3f0800500ba1eaa002c6a5009a1fb402d87e50e161d9c02f879500161f3c00d8a8700ee09fc23c835706a21ce43168a89031e001402487e709ee100c0e1405f820a1eac3f6876709561a943f0805d814e1f3a02dc00b0fc2013402d84050065016e3f687670f9e0134162805b079a1ce411986df018e00ca02dc2c508a6120c1e2405984921eaa01fc5d7007d012606e83ec80870b74026403f8062267429282a903ed00e6433889107ca226200ec9ab03a209dc14b82e8801302c4312801d001217ca00ec01d0c0e063c019401d8c0e0074014c21b0065007601c805b00be07a427f8959047e03642d7400980120074058805d00c2016c01486010bee16dc3b685fd067605940844029801600a42558009003a02c402e806100b6017c01f816f01ca010c31b87d30c42169447881650246036427088bb117e2314308895f043e0744513811e8087010c31f8623014e16a2021c05d00c2016c06d403f80120074058805d00c216ec2e185bf11c2152c275860c8053192c01c80b100120174030805b0052191c313816502120cec31e402980ba018401488f109c2257c35c86410013002401f8609007e007405885b70bee1db4478816509d214744d682be807f02c402e805b0086012401f8621024a037c251403f808600fc02c88f102ca13ac27485590a3a0a5413b83a9147100fe024804300ba016c01f850d09d204943e9403f807e170202cc04900860024327805b024616ca024c0090cc6140c25584910c3a2a141b68a42808702c400e85bb0012173c2e284ab0b7e029c2cc403f8eda03642d54039803a172a004c1dd001100a60588624801302c4312833d092600e4014838d073e02c402c805d00b6008c0078025046e044c2e3815b0e8a002423b889e805300e41c9800b003a018402f85cb0c961984306802902ca13ac36685590caa01241d54039871a291c1ba82ef0053007402c806100be172c32586610c1a0e2427386cd0aca195420a81bb019d007605885a30052189400e80390c9e17bc30b876d04f208b407385e0807300743128043005200fc2f686150c0200e411680e70bb900fe30e866304f2017403086b91306161201cc61504f2191a014c22f0146007400c803f083a01f41348103013608bc051869f003a006401f81d500b200a401c816b00fa140c06040a3807e01f413485030c4a0074030805b015e22c445a80a3114a030609689a28147018402d80a2815f00fc03e82690a0600e42668625003a0184098812b092202bc23b892911f20a44491407d80ba0184060807d0ae5030601c80c1072204f2060c09b045e1a7c00e8019007e075402c807b0051026e01c810b01a900e600e803f008600e4312806100b6026c2b98269025222d445280a38522088c457409b80ba0184097807d806220f201cc01d003200fc0ea822f00b2017402d869f083a0d74014803900d2227c1348102807f010c01f806988ee0f2201fc22f04e62a0c030805b00be24744558373025e04ac490805f11a6018448e805b11560be401f876d0b56019e06e87d280870074021403f81c6247a00ec01d00fe168c034806704f600fa033c5a300d20e4402e805b00be026c083889d027a074451b82f4807f01fc00e85a300d20e440ed805d00b6017c01f889d06d604f40e8894f00fa019c051874502a60802051ca6b000e0b0201fc3c900fe016c02f803f04d211dc455403f8786042c03f801d0792076c060801709720de401f80a28183168c034839105ee030429583f306cd01a60ed805900c2016c02f8305115a15cc03481cb04d2260445a88b9127a155c45b401d80fe0164087857300ba017c02d889d03960e3c087813b0bce076c2d1806505d60bbc0938157063e00741f08972824f0e3c087813b0bce099c1bb89e708ca07dc103826e819f033c32e40db91c2150c09240b18266049c09a863b0a0618c409c868b01b602c42db413980c2017447085470a7618c42578abf01be0f242cc4135895e016c30085a90a06041430a8123126e170a099c1270c7e1db43e985ab01ba18c2093c503071a03aa060c0c108720c1a090c98b03ed047e14384a682330464026411b83221d0208ac49d009904460d98014821b08c42ba4103881a096207dc0e5006215dc09f40f981ca279c49c814a81ef02244c6409380ae0154045809281e708d4247803c81df182c4f340e9858a03da070c21b02ce071425a84f8804f174c01340c781be02f60c9823f04ea048428640b9880e008205bc193006702dc0728032816f00cc06b86f90e1e034438185a30e2602dc37f85c104f21414498865b0b0a0e4c2b340b781a2168c38986f90e0600cc06b870f0e12002c50d867502ce10ac05b870b04ee0cf420c89bc816f08bc01980d70df21c3c0d2826f0e1604041c08395139604442a940b18722))) (q (ReplayFast.packedGroup 6 0xde0ce803701422402071c37d023500f6221868f007a0efa06ac48d01f5034610282290365004e00980fc817f004c05f40cf80261572050c0130141033600984488197004c29a40c98026152205cc01302a102de00985f48163004c2ad40ad80260b2a054c013053d029600986328147004c1d1401f8026007a029c01300a5001e00980068137004c27d409580261ea2047c0130f61022e009816e8107004c34b407b80261ed203ac0130efd01ce009822280db004c131406b80261c9a02dc01301910036006866680ab003436e4051845e09bc0808383014d013e22c83ac809b000423c88948097004c3a9403d831206b200ec08f015e18aa000c0010bae21f2000c001007a142446c4001807a00044ec801c807b012c01e80e5009a11ec2458353009e21f4146807b02b9013e1cd82d3019627fa026c03d0086022c2b8887c809711d4072800112720072021ca3705b500f64968043007a274404c403d873600f4169404393a2013201ec3cf06b9000643e80311166175c47d89d10652149402b899d11b224ac4818089124a038c036858306b60d6425f8241125a24bc1aa81ab09ea0aac18b82d500a20f740c38000803b004c05084f28007004c0018880801b002c00687d700261ea407287610d4214240b0801d0fa605bc40e880108f20ca4292809b0db61cd200ec01301d900363e9800d002600743d481650fba1d840b780e50a12200404d80ad0e6900760098263007d003600987a902ca11a41e0801d0f1600342008393072a202c06787da803b004c3d4816507821d8401e8427101610b43ed8735004600742288095016e128200ec013003a1ea201fc013007d00f63b0847d007a00ca01fc509009d00f60c985090429004e025804301a2033425785090026214c01f85950151004e066805501a2004c28480430066098421c8485007a02a4035879d01b2020a02ac0d10026010c0198261019a19b436880550dca064c0578075010d0156019801301a21734284804301ca11e421b82851056036c05c86e680870344019801304c20334021804b00aa1b24368818f0cda002c04340558066004c13080cd0bb60adc116818f0e49012e06880130a12098406686dd0d421e2c2ff850d09ae0152021c0d10a120334025823f0a1a135c02186dd0d42015607f81630fa5010e06880430a120334025823f0a1a14fc08e843501d5012e1618043002611e40c686d2808700cc06680a30086067406880e50096142406a881f0d462332025c013033a03440728479019a2014467866900b60292021c19d00860154194804a80ab034407285091195012e06880e50a12207a021c0d100260984066807300860dec22240438162033201fc01308f212bc0254013820e0344072803f104a0ca4351805700aa235446c808b0026010c16d88d6807f04242ec87ef007e034428480e5006617640668193015e23242c488d4807f034428480e50bb200fa084c033142a0ffc2ec80d1020e0394085803f8fae00fc084410b8016033405e86af0dca058c01540bd815e02f2084c0d101ca1764066819d0512232201fc03f1049041e068850880e30674427807110fd041605d804311bd0336345800b0eda033421a87610ee602bc08282270d9e058c3464105819a10d43b984390e3a123c01980d906fa067411a885508f2213a066c68b0ec203343b981050c92089c08e80eb815203aa082c4af0a821364209876d020a1a2a066c68b0eda00cc3b0800b095e036405780cd0a7a15042af84d909621de41898105844e181436740cd895e0d3c2cb80cd0a1103a64e885a080cf019c3b64083822e03940bb407180e20e5422d4059814e09ba027c16f019215aa001c1070016000c02480e10fb21ecc0b3802a809303843bb4003820e0ffc23d848b01b2000c3a9877302ce0ecc1428841010605bc29a80e900ca107a001c3ff01b211ec24580030f521ec406e810480070ffc06c847b0916002c08389530006059c01587d70fba0ecc142833300ba0164420878b0a6a0d04118804f00c500ae06e804900550166238822d04f201640de8318820f1db41ff87d308f6036407080dd09161fbc3f8810587660a14199882506ba0e6a07ec87900c6156c02640e980aa21ba073c2e503160012059c3df07c6220c000821307490136440804d10f902b611784ab01662a1454182870952129c05683f1093d01f6240846d091209f403e40e391d203f447d40e181b600ca026c2e10099036e201804c81b3101402640d585c6013205dc2df00990016179800480470e4c011409b82ca02ea047c09b0fed00960c281b5036e2aaa011c395019d003e011800f004a023a067c30b000903365128004817702ec0f38a748177121c0f28a2109ca13a44ac851d047e02ec14c407f80fe10e409081f706f2182c25c4079819a0f6c29580790505031e1f0839b076a0d72060c469068502c6144833081530e3400240a7821e001600280d1014d025e03085d7091e01ba002c7ab0ece001401986a50f9e02a40264059845a09e425040058fca029c00280650e7100163f0800507fe00cc0c780e10d4900163f28643000a1fb40ec828f014e01640198019085e0ed420783cb0bf2020c1598989070a19fc13b843b012e039a002c4930009027e117828304da09bc0e98107013d02be162804c814f001405786df014e) (q (ReplayFast.packedGroup 6 0x89c0024001800a1db40078509009600cc0b380290002005c06c87730766025c4218031007a0fe200bc005001e00a428480d7007e0e44037400180221df43b6800b0eee012400083d511fa008c2214005802e0014025801b01fe135c4b8401b800a012c0b3876c802f003c002804b0ec200443be8277098204043b68017067e1b3a00bc22f00b2184c0284005803a02540058033000a0054047400580360014032805b002d001600e8095001601ac0028033014a00dc056402b881e0f2c16180e6803b006c0b38017801600ac07f804f00aa134c26b832d0a0e147400b823f00ca0634043401b80161f4c019801d00361cfc18d8035006f063c52a840e803b1f4c0058004803700cc3e9800b0056016c03287ef002b036405e400580ee115422b8a0a800700141e540018076000401980db0006124c00a80370036035c284801d007203743eb8091016e1cd201cc6af0d42064c0578906803b0104019401b8066036c02283dd0066036c00d882b04520074021809d0192044200ec03301b60f7400d882b08762154445803901c600744fb80d10afd006e4e8801b0126237201bc7730ec202bc01b80451116274446d404585a60ca441540378ee61d84057803301ae142401b8041865202dc0718854806f00cc483888b01e6038a00ac0010066036c0ce80ef0a4a00bc41589390a11000601980db087a0f7421d80370fb6089435980dd0002149401780f91055000601986b30fb6037406d83dd0002024c00a804110a900063ed86b30066037406d83dd0002006c42a8039008320ac0c780d101ca095c3a340158126005441580c9008500de1ee843b0cfe18bc21789f706460a1401c40038066020c00183dd0126003c00180db087e0f741ab8897092a221401e8031006e0aec02382db133e001c026803f108e017c07284ed022e05a2001c09501b610f41ee807b0096020c06e800107ca006c433882b045228dc0d980c701ee000a00dc32913a21a8c08288da800300044e888dc8023004400740018036000201fc0ab000100f61268000807711e40004037849e0002018c247000100be23b8000805b025400f8a8080530004034808a804f14ac0e88a3d029d0096080829b014d007e04a80290e69005e04a873500520a62009c1670095004600984ab002e11842318011050e127a00bc28714720d445354013800212ac1ab82bd018a091c51c4011800209340ac862c801f01b40004009801214240ec80e50066086c045807300b62302004c0830a12012c004818f047e143426b80a301fd0026025801f012a002c0154003800211e408c40018002004c1438001002628e41ac857c800300fc004801301d6000400780170022009c12a802d07d2000a008c025002202c402b4011804a004c0138255005a1184008402d8206004a013c01303460d6c1fe4025819a032c01283b3080e02341fb402580fe009200bc009002d000e0018032804b01cc01b40178afa004a007c0010012004c117861907e2040a004c001001e03341e4847501620044230800906a60fd2004c00f0002004c00480b1035e0f240298391019a03ac1cc8321013e01e405a803b02760b9c02e8071014d00461c8801314d60eec04280188013000400783c908ea004c0048a4f14d60d6c1dd83fa801f004c075800100620454007801106b6293a008c25102e1003e01880eb06a60452004c01306aa17a2000c02d0a4a00fc009800f104a0904008835b06ae0c8c417887f10f60114061814d01ea0c542688001063a033407b83a510de210400488828003004c016800f015200441a98183004a21dc120882506b620bc061835710fe053407a84cf097a14a4191887b022e000409b85e3005e102c1638815088604ac00b4025856201040868a62802300b40128099022a00441e982cc804b004c007882504820094420803d10ee0bfc013881501e220ba01ec87901762204018c4750791004604c811507a6010400884b90341003e009802d001e279a016c02d006221e401e847b1102045424680bb004a02cc43b8841017e0bfc16c81c0807b11d401e83c901c900f62048435007e00c401e8033077a02c40658057865601ca01ec031104a27dc01e88830cfe25f401e888313ee19fc315805701ba1df202bc9f7007a19fc441822501ba18aa018c03f00c202844ce846100620ca402b8409011219340c380ec80c3018c23a84a5086a0182031c031002611ec1a08699017200fa016c35306b6004c12d8a6a804f00b42d040258026034c04d40178b36057c44140138066009c009803f00c6005c19280250d55018e01885d701d1005e031803f00ea01cc0658081002d01d60318027007e01fc03a4063804e004c01f80b101ee1a8c066839100c6021403ac19d08b6213a013c013007e009c019839100ea02c407b86a3019a018c06a808588720e82031c40700ba15b40314075810a0c942038065011a01d40398062810b021404380d580e6067401b80e302ce23cc2eb884e811b0174032888f1269021e05b81c9002e0acc1f04085811a067203ac03101aa02e2013c075012a020c0258387002600fc0198025064a023c0578193010d00962468475046a000a009c03301d600fc1e4802508ea02140098063004e032416d40ed8032067c20486bf006503ae4e88031007e175c2d040a1806200fc4e880b908f5) (ReplayFast.packedGroup 3 0x1d80030022000435a86a10d560014342800900560062002c00300ca00042d8800301ca022c02d8509118e008407086b08007000c01783c880070004345800d00060e2c06f86af0002003434580150065000e3368001802611f4000800501ba0254236800b00ce059c0198007003e1cd40168ab901822ac428e87d7098e000a003c0050a12000406e809500ce059c009800f01ae001c03287d6800f00cc005847d012a11b40c9822f000e15e413b826f00b204041ca807c800f10a43ed89d90196033c00380268027000400280dd00221f72000c00f0eda004c3b0876d002e000413b8011045e09bc012877c802f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15206 : (runProg 6 (evenMask 217) (s15206,get4 s15206 0) p15206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h84 h90 h93 h94 h102 h107 h108 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s15206 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6111,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u7 Z1141 7),Z2670,(R Z4283 u90 90)⟩,⟨⟨(R u7 Z317 7),(R (R Z6846 u4 4) u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1586,(R u62 (R u57 Z3130 57) 62),(R Z4778 u76 76)⟩,⟨⟨Z599,(R Z7512 u28 28),Z599,Z599⟩,(R u102 Z1968 102),Z3531,(R (R Z5120 u84 84) u112 112)⟩,⟨(R u65 Z845 65),(R u62 Z2351 62),Z3875,(R Z5446 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6735 u4 4),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1229 u84 84),(R Z2767 u125 125),(R Z4431 u106 106)⟩,⟨⟨Z334,Z6926,Z334,Z334⟩,Z1649,Z3246,(R (R (R (R Z4865 u56 56) u76 76) u106 106) u120 120)⟩,⟨⟨(R Z675 u30 30),(R Z7649 u28 28),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u71 Z2013 71),Z3620,Z5214⟩,⟨(R Z915 u90 90),Z2441,(R (R Z4002 u76 76) u100 100),Z5505⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6783 u4 4) u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1341,Z2863,(R (R Z4639 u56 56) u120 120)⟩,⟨⟨(R u71 Z370 71),Z7071,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1704 65),Z3376,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨(R u7 Z710 7),(R u121 (R u107 Z2125 107) 121),Z3715,(R (R Z5300 u56 56) u120 120)⟩,⟨Z983,Z2560,(R Z4084 u106 106),(R (R (R Z5695 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6811 u4 4),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u124 Z1427 124),(R u121 Z2961 121),(R (R Z4711 u56 56) u120 120)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z7179,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1824,Z3451,(R Z5037 u112 112)⟩,⟨Z770,Z2295,Z3782,(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120)⟩,⟨Z1088,Z2620,(R (R Z4163 u84 84) u112 112),(R (R (R Z5820 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6715 u4 4),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u71 Z1165 71),(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z4311 u90 90)⟩,⟨⟨(R u71 Z321 71),(R Z6858 u4 4),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u93 Z1594 93),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨Z629,(R Z7568 u28 28),Z629,Z629⟩,(R u102 Z1976 102),Z3566,(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120)⟩,⟨(R u65 Z853 65),(R u62 Z2364 62),Z3879,(R Z5469 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6741 u4 4),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R Z1234 u84 84) u120 120),(R u62 Z2777 62),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u7 Z342 7),Z6965,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1658 u94 94),(R (R Z3260 u123 123) u125 125),(R (R Z4884 u76 76) u112 112)⟩,⟨⟨Z679,(R Z7735 u28 28),Z679,Z679⟩,(R u71 Z2022 71),Z3663,(R (R Z5248 u100 100) u106 106)⟩,⟨Z938,(R (R Z2477 u44 44) u64 64),(R Z4019 u76 76),(R (R (R Z5614 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6793 u4 4),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1369,(R Z2875 u120 120),(R (R (R Z4662 u56 56) u112 112) u120 120)⟩,⟨⟨(R u65 Z418 65),(R Z7085 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u102 Z1744 102),Z3385,(R (R Z4934 u56 56) u120 120)⟩,⟨(R u7 Z720 7),(R Z2159 u44 44),Z3739,Z5309⟩,⟨(R Z1044 u29 29),Z2584,Z4104,(R Z5762 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6817 u4 4),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u93 Z1487 93),(R u62 (R u57 Z2970 57) 62),(R Z4745 u76 76)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z7252 u28 28),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R Z1894 u38 38),Z3456,(R Z5058 u84 84)⟩,⟨Z782,Z2319,Z3806,(R Z5396 u90 90)⟩,⟨(R Z1097 u30 30),Z2643,(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z5832 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6719 u4 4),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1172 71),Z2741,(R Z4331 u106 106)⟩,⟨⟨(R u71 Z326 71),(R Z6867 u4 4),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1614,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R Z4810 u56 56) u76 76) u120 120)⟩,⟨⟨(R u93 Z641 93),(R Z7590 u28 28),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u7 Z1987 7),Z3572,(R Z5182 u84 84)⟩,⟨Z877,(R u126 (R u102 Z2394 102) 126),Z3883,Z5483⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6757 u4 4),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 Z1276 121),(R u126 (R u102 Z2806 102) 126),(R Z4494 u100 100)⟩,⟨⟨(R u71 Z362 71),(R Z6995 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1689 65),Z3319,(R (R (R Z4895 u56 56) u76 76) u120 120)⟩,⟨Z687,(R (R Z2053 u38 38) u56 56),Z3691,(R Z5271 u106 106)⟩,⟨(R Z964 u84 84),(R u57 Z2518 57),(R (R (R Z4040 u56 56) u76 76) u120 120),(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6799 u4 4),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1378,(R u57 Z2941 57),Z4674⟩,⟨⟨(R u65 Z430 65),(R Z7097 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1787 u43 43),Z3425,(R (R Z4963 u56 56) u120 120)⟩,⟨(R u71 Z733 71),(R u108 (R u107 Z2216 107) 108),Z3756,(R (R (R Z5324 u56 56) u90 90) u120 120)⟩,⟨(R u93 Z1058 93),Z2596,(R Z4124 u84 84),(R Z5767 u106 106)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z6832 u4 4),(R Z270 u38 38),(R Z270 u38 38)⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u57 Z3031 57),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨Z514,Z7367,Z514,Z514⟩,(R u102 Z1903 102),Z3475,(R Z5072 u84 84)⟩,⟨(R Z808 u112 112),Z2334,Z3830,(R Z5404 u90 90)⟩,⟨(R Z1124 u94 94),Z2652,Z4236,(R (R (R Z5844 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6726 u4 4),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1184,Z2758,Z4346⟩,⟨⟨(R u71 Z330 71),(R Z6883 u4 4),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3233 u64 64),(R (R Z4841 u76 76) u100 100)⟩,⟨⟨Z653,(R Z7595 u28 28),Z653,Z653⟩,(R u7 Z1996 7),Z3615,(R Z5200 u90 90)⟩,⟨Z909,(R Z2426 u43 43),(R Z3975 u76 76),(R (R (R Z5491 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6768 u4 4),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1310 u28 28) u30 30),(R u126 (R u102 Z2818 102) 126),(R Z4570 u106 106)⟩,⟨⟨(R u71 Z366 71),Z7026,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u65 Z1698 65),Z3341,(R (R Z4905 u84 84) u90 90)⟩,⟨(R Z701 u94 94),Z2083,Z3708,(R (R Z5289 u56 56) u120 120)⟩,⟨Z969,(R u121 Z2542 121),(R Z4060 u90 90),(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120)⟩⟩,⟨⟨⟨Z194,(R Z6806 u4 4),Z194,Z194⟩,(R Z1390 u123 123),(R u57 Z2945 57),Z4696⟩,⟨⟨Z452,(R Z7132 u28 28),Z452,Z452⟩,(R u107 Z1808 107),Z3439,(R Z5013 u106 106)⟩,⟨(R u71 Z745 71),(R u108 (R u107 Z2222 107) 108),Z3764,(R (R Z5362 u90 90) u100 100)⟩,⟨Z1076,(R Z2611 u122 122),(R (R Z4150 u84 84) u106 106),(R (R (R Z5780 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z6841 u4 4) u28 28),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1560,(R u124 (R u108 Z3117 108) 124),(R Z4771 u76 76)⟩,⟨⟨(R u107 Z538 107),(R Z7447 u28 28),(R u107 Z538 107),(R u107 Z538 107)⟩,(R u102 Z1954 102),Z3510,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨(R u1 Z817 1),(R Z2345 u125 125),Z3866,(R (R (R Z5412 u56 56) u90 90) u120 120)⟩,⟨(R u7 Z1132 7),(R Z2663 u123 123),(R (R Z4266 u90 90) u100 100),(R (R Z5857 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6131 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1158 71),Z2676,(R Z4294 u90 90)⟩,⟨⟨(R u71 Z318 71),(R (R Z6847 u4 4) u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u93 Z1590 93),(R u62 Z3181 62),(R Z4780 u76 76)⟩,⟨⟨(R Z620 u29 29),(R Z7526 u28 28),(R Z620 u29 29),(R Z620 u29 29)⟩,(R u102 Z1971 102),Z3534,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨(R u65 Z847 65),(R u62 Z2354 62),Z3876,(R (R (R Z5451 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6737 u4 4),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1230 u84 84) u120 120),(R Z2769 u125 125),Z4439⟩,⟨⟨(R u7 Z336 7),Z6934,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1654 u94 94),Z3257,(R Z4877 u76 76)⟩,⟨⟨(R Z676 u30 30),(R Z7691 u28 28),(R Z676 u30 30),(R Z676 u30 30)⟩,(R u71 Z2016 71),Z3644,Z5216⟩,⟨(R (R Z916 u84 84) u90 90),(R u107 Z2444 107),(R (R Z4004 u76 76) u100 100),(R (R (R Z5595 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z6784 u4 4),Z88,Z88⟩,(R Z1363 u28 28),(R Z2872 u120 120),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨(R u1 Z389 1),(R Z7072 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1712,Z3378,(R Z4921 u90 90)⟩,⟨(R u7 Z714 7),(R u121 Z2126 121),Z3733,Z5302⟩,⟨(R (R Z994 u4 4) u28 28),Z2579,Z4091,(R (R (R Z5699 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6812 u4 4),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R u121 Z2962 121),(R (R Z4727 u56 56) u120 120)⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z7185,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,Z1830,Z3452,(R (R (R Z5039 u56 56) u112 112) u120 120)⟩,⟨Z771,Z2310,Z3789,(R (R Z5381 u90 90) u106 106)⟩,⟨Z1089,Z2623,(R Z4166 u84 84),Z5824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6716 u4 4),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1167 71),Z2719,(R Z4322 u100 100)⟩,⟨⟨(R u71 Z322 71),(R Z6861 u4 4),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u93 Z1595 93),(R u126 Z3201 126),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120)⟩,⟨⟨(R u93 Z631 93),(R Z7578 u28 28),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u7 Z1981 7),Z3568,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩,⟨(R u65 Z856 65),(R u62 Z2367 62),Z3880,(R (R (R Z5470 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6746 u4 4),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1235,(R u62 Z2781 62),(R (R Z4476 u100 100) u106 106)⟩,⟨⟨(R u7 Z343 7),(R Z6972 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u1 Z1663 1),(R u126 (R u124 Z3291 124) 126),(R (R (R (R Z4886 u56 56) u76 76) u112 112) u120 120)⟩,⟨⟨Z680,(R Z7743 u28 28),Z680,Z680⟩,(R u71 Z2023 71),Z3670,(R Z5250 u100 100)⟩,⟨Z940,(R Z2478 u64 64),(R (R Z4023 u76 76) u112 112),(R (R Z5629 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6794 u4 4),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1370,(R Z2876 u120 120),(R (R (R Z4663 u56 56) u112 112) u120 120)⟩,⟨⟨(R u65 Z421 65),Z7087,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u102 Z1757 102),Z3390,(R Z4944 u90 90)⟩,⟨(R u7 Z722 7),(R Z2160 u44 44),Z3741,(R (R Z5311 u56 56) u120 120)⟩,⟨(R u93 Z1051 93),Z2585,(R (R Z4111 u56 56) u120 120),(R Z5763 u106 106)⟩⟩,⟨⟨⟨Z247,(R Z6818 u4 4),Z247,Z247⟩,(R u93 Z1490 93),(R u62 (R u57 Z2971 57) 62),(R Z4746 u76 76)⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z7262,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,(R u102 Z1899 102),Z3458,(R (R Z5063 u84 84) u106 106)⟩,⟨Z798,Z2320,Z3808,(R (R Z5397 u90 90) u112 112)⟩,⟨(R Z1098 u30 30),Z2645,(R (R (R Z4180 u56 56) u84 84) u120 120),Z5834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6720 u4 4),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1174 71),Z2744,Z4338⟩,⟨⟨(R u71 Z327 71),(R Z6868 u4 4),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3211,(R Z4812 u76 76)⟩,⟨⟨(R u93 Z644 93),(R Z7591 u28 28),(R u93 Z644 93),(R u93 Z644 93)⟩,(R u7 Z1990 7),Z3575,(R (R (R Z5191 u56 56) u84 84) u120 120)⟩,⟨Z879,Z2401,Z3885,Z5484⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6762 u4 4),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1277 121),(R u126 Z2807 126),(R Z4496 u100 100)⟩,⟨⟨(R u71 Z363 71),(R Z6996 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1692 65),Z3328,(R (R (R Z4898 u56 56) u76 76) u120 120)⟩,⟨Z691,(R (R Z2054 u38 38) u56 56),Z3692,(R Z5273 u106 106)⟩,⟨(R Z966 u84 84),(R u121 Z2535 121),(R Z4047 u76 76),(R (R Z5644 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z6801 u4 4),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1379,(R u57 Z2942 57),Z4676⟩,⟨⟨(R u65 Z431 65),(R Z7108 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1790 u43 43),Z3433,Z4986⟩,⟨(R u71 Z736 71),(R u108 (R u107 Z2217 107) 108),Z3759,(R (R (R Z5349 u56 56) u90 90) u120 120)⟩,⟨(R u93 Z1064 93),Z2602,(R (R Z4126 u84 84) u90 90),(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z6834 u4 4),(R Z271 u38 38),(R Z271 u38 38)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u57 Z3033 57),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R Z515 u43 43),(R Z7401 u28 28),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u102 Z1905 102),Z3500,(R (R Z5073 u84 84) u90 90)⟩,⟨(R (R Z809 u76 76) u112 112),Z2336,Z3833,(R (R (R Z5405 u56 56) u90 90) u120 120)⟩,⟨(R Z1126 u94 94),Z2655,(R (R Z4243 u56 56) u120 120),(R (R (R Z5847 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6732 u4 4),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1193,Z2761,(R (R Z4358 u56 56) u120 120)⟩,⟨⟨(R u71 Z331 71),Z6889,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1637,(R Z3234 u64 64),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120)⟩,⟨⟨Z654,(R Z7596 u28 28),Z654,Z654⟩,(R u71 Z2007 71),Z3616,(R (R Z5201 u90 90) u112 112)⟩,⟨(R (R Z911 u84 84) u90 90),(R u107 Z2438 107),(R Z3976 u76 76),Z5495⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6769 u4 4) u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1311 u28 28) u30 30),Z2825,(R (R (R Z4579 u56 56) u106 106) u120 120)⟩,⟨⟨(R u71 Z367 71),Z7053,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u65 Z1700 65),Z3372,(R Z4908 u84 84)⟩,⟨(R Z702 u94 94),(R u57 Z2089 57),Z3710,Z5291⟩,⟨Z971,(R u121 Z2544 121),Z4071,(R Z5683 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6807 u4 4),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1391 u123 123),(R u57 Z2946 57),(R (R Z4698 u56 56) u120 120)⟩,⟨⟨Z453,Z7150,Z453,Z453⟩,(R Z1814 u100 100),Z3446,(R Z5015 u106 106)⟩,⟨(R u71 Z746 71),(R u108 (R u107 Z2224 107) 108),Z3776,(R (R Z5374 u90 90) u106 106)⟩,⟨Z1077,(R Z2612 u122 122),(R (R Z4152 u84 84) u106 106),(R (R (R Z5783 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z6842 u4 4) u28 28),(R u102 Z291 102),(R u102 Z291 102)⟩,(R u93 Z1580 93),(R u124 (R (R Z3119 u122 122) u123 123) 124),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R Z540 u76 76),(R Z7448 u28 28),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u102 Z1957 102),Z3519,(R (R Z5087 u84 84) u90 90)⟩,⟨(R u1 Z823 1),(R Z2346 u125 125),Z3868,(R Z5414 u90 90)⟩,⟨(R u7 Z1135 7),(R Z2664 u123 123),(R (R Z4268 u90 90) u100 100),Z5859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6395,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1161 71),Z2682,(R Z4300 u90 90)⟩,⟨⟨(R u71 Z319 71),(R Z6854 u4 4),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u93 Z1591 93),(R u62 Z3182 62),(R (R (R Z4781 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z625 u29 29),(R Z7529 u28 28),(R Z625 u29 29),(R Z625 u29 29)⟩,(R u102 Z1974 102),Z3563,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120)⟩,⟨(R u65 Z849 65),(R u62 Z2358 62),Z3877,(R Z5465 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6738 u4 4) u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1232 u120 120),(R Z2770 u125 125),(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u7 Z337 7),Z6940,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1655 u94 94),(R (R Z3258 u123 123) u125 125),(R (R (R Z4880 u56 56) u76 76) u120 120)⟩,⟨⟨(R Z677 u30 30),(R Z7692 u28 28),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u71 Z2018 71),Z3645,(R (R Z5219 u56 56) u120 120)⟩,⟨Z919,(R Z2451 u112 112),(R (R Z4011 u76 76) u106 106),(R Z5609 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6786 u4 4),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1365 u28 28),(R Z2873 u120 120),Z4646⟩,⟨⟨(R u1 Z398 1),Z7076,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1726,Z3380,(R Z4927 u106 106)⟩,⟨(R u7 Z716 7),(R u121 Z2128 121),Z3735,(R (R Z5304 u56 56) u120 120)⟩,⟨(R (R Z996 u4 4) u28 28),Z2581,(R Z4095 u112 112),(R (R (R Z5702 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6813 u4 4),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u93 Z1484 93),(R u121 Z2963 121),(R Z4734 u76 76)⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z7217 u28 28),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,Z1871,Z3454,(R (R Z5044 u56 56) u120 120)⟩,⟨Z774,Z2316,Z3801,(R Z5393 u90 90)⟩,⟨Z1092,Z2632,(R Z4170 u84 84),(R (R Z5825 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6717 u4 4),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1169 71),Z2731,(R Z4324 u100 100)⟩,⟨⟨(R u71 Z324 71),(R Z6863 u4 4),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1604,(R u126 Z3202 126),(R Z4805 u76 76)⟩,⟨⟨Z632,(R Z7588 u28 28),Z632,Z632⟩,(R u7 Z1984 7),Z3569,(R (R Z5172 u84 84) u112 112)⟩,⟨Z864,(R u126 (R u102 Z2382 102) 126),Z3881,(R Z5472 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6751 u4 4),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 Z1239 57),(R u62 Z2790 62),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u7 Z344 7),Z6976,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u1 Z1666 1),(R u126 Z3294 126),(R Z4890 u76 76)⟩,⟨⟨Z682,(R Z7749 u28 28),Z682,Z682⟩,Z2030,Z3689,(R (R (R Z5255 u56 56) u100 100) u120 120)⟩,⟨Z954,(R (R Z2480 u44 44) u64 64),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z5633 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6795 u4 4),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1372,Z2877,(R (R (R Z4664 u56 56) u112 112) u120 120)⟩,⟨⟨(R u65 Z422 65),Z7090,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1762 u100 100) u106 106),Z3422,(R Z4946 u90 90)⟩,⟨(R u7 Z723 7),Z2161,Z3750,(R Z5321 u90 90)⟩,⟨(R u93 Z1054 93),Z2586,(R (R Z4112 u56 56) u120 120),(R Z5764 u106 106)⟩⟩,⟨⟨⟨Z268,(R Z6822 u4 4),Z268,Z268⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u62 (R u57 Z2972 57) 62),(R (R (R Z4748 u56 56) u76 76) u120 120)⟩,⟨⟨Z493,Z7295,Z493,Z493⟩,(R u102 Z1900 102),Z3469,(R (R Z5066 u84 84) u112 112)⟩,⟨(R (R Z806 u76 76) u112 112),Z2325,Z3809,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120)⟩,⟨(R Z1101 u30 30),Z2646,Z4223,(R (R Z5836 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6721 u4 4) u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u71 Z1175 71),Z2745,Z4339⟩,⟨⟨(R u71 Z328 71),(R Z6876 u4 4),(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3231,(R Z4833 u76 76)⟩,⟨⟨Z647,(R Z7592 u28 28),Z647,Z647⟩,(R u7 Z1992 7),Z3613,(R Z5193 u90 90)⟩,⟨Z882,Z2404,Z3886,(R (R Z5485 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6764 u4 4),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 (R u93 Z1279 93) 121),(R u126 (R u102 Z2815 102) 126),(R (R (R Z4504 u56 56) u100 100) u120 120)⟩,⟨⟨(R u71 Z364 71),Z7003,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1694 65),Z3333,(R (R (R Z4902 u56 56) u76 76) u120 120)⟩,⟨Z693,(R Z2055 u56 56),Z3696,(R (R (R Z5274 u56 56) u106 106) u120 120)⟩,⟨(R Z967 u84 84),(R u121 Z2538 121),Z4056,(R (R Z5647 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z6804 u4 4),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,Z1381,(R u57 Z2943 57),(R (R Z4683 u56 56) u120 120)⟩,⟨⟨Z436,(R Z7129 u28 28),Z436,Z436⟩,(R Z1791 u43 43),Z3434,(R (R Z4988 u56 56) u120 120)⟩,⟨(R u71 Z739 71),(R u108 (R u107 Z2219 107) 108),Z3762,(R (R Z5355 u90 90) u100 100)⟩,⟨(R u93 Z1067 93),(R Z2607 u122 122),(R (R Z4128 u84 84) u90 90),(R Z5775 u106 106)⟩⟩,⟨⟨⟨Z287,(R Z6837 u4 4),Z287,Z287⟩,(R (R u93 Z1499 93) u125 125),(R u124 (R u108 Z3114 108) 124),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120)⟩,⟨⟨(R Z519 u43 43),(R Z7413 u28 28),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1923,Z3501,(R (R Z5080 u84 84) u90 90)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z2342 u125 125),Z3854,(R Z5407 u90 90)⟩,⟨(R Z1127 u94 94),(R Z2660 u123 123),(R Z4254 u90 90),(R (R (R Z5851 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6733 u4 4),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1210,Z2764,(R (R Z4359 u56 56) u120 120)⟩,⟨⟨(R u71 Z332 71),Z6920,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1638,(R Z3235 u64 64),(R (R Z4860 u76 76) u106 106)⟩,⟨⟨Z657,(R Z7646 u28 28),Z657,Z657⟩,(R u71 Z2010 71),Z3618,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨(R (R Z912 u84 84) u90 90),(R u107 Z2439 107),(R (R Z3980 u76 76) u84 84),(R (R Z5496 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6773 u4 4),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1312 u28 28),Z2836,(R Z4587 u106 106)⟩,⟨⟨(R u71 Z368 71),Z7056,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u65 Z1701 65),Z3373,(R (R Z4914 u84 84) u112 112)⟩,⟨(R Z703 u94 94),(R u121 (R u107 Z2121 107) 121),Z3712,(R Z5292 u112 112)⟩,⟨Z974,(R u121 Z2547 121),Z4072,(R (R (R Z5684 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6808 u4 4) u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1392 u123 123),(R u57 Z2947 57),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨Z456,Z7156,Z456,Z456⟩,Z1819,Z3447,(R (R (R Z5018 u56 56) u106 106) u120 120)⟩,⟨(R u71 Z751 71),(R u107 Z2228 107),Z3778,(R (R Z5376 u90 90) u106 106)⟩,⟨Z1079,Z2613,(R Z4159 u84 84),(R (R (R Z5787 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z6843 u4 4) u28 28),(R u102 Z292 102),(R u102 Z292 102)⟩,(R u93 Z1581 93),(R u62 (R u57 Z3125 57) 62),(R (R Z4774 u76 76) u106 106)⟩,⟨⟨Z547,Z7488,Z547,Z547⟩,(R u102 Z1960 102),Z3524,(R Z5096 u84 84)⟩,⟨(R u65 Z840 65),(R Z2347 u125 125),Z3873,(R (R (R Z5416 u56 56) u90 90) u120 120)⟩,⟨(R u7 Z1137 7),(R Z2665 u123 123),(R (R Z4275 u90 90) u106 106),(R (R Z5861 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6713 u4 4),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1163 71),(R u124 Z2694 124),(R (R (R Z4303 u56 56) u90 90) u120 120)⟩,⟨⟨(R u71 Z320 71),(R Z6856 u4 4),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u93 Z1592 93),(R u62 Z3191 62),(R (R Z4791 u76 76) u90 90)⟩,⟨⟨(R u93 Z628 93),Z7544,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u102 Z1975 102),Z3564,(R (R Z5151 u84 84) u106 106)⟩,⟨(R u65 Z851 65),(R u62 Z2360 62),Z3878,(R Z5468 u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6739 u4 4),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1233 u84 84) u120 120),Z2772,Z4467⟩,⟨⟨(R u7 Z338 7),(R Z6961 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1656 u94 94),(R (R Z3259 u123 123) u125 125),(R Z4882 u76 76)⟩,⟨⟨(R Z678 u30 30),(R Z7695 u28 28),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u71 Z2019 71),Z3661,(R (R Z5244 u56 56) u120 120)⟩,⟨Z926,Z2463,(R (R Z4012 u76 76) u106 106),(R Z5612 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6791 u4 4),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1368,(R Z2874 u120 120),Z4647⟩,⟨⟨(R u65 Z415 65),Z7080,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1732,Z3382,Z4931⟩,⟨(R u7 Z719 7),(R Z2157 u44 44),Z3737,(R (R Z5307 u56 56) u120 120)⟩,⟨Z1023,Z2582,(R Z4096 u112 112),(R (R (R Z5706 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6816 u4 4),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u93 Z1485 93),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z4741 u76 76) u106 106)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z7225,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,(R Z1893 u38 38),Z3455,(R (R Z5048 u56 56) u120 120)⟩,⟨Z777,Z2318,Z3805,(R (R (R Z5394 u56 56) u90 90) u120 120)⟩,⟨Z1095,Z2639,(R Z4172 u84 84),(R (R Z5829 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6718 u4 4),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1171 71),Z2735,(R Z4330 u106 106)⟩,⟨⟨(R u71 Z325 71),(R Z6864 u4 4),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1606,(R u126 Z3207 126),(R Z4809 u76 76)⟩,⟨⟨(R u93 Z635 93),(R Z7589 u28 28),(R u93 Z635 93),(R u93 Z635 93)⟩,(R u7 Z1986 7),Z3570,(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120)⟩,⟨Z875,(R u126 Z2384 126),Z3882,Z5482⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6754 u4 4) u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 (R u93 Z1274 93) 121),(R u126 Z2803 126),(R Z4490 u100 100)⟩,⟨⟨(R u71 Z361 71),Z6986,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u1 Z1672 1),(R u126 (R u124 Z3303 124) 126),(R (R (R Z4891 u56 56) u76 76) u120 120)⟩,⟨⟨Z683,(R Z7760 u28 28),Z683,Z683⟩,(R Z2052 u38 38),Z3690,(R Z5269 u106 106)⟩,⟨Z958,(R u57 Z2512 57),(R (R (R Z4039 u56 56) u76 76) u120 120),(R (R (R Z5635 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z6796 u4 4) u28 28),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1373,(R u57 Z2940 57),(R Z4671 u112 112)⟩,⟨⟨(R u65 Z427 65),Z7093,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1765,Z3424,(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨(R u7 Z725 7),(R Z2162 u44 44),Z3753,(R Z5323 u90 90)⟩,⟨Z1056,Z2589,Z4119,(R (R (R Z5765 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z6829 u4 4) u28 28),(R Z269 u38 38),(R Z269 u38 38)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u57 Z3029 57),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨Z496,(R Z7322 u28 28),Z496,Z496⟩,(R u102 Z1902 102),Z3472,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨(R (R Z807 u76 76) u112 112),Z2330,Z3823,(R (R Z5402 u90 90) u112 112)⟩,⟨(R Z1123 u94 94),Z2651,(R Z4227 u112 112),(R (R (R Z5840 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6724 u4 4),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,Z2755,(R Z4343 u112 112)⟩,⟨⟨(R u71 Z329 71),(R Z6881 u4 4),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1630 u30 30) u64 64),(R Z3232 u64 64),(R (R (R Z4835 u56 56) u76 76) u120 120)⟩,⟨⟨Z652,(R Z7594 u28 28),Z652,Z652⟩,(R u7 Z1995 7),Z3614,(R (R Z5198 u90 90) u106 106)⟩,⟨Z897,(R Z2423 u43 43),(R Z3927 u100 100),(R Z5489 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6766 u4 4),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 (R u93 Z1280 93) 121),(R u126 Z2816 126),(R Z4559 u106 106)⟩,⟨⟨(R u71 Z365 71),Z7024,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u65 Z1695 65),Z3337,(R Z4904 u84 84)⟩,⟨(R Z699 u94 94),(R (R (R Z2081 u100 100) u112 112) u120 120),Z3707,Z5288⟩,⟨(R Z968 u84 84),(R u121 Z2541 121),(R Z4059 u90 90),(R (R Z5664 u100 100) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z6805 u4 4),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R Z1389 u123 123),(R u57 Z2944 57),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨Z440,(R Z7130 u28 28),Z440,Z440⟩,(R u107 Z1805 107),Z3437,(R (R (R Z4999 u56 56) u100 100) u120 120)⟩,⟨(R u71 Z740 71),(R u108 (R u107 Z2220 107) 108),Z3763,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120)⟩,⟨Z1072,(R Z2608 u122 122),(R (R Z4142 u84 84) u100 100),(R (R (R Z5776 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z6840 u4 4) u28 28),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1553,(R u124 (R u108 Z3116 108) 124),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u107 Z535 107),(R Z7424 u28 28),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u102 Z1951 102),Z3509,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨(R u1 Z814 1),(R Z2344 u125 125),Z3861,(R (R (R Z5409 u56 56) u90 90) u120 120)⟩,⟨(R Z1128 u94 94),(R Z2661 u123 123),(R Z4263 u90 90),(R (R Z5854 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6734 u4 4),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1222,(R Z2766 u125 125),(R Z4422 u100 100)⟩,⟨⟨(R u71 Z333 71),(R Z6922 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1641,Z3245,(R (R Z4862 u76 76) u106 106)⟩,⟨⟨Z663,(R Z7647 u28 28),Z663,Z663⟩,(R u71 Z2012 71),Z3619,(R Z5207 u90 90)⟩,⟨(R (R Z914 u84 84) u90 90),(R u107 Z2440 107),(R (R Z3988 u76 76) u90 90),(R (R Z5503 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6782 u4 4),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1314 u28 28) u30 30),Z2843,(R Z4623 u112 112)⟩,⟨⟨(R u71 Z369 71),Z7070,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1703 65),Z3375,(R Z4915 u84 84)⟩,⟨(R Z704 u94 94),(R u121 (R u107 Z2123 107) 121),Z3713,(R (R (R Z5295 u56 56) u112 112) u120 120)⟩,⟨Z977,(R u121 Z2548 121),(R Z4083 u106 106),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6810 u4 4),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R Z1393 u123 123),(R u57 Z2948 57),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨Z459,Z7165,Z459,Z459⟩,Z1821,Z3449,(R (R Z5033 u56 56) u120 120)⟩,⟨Z758,(R (R u107 Z2241 107) u123 123),Z3780,(R (R Z5378 u90 90) u106 106)⟩,⟨Z1082,Z2619,(R Z4160 u84 84),(R Z5819 u112 112)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z6845 u4 4) u28 28),(R u102 Z293 102),(R u102 Z293 102)⟩,(R u93 Z1583 93),(R u62 (R u57 Z3129 57) 62),(R Z4776 u76 76)⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z7491 u28 28),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,(R u102 Z1963 102),Z3530,(R (R (R Z5099 u56 56) u84 84) u120 120)⟩,⟨(R u65 Z843 65),Z2348,Z3874,(R (R Z5440 u56 56) u120 120)⟩,⟨(R u7 Z1139 7),Z2666,(R (R Z4276 u90 90) u106 106),(R (R Z5870 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15206 ok15206)
