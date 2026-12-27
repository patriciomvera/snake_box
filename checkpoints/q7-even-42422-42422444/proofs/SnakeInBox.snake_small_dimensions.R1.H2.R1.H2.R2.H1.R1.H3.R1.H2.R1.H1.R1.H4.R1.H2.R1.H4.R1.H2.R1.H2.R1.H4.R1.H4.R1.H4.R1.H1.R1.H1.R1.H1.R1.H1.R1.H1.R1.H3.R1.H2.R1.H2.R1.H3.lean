import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s31195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 10773096719422698307588) (lf 1116994970222805032) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638143177) (lf 1053962166686400588) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133265261412394) (lf 828753601907441700) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 702640716170477700) (lf 1008900883859898412) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130303739125901) (lf 1053936877918928940) (lf 130303739125901) (lf 130303739125901)) (node (lf 123159329751240) (lf 792721503602212896) (lf 123159329751240) (lf 123159329751240)) (node (lf 136905775456441) (lf 909834889216999492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 128652189450316) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 102259682132022) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 972885281047347212) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 2214846491) (lf 1035913683047710748) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 119859250413626) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 909828289865531414) (lf 7181492323) (lf 7181492323)) (lf 3277119))) (node (node (node (lf 1597579) (lf 85764591550475) (lf 1597579) (lf 1597579)) (node (lf 26940786663461) (lf 119852807929896) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173196812426) (lf 119860995244116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742765) (lf 7453277330577507614758) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433759) (lf 425991) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 109955995058228) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 118760544362566) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 127557845844072) (lf 1941725) (lf 1941725))) (node (node (lf 1777813) (lf 123154631229526) (lf 1777813) (lf 1777813)) (node (lf 855786745484361882) (lf 116553870311478) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820701) (lf 7674539170375017906196) (lf 6241820701) (lf 6241820701)) (lf 3293467)) (node (node (lf 14966579355) (lf 900805692481929244) (lf 14966579355) (lf 14966579355)) (node (lf 46734412128261) (lf 1053947873035124800) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709701) (lf 6272631660065350516762) (lf 15906709701) (lf 15906709701)) (lf 3457353))) (node (node (node (lf 10000375941) (lf 85771235803164) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 16643981352) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939107644646129676) (lf 15435874390) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974931) (lf 8560226090190170095654) (lf 974931) (lf 974931))) (node (node (lf 1450129) (lf 128652189450294) (lf 1450129) (lf 1450129)) (node (lf 35737416622121) (lf 109956263641140) (lf 35737416622121) (lf 35737416622121)) (node (lf 990910679573217428) (lf 6272586616372495335436) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140753462083774) (lf 8781560015069509140550) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 120407060603027) (lf 15435874315) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 126450683002934) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195727) (lf 972874286467776532) (lf 123710025195727) (lf 123710025195727)) (lf 3457321)) (node (node (lf 123705863954589) (lf 8043735265026314502172) (lf 123705863954589) (lf 123705863954589)) (node (lf 98530627489893313900199942) (lf 9150639008433912496192) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118569510) (lf 909828290133966874) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3539285))) (node (node (node (lf 352267) (lf 327687) (lf 352267) (lf 352267)) (node (lf 59926403964965) (lf 8633941012189639344172) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972619) (lf 9150639026026098540640) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 7674728336952530599984) (lf 958517) (lf 958517))) (node (node (lf 14161240211) (lf 12885426187) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 123151745466420) (lf 3959857203) (lf 3959857203)) (node (lf 15101272265) (lf 828753600296828940) (lf 15101272265) (lf 15101272265)) (lf 3318163)) (node (node (lf 10478164980977407000588) (lf 1116978477548240924) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691323553) (lf 1117021358502264886) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025212121) (lf 8560289130689348747284) (lf 123710025212121) (lf 123710025212121)) (lf 3375413)) (node (node (lf 2885984291) (lf 94563771711528) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125765) (lf 8634085142770878251080) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500755017) (lf 7453250305681208459296) (lf 66527500755017) (lf 66527500755017)) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3506553) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 1008916274136809512) (lf 1368103) (lf 1368103)) (node (lf 58829174317131) (lf 1053965465221333068) (lf 58829174317131) (lf 58829174317131)) (node (lf 130307900334283) (lf 891813892295540772) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 253969) (lf 3624304651) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 8634058105779951190060) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322158224) (lf 101166210785318) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315055288) (lf 909835988728627270) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10256777044239291965446) (lf 116554004594699) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104751532957909018) (lf 1008908577555300406) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999920078253801626) (lf 972888579582279692) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227925)) (node (node (lf 2080595991) (lf 85767007682588) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 126456320278586) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 972885281718435862) (lf 1892579) (lf 1892579)) (lf 3440961))) (node (node (node (lf 873787397950750852) (lf 85771235524636) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10920940892388331929636) (lf 136347495612456) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388921869) (lf 9150593983432754987092) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941677) (lf 891813892429758502) (lf 1941677) (lf 1941677))) (node (node (lf 1187857) (lf 105557411676171) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 119852807667764) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 122060287205470) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249001695) (lf 972886383914434622) (lf 17249001695) (lf 17249001695))) (node (node (lf 14564139169) (lf 1008926169741606923) (lf 14564139169) (lf 14564139169)) (node (lf 12953559213) (lf 128649974612022) (lf 12953559213) (lf 12953559213)) (node (lf 14832853149) (lf 828750302298767380) (lf 14832853149) (lf 14832853149)) (lf 3490077)) (node (node (lf 1318945) (lf 8265042150715703230492) (lf 1318945) (lf 1318945)) (node (lf 14295802051) (lf 8634031095177303195712) (lf 14295802051) (lf 14295802051)) (node (lf 129757943185604) (lf 7453232287984164061210) (lf 129757943185604) (lf 129757943185604)) (lf 3391821))) (node (node (node (lf 13221666949) (lf 1008892087766876188) (lf 13221666949) (lf 13221666949)) (node (lf 129204361715875) (lf 11543150636) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465223) (lf 8486511200076538052698) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 7453277332776530870314) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 864793387331960843) (lf 14027202705) (lf 14027202705)) (node (lf 11215841098488869093392) (lf 13422362676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 7453178237092054122508) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105537) (lf 1044953874094161990) (lf 2105537) (lf 2105537))) (node (node (lf 6862900449933387776138) (lf 15704342539) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 1035947767908483126) (lf 12819325103) (lf 12819325103)) (node (lf 15101321375) (lf 7453340371076686266388) (lf 15101321375) (lf 15101321375)) (lf 3260715)) (node (node (lf 12953329821) (lf 1053928081825906716) (lf 12953329821) (lf 12953329821)) (node (lf 1035941177416278210) (lf 1008916274136842312) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 135805726957799) (lf 7453340374375221149722) (lf 135805726957799) (lf 135805726957799)) (lf 3359067))) (node (node (node (lf 1400971) (lf 94561490010123) (lf 1400971) (lf 1400971)) (node (lf 59926672416781) (lf 9150485875051465343020) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 136355146301546) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 7674755358550294872112) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 981894675969933323) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 1008926169741606964) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7231889365801174908940) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 121506572230805) (lf 8043555121041219354652) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115288670369) (lf 981886979388571706) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490649) (lf 7453178242589612261398) (lf 141302345490649) (lf 141302345490649)) (lf 3506485)) (node (node (lf 11476967587) (lf 102258474123304) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035271) (lf 128656283091016) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016103) (lf 909828290536620064) (lf 16712016103) (lf 16712016103)) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3375485) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 123151745384488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291179273090748661770) (lf 1117019159478976588) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 1044936279626416164) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 5100699659) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486540) (lf 8634085127377715462188) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 118758665314346) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 1071965575314260038) (lf 1007675) (lf 1007675))) (node (node (lf 14563942551) (lf 1008922874092453972) (lf 14563942551) (lf 14563942551)) (node (lf 105015911276715) (lf 954868679756480566) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321755) (lf 1044953870201847820) (lf 6510321755) (lf 6510321755)) (lf 3227927)) (node (node (lf 6375596055) (lf 1116978477548355612) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 8486403099391829803072) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 6272613645666841002010) (lf 15772475619) (lf 15772475619)) (lf 3547567))) (node (node (node (lf 4630618117) (lf 864776894657298443) (lf 4630618117) (lf 4630618117)) (node (lf 25841543503907) (lf 14630469672) (lf 25841543503907) (lf 25841543503907)) (node (lf 59928551710733) (lf 136353669906516) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 999900283486847014) (lf 16040943791) (lf 16040943791))) (node (node (lf 3288604689) (lf 5100716043) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 136347495350324) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 7231790286609372577804) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248805055) (lf 8191291221909447508030) (lf 17248805055) (lf 17248805055))) (node (node (lf 50031738724379) (lf 1117012562409111559) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 981901273039798326) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008927827197329564) (lf 7674566191972782178324) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3244321)) (node (node (lf 53330676293661) (lf 954848888547278876) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295801989) (lf 8265123235300205346880) (lf 14295801989) (lf 14295801989)) (node (lf 129757942939812) (lf 7231889373497756303386) (lf 129757942939812) (lf 129757942939812)) (lf 3211601))) (node (node (node (lf 581639) (lf 10470121500) (lf 581639) (lf 581639)) (node (lf 8633859947400709554314) (lf 1008900880973873196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 126458467762266) (lf 6375989323) (lf 6375989323)) (node (lf 2023635) (lf 1044936280029069354) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 102260353220619) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 123151745384500) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856248672278) (lf 6272613637970259607564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 1071975472126869578) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 16644137080) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 1035951066443415606) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 972886381095862292) (lf 1843297) (lf 1843297)) (lf 3440941)) (node (node (lf 123708011454621) (lf 8634085118581622439964) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 116561655005256) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 7674755346455666966554) (lf 128108608413863) (lf 128108608413863)) (lf 3490139))) (node (node (node (lf 80999653353768227677749252) (lf 900814492802809900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786292748) (lf 1053936877918847020) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53331750412365) (lf 118756652048396) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040055) (lf 972891880533131312) (lf 2040055) (lf 2040055))) (node (node (lf 10537312403) (lf 1117002666804314123) (lf 10537312403) (lf 10537312403)) (node (lf 11363716796102272647188) (lf 1117012562409111604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357961242) (lf 7453277316283856453644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244301)) (node (node (lf 121506840682637) (lf 94568469331996) (lf 121506840682637) (lf 121506840682637)) (node (lf 9445602263833815416992) (lf 954865381355978810) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 8560009908611962896406) (lf 141302345375905) (lf 141302345375905)) (lf 3424567)) (node (node (lf 12013854883) (lf 5771804712) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 1008922871206674508) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 972885282389524512) (lf 136355080093896) (lf 136355080093896)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 126455515504802) (lf 1008922871206674472) (lf 126455515504802) (lf 126455515504802)) (node (lf 129207314768067) (lf 14227783764) (lf 129207314768067) (lf 129207314768067)) (node (lf 1062978719843958954) (lf 828755801064947750) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695889) (lf 5771788299) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 128654404042796) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 14497022075) (lf 14698586323) (lf 14698586323)) (node (lf 1711434936395595868) (lf 1044946176573243466) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1319061) (lf 1117009263874179079) (lf 1319061) (lf 1319061)) (node (lf 855787295844221098) (lf 1008916274136809526) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321749) (lf 828747003763834900) (lf 6510321749) (lf 6510321749)) (lf 3162395)) (node (node (lf 12819112095) (lf 8043645193033766928412) (lf 12819112095) (lf 12819112095)) (node (lf 46734143692867) (lf 954868679756578880) (lf 46734143692867) (lf 46734143692867)) (node (lf 15638225061) (lf 7305631313796454940698) (lf 15638225061) (lf 15638225061)) (lf 3227975))) (node (node (node (lf 1155205) (lf 85771235721244) (lf 1155205) (lf 1155205)) (node (lf 90068884532267570048622602) (lf 1117015860944044072) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928551661581) (lf 1117012562409111638) (lf 59928551661581) (lf 59928551661581)) (node (lf 958563) (lf 7674737338654227218470) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 9328836662) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 12482723892) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785989) (lf 972858892767887372) (lf 121510330785989) (lf 121510330785989)) (node (lf 16040845503) (lf 999917877686157380) (lf 16040845503) (lf 16040845503))) (node (node (lf 85232590831888008332066826) (lf 15033171979) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 14227767350) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034719) (lf 7453232284685629177876) (lf 53332690034719) (lf 53332690034719)) (lf 3260709)) (node (node (lf 10625756967207516225564) (lf 1035913683047907356) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 47834058006599) (lf 8634085138372831739968) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273252903) (lf 8191120065332397817882) (lf 57731273252903) (lf 57731273252903)) (lf 3391829))) (node (node (node (lf 13422952580) (lf 116553870016523) (lf 13422952580) (lf 13422952580)) (node (lf 1417261) (lf 8633913990591875072044) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 136354072559706) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 936849889374634032) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 1116994971498381370) (lf 14161191059) (lf 14161191059)) (node (lf 105564995960976) (lf 1008922871206674484) (lf 105564995960976) (lf 105564995960976)) (node (lf 136903762026697) (lf 7453205258689818394636) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 8781695128555888640080) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 85767678656540) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 1053968763756265526) (lf 106115691421873) (lf 106115691421873)) (node (lf 1585320401457348688) (lf 8560199058696801173524) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178801)) (node (node (lf 123708011454609) (lf 126454307012636) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874309) (lf 8265123239698251857992) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076843046387410583718) (lf 6272631663363885400096) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375457))) (node (node (node (lf 86321394720901) (lf 94567328825388) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292621) (lf 8634031084182186917932) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 765696606900404250) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988264583272) (lf 936853188446388286) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14295474325) (lf 119852807847947) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503578646) (lf 15435874356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350171) (lf 936849886958714892) (lf 122610379350171) (lf 122610379350171)) (lf 3162383)) (node (node (lf 8117414157133615939732) (lf 85767007666204) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5033746499) (lf 1053944574500323386) (lf 5033746499) (lf 5033746499)) (node (lf 9445746397716005126304) (lf 7453250300183650320406) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3440955)) (node (node (lf 8338730055520019054755) (lf 136347495350312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 1117009263874179148) (lf 15638012101) (lf 15638012101)) (node (lf 61030076801099) (lf 7674755349754201849888) (lf 61030076801099) (lf 61030076801099)) (lf 3506547))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 954868679756480552) (lf 11611185315) (lf 11611185315)) (node (lf 8560262142083443769540) (lf 14630469708) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 109412288167125515646877738) (lf 7453232293481722200100) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 774698310208405636) (lf 1053936880133685292) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390243469) (lf 11543429164) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 101165808181280) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136904835801273) (lf 936856486981271620) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 47832447049751) (lf 622599) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576050203) (lf 954865381221548086) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 7453376395475658784780) (lf 120410684874907) (lf 120410684874907)) (lf 3326223)) (node (node (lf 2214846487) (lf 10469408796) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 8634085135074296856634) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 936849887629803542) (lf 6913024067) (lf 6913024067)) (lf 3350935))) (node (node (node (lf 1335443) (lf 85771235426332) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 123151745466408) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 9150566961834990714964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315497005) (lf 972874287675736102) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695903) (lf 425995) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 5100716084) (lf 4228243499) (lf 4228243499)) (node (lf 981901281160872082) (lf 118760812798026) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1941693) (lf 1044957171689521246) (lf 1941693) (lf 1941693))) (node (node (lf 14564139157) (lf 128652189450326) (lf 14564139157) (lf 14564139157)) (node (lf 12953559227) (lf 5771984950) (lf 12953559227) (lf 12953559227)) (node (lf 6241755165) (lf 972862191839690772) (lf 6241755165) (lf 6241755165)) (lf 3375389)) (node (node (lf 12819095703) (lf 7822320292945868685340) (lf 12819095703) (lf 12819095703)) (node (lf 11953832472922519257092) (lf 12885524544) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906709669) (lf 7453223280784909303834) (lf 15906709669) (lf 15906709669)) (lf 3162443))) (node (node (node (lf 11074117765) (lf 981870486713761803) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498147) (lf 94561624293420) (lf 129204227498147) (lf 129204227498147)) (node (lf 100344827939109294114897932) (lf 1117019159478976598) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 974899) (lf 8781587019075087368230) (lf 974899) (lf 974899))) (node (node (lf 1712273) (lf 442379) (lf 1712273) (lf 1712273)) (node (lf 35737416605737) (lf 954873077803057204) (lf 35737416605737) (lf 35737416605737)) (node (lf 972894631594852500) (lf 828747003226963980) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 135255903944894) (lf 972891882009526342) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 120409073885339) (lf 15436177510) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575611) (lf 704566) (lf 12953575611) (lf 12953575611)) (node (lf 15101321435) (lf 909828289731313684) (lf 15101321435) (lf 15101321435)) (lf 3162411)) (node (node (lf 12953329823) (lf 8265096193911231774748) (lf 12953329823) (lf 12953329823)) (node (lf 98531217785703672605851654) (lf 136352327729216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 936849887898239002) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359063))) (node (node (node (lf 614411) (lf 327691) (lf 614411) (lf 614411)) (node (lf 59926403964941) (lf 105564659515436) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040714443) (lf 136354475212896) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 972885283463266352) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 1116998270033264704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 126450683002932) (lf 3557187619) (lf 3557187619)) (node (lf 16711950553) (lf 7453232280287582666764) (lf 16711950553) (lf 16711950553)) (lf 3350935)) (node (node (lf 10478164982626875768844) (lf 774704901438930972) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 141300197744817) (lf 16643981366) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025212113) (lf 5903651740395191353366) (lf 123710025212113) (lf 123710025212113)) (lf 3391797)) (node (node (lf 6644080675) (lf 1053936877918584872) (lf 6644080675) (lf 6644080675)) (node (lf 128106595147973) (lf 123158724870216) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500754985) (lf 7453277327278972731424) (lf 66527500754985) (lf 66527500754985)) (lf 3539297)))) (node (node (node (node (lf 155659) (lf 3539321) (lf 155659) (lf 155659)) (node (lf 30239321546787) (lf 13422362664) (lf 30239321546787) (lf 30239321546787)) (node (lf 50032947060803) (lf 15033172044) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307900137643) (lf 909828290805055524) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385041) (lf 105557411659787) (lf 385041) (lf 385041)) (node (lf 6936768500368374268044) (lf 119858310889516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123159329702032) (lf 101166210834470) (lf 123159329702032) (lf 123159329702032)) (node (lf 1153058409375531192) (lf 936857586492899398) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10604437650) (lf 116557561380948) (lf 10604437650) (lf 10604437650)) (node (lf 11585104749883086422042) (lf 1053944574500094006) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 990912328639266970) (lf 8191264172823892541452) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277077)) (node (node (lf 4228112411) (lf 981870486713974812) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 128655343566906) (lf 14161600707) (lf 14161600707)) (node (lf 1925347) (lf 972886381230080022) (lf 1925347) (lf 1925347)) (lf 3473729))) (node (node (node (lf 1089541) (lf 85765531074571) (lf 1089541) (lf 1089541)) (node (lf 1333122667058085924) (lf 1008926169741606952) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 59928551710789) (lf 126458065109076) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 909828290939273254) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 109955995058183) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 123151745204276) (lf 11879702695) (lf 11879702695)) (node (lf 51132995510293) (lf 127557845344360) (lf 51132995510293) (lf 51132995510293)) (node (lf 17249001663) (lf 7674755366246876266558) (lf 17249001663) (lf 17249001663))) (node (node (lf 1777849) (lf 1053962168901124186) (lf 1777849) (lf 1777849)) (node (lf 12953559197) (lf 622646) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 7231844334202947633172) (lf 15101305045) (lf 15101305045)) (lf 3522845)) (node (node (lf 53328528793629) (lf 8633977032190565351452) (lf 53328528793629) (lf 53328528793629)) (node (lf 14295834821) (lf 116561118134336) (lf 14295834821) (lf 14295834821)) (node (lf 129757943185572) (lf 6494019610548032061466) (lf 129757943185572) (lf 129757943185572)) (lf 3457357))) (node (node (node (lf 13221798021) (lf 1053928081825431563) (lf 13221798021) (lf 13221798021)) (node (lf 129205167055019) (lf 900814488306368556) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 8634085152666482901082) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 855785095679164458) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 900822184887795723) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 1117002666804314164) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 7674539165976971395084) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018081) (lf 8191291228506517274698) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043492070650799079562) (lf 15704612970) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 1053962166686400566) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 7453367392674450538516) (lf 14967070927) (lf 14967070927)) (lf 3309867)) (node (node (lf 15100813469) (lf 10469687324) (lf 15100813469) (lf 15100813469)) (node (lf 126457260597442) (lf 1053952271081635912) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407277777095) (lf 972885281986871322) (lf 131407277777095) (lf 131407277777095)) (lf 3391835))) (node (node (node (lf 1663115) (lf 94567328546860) (lf 1663115) (lf 1663115)) (node (lf 59926403915789) (lf 94563771973676) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 765688910319009804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798679) (lf 972888581998198832) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801122309) (lf 1008916277022687304) (lf 46732801122309) (lf 46732801122309)) (node (lf 102266595197074) (lf 1035947767908483124) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232909840411) (lf 7453250294686092181516) (lf 52232909840411) (lf 52232909840411)) (lf 3383707)) (node (node (lf 103914386186381) (lf 8264916049926136627228) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545776) (lf 1008908577555447866) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490641) (lf 7010483406417541988374) (lf 141302345490641) (lf 141302345490641)) (lf 3522869)) (node (node (lf 12013838499) (lf 5771788328) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 9150639012831959007304) (lf 14027399367) (lf 14027399367)) (node (lf 15638257865) (lf 936849888300892192) (lf 15638257865) (lf 15638257865)) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 622632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416439491) (lf 15704342604) (lf 120410416439491) (lf 120410416439491)) (node (lf 1071986469458690250) (lf 972885282657959972) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187979) (lf 9328754740) (lf 1187979) (lf 1187979)) (node (lf 8707709974640019669132) (lf 123156845821996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933443) (lf 101166881923120) (lf 5704933443) (lf 5704933443)) (node (lf 1007725) (lf 936859785516154954) (lf 1007725) (lf 1007725))) (node (node (lf 1515671) (lf 1053958870366240852) (lf 1515671) (lf 1515671)) (node (lf 105015911276699) (lf 12885426230) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869909) (lf 7453160227091591118868) (lf 6241869909) (lf 6241869909)) (lf 3277079)) (node (node (lf 6375858207) (lf 8633913981795782049820) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 8633977051981774651456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007331) (lf 828750302701420570) (lf 15504007331) (lf 15504007331)) (lf 3457347))) (node (node (node (lf 2483200005) (lf 900805692213133323) (lf 2483200005) (lf 2483200005)) (node (lf 58827831877675) (lf 1117012562409111592) (lf 58827831877675) (lf 58827831877675)) (node (lf 51132727140421) (lf 1035947767908483158) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911055) (lf 1044936279760633894) (lf 16040911055) (lf 16040911055))) (node (node (lf 5436088337) (lf 116553870131211) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 864793387331960884) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262509764628) (lf 7305577262904345001996) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577847519) (lf 972886384317087812) (lf 16577847519) (lf 16577847519))) (node (node (lf 50031738740763) (lf 1117012562409111563) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244527) (lf 1008922871206674486) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 972865490374623252) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 53330676293649) (lf 85767678951452) (lf 53330676293649) (lf 53330676293649)) (node (lf 954873085387358340) (lf 8634058116775067467840) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 7305676349792728727578) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 1187973) (lf 105557411561483) (lf 1187973) (lf 1187973)) (node (lf 8633913991695816810634) (lf 1053936877918666796) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 9150621008329054142554) (lf 7449731147) (lf 7449731147)) (node (lf 2023603) (lf 972888581595545642) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 981886979388424203) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 128649974612020) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709622493385) (lf 828750301761896460) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 999917878491463760) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 85765531172892) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 1053965465221333046) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690051105) (lf 7674755343157132083220) (lf 53332690051105) (lf 53332690051105)) (lf 3457325)) (node (node (lf 12953329809) (lf 123155772080156) (lf 12953329809) (lf 12953329809)) (node (lf 44535120453701) (lf 9150539933640156676168) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394310) (lf 972888580521803802) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539291))) (node (node (node (lf 81000833945388945089052676) (lf 94567328743468) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532857727317475340) (lf 11543347244) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 118757188919316) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 1044953872617766960) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 116553870311435) (lf 14295408787) (lf 14295408787)) (node (lf 1387172460461588500) (lf 1053965465221333044) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357895706) (lf 972874285930905612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260685)) (node (node (lf 121506572181645) (lf 85765531271196) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 8634031091878768312378) (lf 1597507) (lf 1597507)) (node (lf 9445746397716005191888) (lf 828753600967917590) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522871)) (node (node (lf 15235080355) (lf 123151745204264) (lf 15235080355) (lf 15235080355)) (node (lf 14027399365) (lf 1035944469373550668) (lf 14027399365) (lf 14027399365)) (node (lf 1925227) (lf 7453376406470775062560) (lf 1925227) (lf 1925227)) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 15436406946) (lf 1053958868151468072) (lf 15436406946) (lf 15436406946)) (node (lf 981897982089117834) (lf 1117009263874195540) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1071985919098699946) (lf 7453250308979743342630) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302667) (lf 119852807651339) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 9150638997438796218412) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 122058139721822) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 999913478834339920) (lf 2105581) (lf 2105581))) (node (node (lf 12416458901) (lf 1117009263874179083) (lf 12416458901) (lf 12416458901)) (node (lf 855787295844221082) (lf 1053952271081603126) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321741) (lf 7231817312605183361044) (lf 6510321741) (lf 6510321741)) (lf 3195163)) (node (node (lf 14966595743) (lf 8265006121918684200988) (lf 14966595743) (lf 14966595743)) (node (lf 46734412128323) (lf 981890277923455040) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906660549) (lf 7453205266386399789082) (lf 15906660549) (lf 15906660549)) (lf 3260743))) (node (node (node (lf 1220741) (lf 954848888546885643) (lf 1220741) (lf 1220741)) (node (lf 90068884532267569981440010) (lf 15435874344) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947140) (lf 1053965465221333078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 958547) (lf 972886382303821862) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 119852807667723) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 105558217064500) (lf 16040583343) (lf 16040583343)) (node (lf 121510599237829) (lf 7453160222693544607756) (lf 121510599237829) (lf 121510599237829)) (node (lf 140753999085790) (lf 1044953873959944260) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 102815008792731) (lf 15033524320) (lf 102815008792731) (lf 102815008792731)) (node (lf 96111964126363120197550110) (lf 1117009263874179126) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690001999) (lf 972868788909555732) (lf 53332690001999) (lf 53332690001999)) (lf 3162407)) (node (node (lf 10625756967207516225552) (lf 1053928081825824796) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 56630687899719) (lf 123158187999296) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 8781415875692177211418) (lf 61029808136231) (lf 61029808136231)) (lf 3424597))) (node (node (node (lf 1138699) (lf 5771689995) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 102266124582956) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 126458870415456) (lf 14966989007) (lf 14966989007)) (node (lf 135255098540210) (lf 118759605272624) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10403111059) (lf 954868679756480523) (lf 10403111059) (lf 10403111059)) (node (lf 105564995944592) (lf 14227767348) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564368585) (lf 7674566187574735667212) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 1044957173837004894) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 1008892084880736284) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421857) (lf 15435874358) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457348640) (lf 8781559987581718446100) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211569)) (node (node (lf 8265006124671624773776) (lf 128653330300956) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12101532530700077023300) (lf 8634058121173113978952) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 9076870068535266164902) (lf 828753601639006240) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408225))) (node (node (node (lf 95118293082253) (lf 981879282806915083) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577771) (lf 116559775957036) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632502259728) (lf 909811794976522266) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583272) (lf 999903583229689918) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14295408773) (lf 119856096297036) (lf 14295408773) (lf 14295408773)) (node (lf 11437512780695877238806) (lf 15704342580) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733373595) (lf 999900281742016524) (lf 121510733373595) (lf 121510733373595)) (lf 3211535)) (node (node (lf 8117414157133615939724) (lf 954848888547082268) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5570650179) (lf 12482953274) (lf 5570650179) (lf 5570650179)) (node (lf 9445746397715736690848) (lf 7453277321781414592534) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3506491)) (node (node (lf 1351717) (lf 102260353220648) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 704588) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030076604459) (lf 972888580924456992) (lf 61030076604459) (lf 61030076604459)) (lf 3539315))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 11611185285) (lf 1053947873035026472) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1117012562409111628) (lf 1663051) (lf 1663051)) (node (lf 131407546245323) (lf 828759099465662500) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 774704907278172292) (lf 11543085067) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304007577765) (lf 1116987273641639980) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912791167120) (lf 792723702625468452) (lf 114912791167120) (lf 114912791167120)) (node (lf 1153058410315186392) (lf 999906881764573252) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10256632915856606773254) (lf 622603) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 32439015923739) (lf 102260353220662) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253867210) (lf 972886380558991372) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178773)) (node (node (lf 4228128799) (lf 837755296490635292) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 123157785346106) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 999900282413105174) (lf 6913024035) (lf 6913024035)) (lf 3375425))) (node (node (node (lf 1597587) (lf 774704907143184412) (lf 1597587) (lf 1597587)) (node (lf 57727649128487) (lf 126450683002920) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921925) (lf 8486511196778003169364) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941739) (lf 855785095410728998) (lf 1941739) (lf 1941739))) (node (node (lf 1695919) (lf 1138740) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 116553870131252) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 118761215451216) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 1071984267011932264) (lf 1810621) (lf 1810621))) (node (node (lf 1515681) (lf 704523) (lf 1515681) (lf 1515681)) (node (lf 12685107373) (lf 119852807847990) (lf 12685107373) (lf 12685107373)) (node (lf 15101305051) (lf 8559982885914686996500) (lf 15101305051) (lf 15101305051)) (lf 3391773)) (node (node (lf 14966579351) (lf 900805693153017884) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 1116998268757835840) (lf 117111478853827) (lf 117111478853827)) (node (lf 15637979301) (lf 6272640667264605274138) (lf 15637979301) (lf 15637979301)) (lf 3195211))) (node (node (node (lf 13221601413) (lf 981870490002604060) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 94563100688428) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 15704342614) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 999917875672891430) (lf 1007699) (lf 1007699))) (node (node (lf 11879587985) (lf 1138742) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 109956934729780) (lf 35737416605713) (lf 35737416605713)) (node (lf 990909030104334484) (lf 7231817308207136849932) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105593) (lf 8560226107782356140102) (lf 2105593) (lf 2105593))) (node (node (lf 120409073901723) (lf 1117019159478976519) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575599) (lf 136347495612470) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195679) (lf 936849887495585812) (lf 123710025195679) (lf 123710025195679)) (lf 3195179)) (node (node (lf 15100813471) (lf 8634031075386093895708) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821735768226848774) (lf 954873077803089992) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777123) (lf 999900282681540634) (lf 131407277777123) (lf 131407277777123)) (lf 3408215))) (node (node (node (lf 1155211) (lf 1138728) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 8265042159511796252716) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 128658296356966) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 7453376415266868084784) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 954873081494143048) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 704564) (lf 3959873587) (lf 3959873587)) (node (lf 16711885001) (lf 972868788372684812) (lf 16711885001) (lf 16711885001)) (lf 3449251)) (node (node (lf 88521223397525) (lf 774704902915325980) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744801) (lf 109963645616186) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025212065) (lf 828747003898052630) (lf 123710025212065) (lf 123710025212065)) (lf 3424565)) (node (node (lf 2886000675) (lf 11543085096) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 9150593976835685220424) (lf 13490512069) (lf 13490512069)) (node (lf 57731273269289) (lf 972874287273082912) (lf 57731273269289) (lf 57731273269289)) (lf 3457383)))) (node (node (node (node (lf 286731) (lf 3187075) (lf 286731) (lf 286731)) (node (lf 30239724216359) (lf 116553870311464) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979623499) (lf 1117015860944044108) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 936849888569327652) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647185) (lf 109955995041803) (lf 647185) (lf 647185)) (node (lf 8707709976289488486564) (lf 9150566939844758159404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 118758396878886) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 999907981276201030) (lf 1007723) (lf 1007723))) (node (node (lf 1237141) (lf 981901273039798283) (lf 1237141) (lf 1237141)) (node (lf 105016045559979) (lf 12482723894) (lf 105016045559979) (lf 105016045559979)) (node (lf 999919527894007962) (lf 8781559983183671934988) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162391)) (node (node (lf 6375596059) (lf 1008892084880850972) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 9150639005135377612858) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 8560181045397803286550) (lf 1859779) (lf 1859779)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 85771235541020) (lf 1409392645) (lf 1409392645)) (node (lf 1333122667527872548) (lf 1035947767908483112) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 42336231399437) (lf 128657088397396) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943847) (lf 936849888703545382) (lf 16040943847) (lf 16040943847))) (node (node (lf 3288473613) (lf 109955995058187) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 128649974431796) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509879364) (lf 6272559594774731063308) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17248936159) (lf 972888582937722942) (lf 17248936159) (lf 17248936159))) (node (node (lf 972878685320429716) (lf 14630469643) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12684992669) (lf 136347495530550) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 7305631310497920057364) (lf 15101304989) (lf 15101304989)) (lf 3178785)) (node (node (lf 53330676293663) (lf 109961632350236) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111478853765) (lf 1053947873035206720) (lf 117111478853765) (lf 117111478853765)) (node (lf 127558517031076) (lf 828755800259641370) (lf 127558517031076) (lf 127558517031076)) (lf 3490125))) (node (node (node (lf 188423) (lf 1053928084040663068) (lf 188423) (lf 188423)) (node (lf 129205167022243) (lf 94563100704812) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 123159932829786) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 909828291207708714) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 102259682131979) (lf 1812111379) (lf 1812111379)) (node (lf 106114751783085) (lf 116553870311476) (lf 106114751783085) (lf 106114751783085)) (node (lf 65426780905495) (lf 972862191302819852) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018049) (lf 999917878088810570) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618172539944263818) (lf 16643981319) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 14630469686) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070879) (lf 7674728321559367811092) (lf 14967070879) (lf 14967070879)) (lf 3375405)) (node (node (lf 106113677893777) (lf 8634058096983858167836) (lf 106113677893777) (lf 106113677893777)) (node (lf 126457663258823) (lf 13422395464) (lf 126457663258823) (lf 126457663258823)) (node (lf 131407277777063) (lf 7453376403172240179226) (lf 131407277777063) (lf 131407277777063)) (lf 3440987))) (node (node (node (lf 1155085) (lf 94561624227851) (lf 1155085) (lf 1155085)) (node (lf 11068262641749675245580) (lf 981879282807177260) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 792710508485935116) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 8191264192615101841456) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836931262867980292) (lf 13422911560) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387172460461703204) (lf 1053962166686400564) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 50033349713947) (lf 7674611223571009454092) (lf 50033349713947) (lf 50033349713947)) (lf 3178765)) (node (node (lf 121506572230797) (lf 8486276978811053899804) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602264933595545760) (lf 1053944574500241466) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123710025113761) (lf 7453205264187376533526) (lf 123710025113761) (lf 123710025113761)) (lf 3359031)) (node (node (lf 15235063971) (lf 426024) (lf 15235063971) (lf 15235063971)) (node (lf 14564270279) (lf 136352864600136) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915977) (lf 1044936279357980704) (lf 136904835915977) (lf 136904835915977)) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 136347495530536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509461699) (lf 1117021358502264908) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071986469458690218) (lf 972886382169604132) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302673) (lf 116553870114827) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488437388) (lf 9150593961442522431532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933395) (lf 108864000188486) (lf 5704933395) (lf 5704933395)) (node (lf 1007709) (lf 118760813297738) (lf 1007709) (lf 1007709))) (node (node (lf 1777815) (lf 14227767307) (lf 1777815) (lf 1777815)) (node (lf 105015911211163) (lf 109956934729782) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869901) (lf 972859992816402452) (lf 6241869901) (lf 6241869901)) (lf 3293463)) (node (node (lf 10805829787) (lf 102265050841116) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 109964048269376) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 7010483408616565243930) (lf 15772442819) (lf 15772442819)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 900805696709787676) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1035951066443415592) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162629) (lf 1053962166686400598) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911023) (lf 1071957877524906022) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436219409) (lf 116557561364534) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 102260353220660) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 7453151215494289850380) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577847487) (lf 972888583340376132) (lf 16577847487) (lf 16577847487))) (node (node (lf 50031738707987) (lf 1053965467436007520) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356211759) (lf 1035944469373550646) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 972867689397911572) (lf 53332690034775) (lf 53332690034775)) (lf 3326241)) (node (node (lf 10625612834976808796176) (lf 981870486714155036) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 43435608825923) (lf 119859653066816) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029942616135) (lf 7453250302382673575962) (lf 61029942616135) (lf 61029942616135)) (lf 3342673))) (node (node (node (lf 1646725) (lf 5100601355) (lf 1646725) (lf 1646725)) (node (lf 8633913990596238000266) (lf 11543167020) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 128657491050586) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 972891880130478122) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 1053944576715079738) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 622644) (lf 97318457409680) (lf 97318457409680)) (node (lf 136904298930389) (lf 7231844329804901122060) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195139) (lf 1044953874765250640) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 85767007567900) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 15033172022) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 972888580119150612) (lf 53332689952801) (lf 53332689952801)) (lf 3506477)) (node (node (lf 15100813457) (lf 9150593952646429409308) (lf 15100813457) (lf 15100813457)) (node (lf 57729259987013) (lf 1053952271081717832) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266394278) (lf 8560199061995336056858) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244383))) (node (node (node (lf 81000834017446539126980612) (lf 954857684640038923) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068532859376786243596) (lf 1116987273641558060) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 101553310987325458780586000) (lf 101165137092630) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023655) (lf 891817192172601406) (lf 2023655) (lf 2023655))) (node (node (lf 117108525670547) (lf 116557561364556) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 15033172020) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 882806691430170636) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293453)) (node (node (lf 6936696433977169445004) (lf 864776894657495068) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4765294659) (lf 116560715481146) (lf 4765294659) (lf 4765294659)) (node (lf 8302034753247350751392) (lf 7010510428015306260502) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359035)) (node (node (lf 12013887651) (lf 128649974431784) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906181) (lf 1053958868151468108) (lf 128107668906181) (lf 128107668906181)) (node (lf 61030211084363) (lf 7674737335355692335136) (lf 61030211084363) (lf 61030211084363)) (lf 3391859)))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 15436464295) (lf 14227767336) (lf 15436464295) (lf 15436464295)) (node (lf 1053955576127045770) (lf 8265123246295321624660) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 972870989140803622) (lf 1941613) (lf 1941613))) (node (node (lf 1433739) (lf 119856096297012) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 136350985551916) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 936853184352747582) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 1044949475108126800) (lf 2105565) (lf 2105565))) (node (node (lf 14563942549) (lf 119852807929867) (lf 14563942549) (lf 14563942549)) (node (lf 855787295844155546) (lf 13422362678) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321693) (lf 7305604288900155785236) (lf 6510321693) (lf 6510321693)) (lf 3244315)) (node (node (lf 10671579287) (lf 8633941003393546321948) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 1008911876090331200) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906660517) (lf 7674566195271317061658) (lf 15906660517) (lf 15906660517)) (lf 3342663))) (node (node (node (lf 1351813) (lf 954848892238331932) (lf 1351813) (lf 1351813)) (node (lf 102816082665643) (lf 15704342568) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344237589254090412032012) (lf 15033172054) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1007735) (lf 972888581327110182) (lf 1007735) (lf 1007735))) (node (node (lf 14026940557) (lf 119856096297014) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 954868679756480564) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 972859992279531532) (lf 119311307415701) (lf 119311307415701)) (node (lf 140753999085758) (lf 1071975471724216388) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 120407194837147) (lf 1117015860944044039) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893935505438) (lf 119852807929910) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232909938767) (lf 828759098391920660) (lf 52232909938767) (lf 52232909938767)) (lf 3227943)) (node (node (lf 10805829789) (lf 10469605404) (lf 10805829789) (lf 10805829789)) (node (lf 47834057990211) (lf 126456722931776) (lf 47834057990211) (lf 47834057990211)) (node (lf 108203214782563847118798886) (lf 7453277323980437848090) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473749))) (node (node (node (lf 106507) (lf 119856096297000) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 9150422824656682041388) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 9150621011627589025888) (lf 16040730831) (lf 16040730831)) (node (lf 991349) (lf 999900284157935664) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 981890277923356683) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1117009263874179124) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 972865489837752332) (lf 16711885013) (lf 16711885013)) (lf 3260675)) (node (node (lf 10478164982626875818004) (lf 1053928081825529884) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691389105) (lf 1117019159478976566) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600452128) (lf 972891878654083092) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3244337)) (node (node (lf 1335331) (lf 136349911810076) (lf 1335331) (lf 1335331)) (node (lf 1477224663142154308) (lf 119860189937736) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9076870067985174806694) (lf 7453232291282698944544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440993))) (node (node (node (lf 95118293049477) (lf 981879286095626284) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460059301) (lf 9150539918246993887276) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573321) (lf 909811795379175450) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161204) (lf 1044939579503476798) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 117108525670533) (lf 123151745384459) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711688377) (lf 1117021358502264884) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 1044936278015803404) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 8117414155484147122316) (lf 85767678754844) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6644392003) (lf 8265123232001670463546) (lf 6644392003) (lf 6644392003)) (node (lf 9445746396616225063072) (lf 972874286601994262) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3522875)) (node (node (lf 29140078338083) (lf 1053944574500093992) (lf 29140078338083) (lf 29140078338083)) (node (lf 14564335817) (lf 136347495612492) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133265261609034) (lf 972891879459389472) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3473785) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 12885426216) (lf 94569074278532) (lf 94569074278532)) (node (lf 50033081294923) (lf 1035951066443415628) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407546245291) (lf 972874287541518372) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 139275) (lf 11543863340) (lf 139275) (lf 139275)) (node (lf 103915728511117) (lf 8486484153190006341676) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329751184) (lf 118758262661156) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153058410315186360) (lf 1044942878038360132) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10256777031044682629126) (lf 1138764) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957909034) (lf 981886979388424246) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999920078253867162) (lf 7674755338759085572108) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195157)) (node (node (lf 6375612447) (lf 900805692213346332) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 8634112156672061128762) (lf 15235326147) (lf 15235326147)) (node (lf 7181459491) (lf 1044936278686892054) (lf 7181459491) (lf 7181459491)) (lf 3408193))) (node (node (node (lf 1597603) (lf 85765396856843) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 704552) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162635) (lf 123159530176596) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906726061) (lf 882806693175001126) (lf 15906726061) (lf 15906726061))) (node (node (lf 927837191354318986) (lf 102258474139659) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 7449600047) (lf 5771804724) (lf 7449600047) (lf 7449600047)) (node (lf 51132995624981) (lf 1044949471014486096) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753327849660) (lf 972885284402790462) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 1777825) (lf 1138774) (lf 1777825) (lf 1777825)) (node (lf 12685107357) (lf 123151745384502) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 6272613642368306118676) (lf 14832853205) (lf 14832853205)) (lf 3440925)) (node (node (lf 14966841503) (lf 8043681221830785957916) (lf 14966841503) (lf 14966841503)) (node (lf 13490495683) (lf 8043735284817523802176) (lf 13490495683) (lf 13490495683)) (node (lf 15906414757) (lf 828753601236353050) (lf 15906414757) (lf 15906414757)) (lf 3244363))) (node (node (node (lf 11074183301) (lf 1008892084880637963) (lf 11074183301) (lf 11074183301)) (node (lf 102816082649251) (lf 1053936877918650412) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 16643981398) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 1044953871946678310) (lf 1007667) (lf 1007667))) (node (node (lf 14027071633) (lf 136348770959414) (lf 14027071633) (lf 14027071633)) (node (lf 35737416572945) (lf 1008916274136809524) (lf 35737416572945) (lf 35737416572945)) (node (lf 990910679573102740) (lf 7305604284502109274124) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2105569) (lf 8781587036667273412678) (lf 2105569) (lf 2105569))) (node (node (lf 120409073868947) (lf 1117019160754192486) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 1008926169741606966) (lf 12953575583) (lf 12953575583)) (node (lf 15101321423) (lf 1044936278552674324) (lf 15101321423) (lf 15101321423)) (lf 3244331)) (node (node (lf 10805813393) (lf 116558702215196) (lf 10805813393) (lf 10805813393)) (node (lf 113263121064130) (lf 981894675969966152) (lf 113263121064130) (lf 113263121064130)) (node (lf 128108608643271) (lf 1044936278955327514) (lf 128108608643271) (lf 128108608643271)) (lf 3424599))) (node (node (node (lf 1269899) (lf 136348770959400) (lf 1269899) (lf 1269899)) (node (lf 59926672416805) (lf 109962706092076) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040714439) (lf 136354877866086) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 972886382974910512) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122323) (lf 109960491614280) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824099) (lf 136347495612468) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454554312) (lf 828755799320117260) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3514795)) (node (node (lf 103914654638235) (lf 774704903586414620) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115557171361) (lf 102260353368122) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025179345) (lf 7010456384819777716246) (lf 123710025179345) (lf 123710025179345)) (lf 3473717)) (node (node (lf 11208532131) (lf 1116987273641295912) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013063) (lf 126457259802696) (lf 119311039013063) (lf 119311039013063)) (node (lf 66527500509225) (lf 891813892027105312) (lf 66527500509225) (lf 66527500509225)) (lf 3359083)))) (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 5771984936) (lf 56628540153895) (lf 56628540153895)) (node (lf 99739700883462732043010058) (lf 15435874380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 118759605174308) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385035) (lf 109960491499572) (lf 385035) (lf 385035)) (node (lf 8707655931444491223180) (lf 8486511174787770613804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 101166479269930) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 1044943977549987910) (lf 1007707) (lf 1007707))) (node (node (lf 1319063) (lf 981901276328181844) (lf 1319063) (lf 1319063)) (node (lf 103916399583387) (lf 1116994970222805046) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810525) (lf 972891878117212172) (lf 1810525) (lf 1810525)) (lf 3211543)) (node (node (lf 4228112407) (lf 10469425180) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 136351925076026) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 972891878788300822) (lf 1859747) (lf 1859747)) (lf 3522881))) (node (node (node (lf 2483134469) (lf 837755296490422283) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1053962166686400552) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 9150639019429028773972) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 118759605190694) (lf 16040943823) (lf 16040943823))) (node (node (lf 5435957261) (lf 5100716039) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 442420) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509879316) (lf 828743704692031500) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248936127) (lf 972891881472655422) (lf 17248936127) (lf 17248936127))) (node (node (lf 1269787) (lf 14630871130) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 116554004594742) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 7453205263087864905748) (lf 14832803997) (lf 14832803997)) (lf 3211553)) (node (node (lf 53328528777233) (lf 9150485866255372320796) (lf 53328528777233) (lf 53328528777233)) (node (lf 13490495621) (lf 12885606464) (lf 13490495621) (lf 13490495621)) (node (lf 129757540286628) (lf 7010528444612839030810) (lf 129757540286628) (lf 129757540286628)) (lf 3178833))) (node (node (node (lf 319495) (lf 10469212171) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 94563771793452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 9150593986731289870426) (lf 5302214727) (lf 5302214727)) (node (lf 2023651) (lf 999900283755282474) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 954865381221548043) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 119852807847988) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672326) (lf 8781343810401557757964) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248821441) (lf 1044953874362597450) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618171440365453450) (lf 16643981323) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 1117012562409111606) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 972885281584218132) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391789)) (node (node (lf 123705863938193) (lf 119857237147676) (lf 123705863938193) (lf 123705863938193)) (node (lf 126457663250626) (lf 954873077937373256) (lf 126457663250626) (lf 126457663250626)) (node (lf 135805324288199) (lf 972886381498515482) (lf 135805324288199) (lf 135805324288199)) (lf 3473755))) (node (node (node (lf 42334217805837) (lf 837764092583575563) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532859376786292772) (lf 1008900880974053420) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523156041) (lf 936825696562053132) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986667575) (lf 8781560002974881234992) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046450943836164) (lf 1117002666804314119) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1387172460461703188) (lf 14630469684) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357961290) (lf 828759097855049740) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195149)) (node (node (lf 103914654638221) (lf 8633850931400998748188) (lf 103914654638221) (lf 103914654638221)) (node (lf 9445602264933595480224) (lf 12482871354) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709890896033) (lf 972865490508840982) (lf 123709890896033) (lf 123709890896033)) (lf 3408183)) (node (node (lf 11476983971) (lf 136347495333928) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 981901273039798348) (lf 15638012103) (lf 15638012103)) (node (lf 16712016073) (lf 7453340377673756033056) (lf 16712016073) (lf 16712016073)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 11678310562) (lf 116554004594728) (lf 11678310562) (lf 11678310562)) (node (lf 129207314800843) (lf 16643981388) (lf 129207314800843) (lf 129207314800843)) (node (lf 1071986469458493610) (lf 972891879727824932) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433745) (lf 116557561364532) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 126455380754476) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 114361558327376) (lf 6107619411) (lf 6107619411)) (node (lf 893021) (lf 999910180299456586) (lf 893021) (lf 893021))) (node (node (lf 14564139159) (lf 14228217940) (lf 14564139159) (lf 14564139159)) (node (lf 102816351084699) (lf 981894675969933366) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869853) (lf 6272586620770541846548) (lf 6241869853) (lf 6241869853)) (lf 3326231)) (node (node (lf 10805829783) (lf 864776895462899740) (lf 10805829783) (lf 10805829783)) (node (lf 42336097181763) (lf 9150485886046581620800) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772442787) (lf 7231844337501482516506) (lf 15772442787) (lf 15772442787)) (lf 3227973))) (node (node (node (lf 4630814725) (lf 85767007469579) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 15033172008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 14630469718) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 972885282792177702) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187981) (lf 5771804683) (lf 1187981) (lf 1187981)) (node (lf 12819226791) (lf 1035930175722176564) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530389) (lf 7674512144379207122956) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577716415) (lf 972891881875308612) (lf 16577716415) (lf 16577716415))) (node (node (lf 85231410240267290920763402) (lf 15033171975) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211743) (lf 1053958868151468086) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034767) (lf 828753600833699860) (lf 53332690034767) (lf 53332690034767)) (lf 3227941)) (node (node (lf 10625756950164884652048) (lf 1008892084881031196) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 47833655337027) (lf 9150566950839874437184) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616103) (lf 7674611231267590848538) (lf 61029942616103) (lf 61029942616103)) (lf 3375445))) (node (node (node (lf 1646737) (lf 9328754728) (lf 1646737) (lf 1646737)) (node (lf 8633913991695749628042) (lf 1116987273641377836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448523) (lf 9150639022727563657306) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 909828291610361904) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 12483387450) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 136347495530548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272277) (lf 7305631306099873546252) (lf 15101272277) (lf 15101272277)) (node (lf 3219847) (lf 1071975472529522768) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236557) (lf 954848888546983964) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 1117015860944044086) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332555735073) (lf 8191264177221939052564) (lf 53332555735073) (lf 53332555735073)) (lf 3522861)) (node (node (lf 15101075617) (lf 8634112140179386712092) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874311) (lf 13422477384) (lf 57729796874311) (lf 57729796874311)) (node (lf 8781695141208057757862) (lf 972891879056736282) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3318163))) (node (node (node (lf 81000834017453136398098442) (lf 954857688331354156) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 954857684774584364) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 118757323137046) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2039929) (lf 909831590682116158) (lf 2039929) (lf 2039929))) (node (node (lf 10537312389) (lf 9328836684) (lf 10537312389) (lf 10537312389)) (node (lf 11437512784544503578662) (lf 1117015860944044084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350219) (lf 909828289194442764) (lf 122610379350219) (lf 122610379350219)) (lf 3326221)) (node (node (lf 8117288054694580748428) (lf 900805692213329948) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 5033730115) (lf 1008908577555529786) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005191840) (lf 7453232285785140805654) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391803)) (node (node (lf 15235113123) (lf 442408) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 14227767372) (lf 14564270277) (lf 14564270277)) (node (lf 59930565173323) (lf 972886381901168672) (lf 59930565173323) (lf 59930565173323)) (lf 3424627)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 126455515504802) (lf 1117009263874179112) (lf 126455515504802) (lf 126455515504802)) (node (lf 1053962173398212746) (lf 8634058127770183745620) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7315742797) (lf 828759099599880230) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695883) (lf 128652189450292) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 102258474139700) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 118760007491646) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 1071971072872398928) (lf 2105533) (lf 2105533))) (node (node (lf 1515669) (lf 119856096297046) (lf 1515669) (lf 1515669)) (node (lf 846779546229620890) (lf 1117002666804314166) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241820749) (lf 7453178241490100633620) (lf 6241820749) (lf 6241820749)) (lf 3277083)) (node (node (lf 12819095707) (lf 105563585773596) (lf 12819095707) (lf 12819095707)) (node (lf 42336097181701) (lf 1035933474257207360) (lf 42336097181701) (lf 42336097181701)) (node (lf 15235326117) (lf 972865490777276442) (lf 15235326117) (lf 15235326117)) (lf 3408201))) (node (node (node (lf 1613957) (lf 85767678558219) (lf 1613957) (lf 1613957)) (node (lf 129204361732267) (lf 1117021358502264872) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939109294114947084) (lf 1117015860944044118) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974947) (lf 972891879862042662) (lf 974947) (lf 974947))) (node (node (lf 1319057) (lf 123151745204235) (lf 1319057) (lf 1319057)) (node (lf 35737416622125) (lf 12885426228) (lf 35737416622125) (lf 35737416622125)) (node (lf 990910679573217476) (lf 6125012663782550487052) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140753998954686) (lf 972888583474593862) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 102814874558611) (lf 1117015860944044043) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 123151745466422) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913148743045081579550) (lf 7453277320681902964756) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309863)) (node (node (lf 106113677910173) (lf 1116978477548535836) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630151012419) (lf 128655746220096) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214755541699262988326) (lf 855785094605422618) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490133))) (node (node (node (lf 221195) (lf 123151745089547) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 7822284272944942678060) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 128657893703776) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 1044936280431722544) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 1008911876090232843) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 119852807929908) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930377) (lf 6272631652368769122316) (lf 136904298930377) (lf 136904298930377)) (lf 3285391)) (node (node (lf 10478164982626875817996) (lf 10469310492) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691389089) (lf 15704342582) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401323032608) (lf 999917874464931860) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3309873)) (node (node (lf 2617548835) (lf 94561624227880) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 9150566955237920948296) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 972868789714862112) (lf 1908841) (lf 1908841)) (lf 3490145))) (node (node (node (lf 6346382602072256233604) (lf 1008900880973791243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 1035922479141011500) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085524113) (lf 118757591572506) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307144808) (lf 891820490707484740) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 954848892909928580) (lf 123154631229516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644571321) (lf 16643981364) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066907) (lf 7453340366678639755276) (lf 122610245066907) (lf 122610245066907)) (lf 3260687)) (node (node (lf 8117414157133615890572) (lf 1008892084880834588) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97322144410151951708749891) (lf 8634058113476532584506) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859683) (lf 855785094336987158) (lf 1859683) (lf 1859683)) (lf 3211583)) (node (node (lf 29140078370853) (lf 12482723880) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638077641) (lf 1008926169741606988) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133265261609002) (lf 1044953871544025120) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p31195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x62c02782f51fdd01fe6d4807f016237740938e3c80ff35dc026818b1c360c0c05b829d0e36054c381807f04b21d1c3a287fd101e1c443ad8fef203e04946ee835105951c6e6bb80d1009a062c1818061026e1c7438d87fd101e1c443978fef203e04948068ddc8df7019412c808280ff0184032823b0472078412c807f1c0502463a387450ffa203c38886fb0122041a812c0cd1a25024629e8090a0471c7c11d4fe3864a0c7238fcfe30e3d408634e86a506d5407e71582f51b0140763768719901a1c62082c0cb02093bb60f38eec832f065c0534fbb9f7608ea77dc0691df5406e01e8058a03311942ee46ff8dfe02427fec04f1ff9405e270857ca02b032422c80a6a027032422d80a6a023008c085500f9f5a01d2385c7ef0e1540361a881b49eef02f40bf46f981223ddc37c500b854208423d2c80f0f491d7e048875f020d108e0358422a013026405282d4a00f026416c500584b20b52801c09501420b52800c33103693e2e37c80908feb3e2c1094781902a1fd4326448987ce122219dc30306751b5e3f787808377024436b81ba9fff0d3c12c82d09ffb03440c4806106060bd409b8fef1f361c727c7c37508921b5600980911f1e1b527fdc7d70e953e4e0348f929e2315542258f108f2f1ff43cb479d8f061e727fcc35d05b13eb67d680909fef010c13f8ff583d2081a7f9c6fb01213e4618180911f2204da788c09108f63c4437c4ff181760b427f7c0d1020908d618182349fdb144424b853509e13f860508fe09fd7018411a4fe98e82201a7f3c2c306ad1dde40a87769fcb3e6c3984fe38fde1d227f0c09505b13f7e05d8fce8def1ed43c186f69fbb11647edc381078d3f663a587d70de93f5e15582d89fab09641654fd380ca02ec141807e9fa3200c3c446e38dc61ed27e7c28305a93f3615582168cf719ec7e5c699100220544094fc98ece1d063f887408dcf1b9c3df47cb8916156a3bac8150f951bae37587749007201440147018e0202423dcc8150f713f1e33082e105dd3f160e8836e9f870b841764fc188ba029a7dfc0b70e053ef611b8fbb81223e3c3a24743901a1d0a7dcc7fd0e793ede40f8774883f01ac20f4fb58cc20bb47bc867a9f431d147d082c88ddf203c3774efd8c9a1a6477e87f280ff010c03f4fb3901e1d127d8c1d106e13ea60278fa89f5f06040ab809100e63eb637c880d0dd93eae056826505911c0e032803900fd1b8e04886e30e051bf637e80908f331ff43cc4fa983ca084a7d3c0d10dbd3e9601e8f1a9f471bbc7d0c80f0eb53e7e22b80a69f3b1d7c04846df8dbe02427cdc7fd0e211d7e38887fd0df91b7e36f86fe8dc3024438082cb0dc21d7a7ccc80d0e191b4e02686d29f2f0adc10b47138fde1c7a36fc6df0e260412040c06501013e560c481048e77203439d4f9383d2095a7c8c71b1f1f203c37d4f878e5a06da36dc34f088a06d404886d79f0e1cb20a6c06702991b4e06880910df21bec37e86d30dae1b6c396871b0e2206dc09c8535020d3e363978707901e1c1a7c4c0691f111cfe370873e8fd320543f44f8b8e7e024437087009f130acc129415180ce0542108c1e50421054606d81509f0f203437c4f8583ce085a7c1c38107953e0600d8027040d3c2e01f8f0a9023204434c4f7f81820b527bec06702a11dce23285728dd31ba43b94f659eca1dd20f9c1f103e6196a7bdc5ed0d091b9e37388089eaf3d5c3ba4f7990021d8e40a87628dcb200c372878906a53dde36987af08ed133e33583bb099d3dd63ef86e70f1a0d523c2c1ed00511bae375878506a93dce1aa82f91ee31e143b6c81f0ed93dbe1078e3e9edb15647b5c7b9102a1f6a7b4c1b106a93d9e0e380f902f11d963b283550dca1e227b2c81f0ec13d8e1778f258d323c943b2467d8cba19f27b0c2df041e0bda3fbc7f70c991eee40287ba8f931f2440f87229ebf19c435e4f5d8fa21f843bd4f5b8f6e3d6640f87c89eaf207c3ff4f5583a215f23e1c81f0f853d4e18d831d05ce09427a8c7271e9f20143b24f4d83ee0ad41284f4b86561a9a7a4c2b3049d3d1e15882509e8b19e47a1c5590917200c40287dc8903120404c848a9e8316a435084be9e7f1b143434f3d8cbe123c2564f3b802e00941d94f3983d607a418f4f3786360c7c03481e90566094279ac1e904fa093a799c34306353c3e1c48f0e9e630c9418f4f2f812a3cb604c854e9e571b24794c3290d4d173e3f787128b8f171c2e7865a9e4f027c0144f25900a205a0f6c1eb03da196a791c45f078d3c8654e8325171d3c7e23480a69e3b066c2a74f1b87fe016278cc6710d113c5e22d84889e2b030402c4f1387f20162788c80d0f5d3c3e035845f08353c362b8856f0d4d15ae2b585630d4d3c2603583831e113c2e06183f300b13c2622b841a9e0f11641f583c69e0b1a641a98813102a1e1a781c5150d1e103430f8f0189de3bfe34c87c91dfb207c40846078c0e3bee15a82529df307bc12746018d1e187c206860084df09bc77bc6990ea61fc440c4ef58d1e145420684f49de711f423f80a69de303840a54eef8bb2174c776c2b9042d3bae32e85e70cfd3ba632e86690cf93b9e24d849d00513b9632e867d0c860bb2771c69105ca0cc4183421f83de0ac410f4ee18a221a3c29a849709dd3b762398edc9dbf083c11446798cba19e276ec3bb07b5) (ReplayFast.packedGroup 6 0x38f2819c1e5016206a414d880f1c7a40c60958d089c7b097471e502988b20f1a7f6c7050e5a03b40da82ed0ec61e1c1a94fe5820e3b3e2e780129cd704a47354e53817a05cc0404d5b9f6e20426abc38107651c466ab880d0e2204ac6e94711903e1c4401c80b71ab6089402c812b07fe3b3a388c7111aaf04ac73547118e2220360958e528e2300e405b80610532355c6d48dd1009e079405a8059024a044c6cd8d6903061c4411b880d1f6608947f2480d816a20327f2cff31baa11241f78dcc9aaf0a640308039016e019403f881f1a5e013c0f280b1023e04ac81481810e923ecc38987331aae3fca768cd2f103e079401c86fb1d9b02c44064d5b816e356a765cf39040d356e03f881f1a5e356c05880410df63f926adc0b703ca0a6401c812b205202c40c0804f053201843a48fb30e261ccc7f984451aaa055406681b70272154427485371d96153c7664d578302355c0aa80cd036e04e427485371ab63b2e0d38ecc9ab7154422280a70576356c2268ed09ab7153c7654d57888a354c225844d1aae356c0d38feca04f409c1a6502f8e16004a816c381079d40ae38f830106991c7e09b871f047540a637d82369be711246f9502785761aea6fdcecf0b723afa1e1c375078534be6978de9025637ea811c0a50699403e01c80809a5f049c0928e94851f3364407828f1a5d402e12e880c851f00b4038428b851e1a8c1454fef8172020a7f6c2bb014d3f960f2880d853220327eac7611eb213ba7e1c043017a0202003c071000e08da7d7c0d103021bb437987190e6604dc0da83011f4b0d3c1a64fa1817a020a7c5c62705213c6601781e11c7b01c47ec8236903f38ac0958e3c870f1a643c78354870b0e1c1c2865a903b010c05c80809037113423b48198d8a3c6240bc2f7102b1db43b0480d9f4208da402c7370e8d1fde0ac87f68ffb204c3ef85588ff71a0c2f847f7819a1d2a048c19101211b4e0c686d28feb017480747f1809e1fd23f7c0ab1f5d1d2e151874a846b018411a410583060412301c68d0c0517fe34685fe8bfb1a342fe44f38d1e13ca277c68f09dd04de02f813680eb017403a423780c208da09cc05f02710f0e02883c280e30174038441180c610421e0c05107810f1602883c4842b013c10a4213809e084a083c04d020d04260268108881f018c207407380ba01ca03bc05d00ed0bc633082f085df198417742f38cc20bca259c65f096512c632f84b0895f197c25742ed8cc20bb211dc06104750c1e348830689eb1a3c27a44f18d1e13c2185c69106150c2634883088cff197433f44ad8cbe12b23f6c8050fed1f1e40287c68ee320143b847e1902a1fea3d4c8150f511d3e40a874e8e4b205439246d98ffa1b6239bc7fd0e6d1c263fe87088f4720347c546d1901a1b423c8c80d0f451e3e3c8878e8efb1e443be476b8f221daa3abc7910ead1cae3c8872a8fbf1f843ef47d18fc21f423dfc7e10f7d1eb63f087ac8e531f84394437f8fe20dfa3f3c7f10fd91f963f887e48f571fc43d547a18fe21e8236ec81f0db91ed640f87e68f071e0c3da47338fde1cca34cc81d0d31204e40d86988ff7204c34c47f990321a623f9c8170d3119363fd864c8f271fe432646dd8fe619321bfc79306fd004e36e80128db31b6400946d18da2004a7cac04f20153d9e068804d1f293d362978f669aef06046bb4f498cc23f0a7a3c68f1fd93cd60348f4c9e4701a47a34f1580d23d2277cc0691e693bc60258f12883701ac20d408580ca0212041c06501051076035841c884301ac210425780d2095a127c069049d0946034825084a701a41294e1b80d23be212ac06904a9181e03486069c07019c778414b80ce052a0a4c0670291053e033814e9bc30e247914ddd807a3c526bcc0c31f4905de36386a680ff01fc0bb81131ced35de02f80cd02aa04da69cc59500511d6e13987538ece1d163f8875282ef01fc0bb81131cad05de03f87450eb634e20bac1770d4a05d269cc1131c991d6e087875a901f203c0ab81551969203e66c81591a5d1d6e3ad87d7822637023adc1e5053a1d6c3a580cd0eff044c0868d428eb7044c08687599bd205546a1474b80c2062c1819023026d1d160898e2a80ff01fc390473d9a92047c73b47219cee04ac7564711807202dc37d4211824a39da03fc07f1b7a38847248d7b00be0c0c15281e50e2101fe03f82110e4236d46bc8ceb015a1d146f0835102ae062c1658fe503691c8614e806103ca1cf46b48cbb03160c0c056825d04761d2c3eb86f50e4236040928d6d02ae01c400281368e7b0794030829d031e0bd43ac8cc904ba08dc39e87468eb30794030829d06061c4611d870d8e8e08e63fe87110595084614e8e1b1b5235dc671806103160c0c068825d04721d2c3eb8721026e055c0ac8ddd023234e203fc07f042236d46bc818b016e0a74165870d101a1cb43ac87451bc202c41a881b502a63f543814745824a3932108c2111ad20cec3a280b11b351d1617a818f03ca0a7419d8d9b06a21d1439ec7fd0e7a37023a2c061016e1cc43a381b5046e054c12c87028e7b013c38881050e37047c68f433b824a3702108c1e500c2013c14e818b060608ec3a387450ffa203c388873d0e5e1dfc38d80b10eb60bd410882c706751d6e6c081251ad91c6e0c582cb1b0204946b68351036a055408f8d128597)) (q (ReplayFast.packedGroup 6 0x96411b87471cee08e46c0480d9ada055468947439a9205546f7472d892213ba38dc0bb0fed001e00386db901a3932369c44b0f450a3e04a834c81233dc41a94007903e00140038091051d0efe31786ba851f0304156828f05b10cf67378d9a851f0d746e040918182024210ac21505a10246156809100da39bc14781a302260cf40868175077e06046f443bf85421c6c0f28061009e382c6f483bf0e5a06d41a782d104b2399411b884d1f66029c2228ff2877f1d0c63e433d82260cf2147ce6f0542079402783bf051e0cf438d86db034e36047058ddd1bd23a54150806107da3a5c74484550da51bd67cc8f868db739bc02781e505420efc147833d0e361b6c6c08015003e0ab415081e501a21c7c1808e0b1bd2081c12c82370e921ccc71046db877e0ab415081e500c2013c05384451fe63ecc11d83010db511c62c585a8867b055c6f4428f80da0ab4030835d023e0b444078259046e1d247d98ffb0e663fcc37a828f00e201dc0db802d006211c46a58f0b1aa5076e0ac81191a85024615081e5067a02440ed8cd9030204344078cb5019a1c7c1808cf703460ab41ae834c83b7068c15682a103ca018402780650226029c2228de90302076c38086ff02a63fec39981b51ffe08da048c2a103ca013c1df8c7b197633dc06882ad00c20d741688259046e047c407871f01220c047368d0a98f70efc7358c7b1b02019415682a103ca018402780d10e3e0c0436d81a71d2e024463ed005046d1b6e1508061009e1b6c6f44c7b9cd61c5236dc0a70db60d3238acde902aa3a540908d4281231d2438980d1012204e21dfc181031235b219ec10f067a054c1bf81251b010dfe0cc8361055a0a840f2818901a240aa19ec199055a04946c082a103ca013c0c481db19ed085612c823683b701840328fbf014e09642228fbc800f0014060881f000a076c6e4877f067a332419d8d9b030a31f463d82a103ca018402782f50422347c016815b020a032c38787150b9e004c37787071f661cfc37f800700e603bc10a82630a3e0e6c2498583077e0dfc3fc433d8efe0cec6cd833d1b461fde01c828301050cf617a872102a60cf43ebc2a103ca013c082803301961c3c38a87071f661cfc076823703fe3e52390c2a103ca3efc12c82370e8e3e6c390877f8fae35a2390c04f05ea041419ecd1f0423047c6e041db903e076c1088369067a1c8239ec5110fe50cf60f287f71ffa0cf21b4c06d054207940ab880f1bde0c0c11d87471f360b2c0868d6c84231b5c1b482108e1b0abc16a436983ca1fdc7fe83688daf05642b8c21105420794181823b0e8e3e6c1658369821e046468941db83b6207c39081e50e963ff4066833d8efe344c08f8d80850f39dc0f2874b019a350a0edc005103e076c2b882a103ca0a1c16c81e50542054c7df8259046e1d2436b8369069e0cf46f781550e790cf61508303067915c60a9881f054215b60f2856d19fe0c0c11d87471f360b2c0878cba8adb0a840f28fbf04b208dc3a38f9b021e049473b82cb1b01076e0a9881f03b60a840f2856d050f0a1c67f456d82a6403a1b4c18b030237ba143c80f0606043411d870d1975076e00282a103ca013c1b48287000a0abc05081db0ae215b43604287800a0abc143900f1d990a1e0028eab1a0e3a04181810f024a0a1c144901f063a39a21b4c2cd06d23efc67b4ecd80c233fc6868303031611347dd4e819f7e341a737c2ad06c20b62736c1a7069939ae1ae82ad05b139a630b8b0a86830d040534e65850a1c4272bc2ad034e404a71ec2ad1fbd34fe0d38d3e900b078411b8805040138867d281b480ff0dd41e04005800a01fc72b40d381a6042a6f1c1b700e61cbe377872e80ff001403f8e4c9af711941e74d3f85763c7a697c46507991c462c586188df71c24378407f800a370440f81e5053601fc12e82371ff61bd43a48733015a018402780051a5e06040ab9035036e1c0403b80310aa211142388e811d26030c1f9848280ff00146e0800500fe33da1dec465078d01fe00283bd00fe048474a407f807202dc40f80051da201fc112803500b23a641fc8e80877b0014388853d007202dc697881f000a1bec1de4711807202dc69781810162207c0f280610536013c0028ed100fe088411280cd00b2382c74c83ff1de20fbc7498e811f1e3a2229ec10d1b010ef602780b100c2060414d81e5046e3ecc7f984450e8e3e6c06881070db20ef41b98e89078e3b341f782251d3101fe6a1800580fe1c440028e491cd6047c6788e21054236f46f1815701561c6c69f802d1c420a840c081e5019a1c7c182805f009e0cbc7f68f990e321b443d181390a7a041c0898d7a8a7b0dcc1de853d1cca39b47838e690d721134737471b84be3c62002c711103e34bc002829b1b6a33240f2871b0162056c0168e3ca0670b84183500b9e923d94183402b886e01ca002c80d03ca060402f80b10536013c8058225206e00ac002903304ba055c01682370e923ecc7fd87331fe61bd40db807708e2047c6a98d592063030c78d4005809e0a6c0f29037000a060402f80b1206209740ab82370e8e1d247d98ffb1f361c4c3998ff30dea041c09c81b700ee024424b851509de11c481ccf590fb2156281bd035206140ce0898cbaa01740cc08f81e5201600b4818500b8162402c65a5033823e40ca81ac0b102ae) (ReplayFast.packedGroup 6 0x22763b5880b0cf9217626984be90af0b7c17748239046235a205c32b00ca019c82e4407880e102c36a482385fa2544032806900ce227483d8cdf10460494656905320e6217442b813100de330266fc01f04b20054103907d00d2019c66f8da0a0fb07fc092811f195a20a266fc12519bd230628786910cba230433489010c461c8283dc23300d601a40f2894aa0f33c947a44dd9a0e624ba66fccdf10a1349e41c813111f5345e40087631e91334603580670a861422656c0691a2e32b40ab81591a4d32b668b806500d232b40aa8cd099bf01940348cdf02ae3762495c92b1099417629681d102f5411603580690c42417244ec32b00ca019c0e4817502f6039407c850f0a52225c7e387690ed61efc44e88f520ee23ea44ec6910cba41e244bc6910cba224c44b889d0c46411283cc6230d3141de24884aea0eb12bc24888bca0e701ac033852720cd41c628d87f2a0df1034301506d895e41ae17790698ed61f02833c4990a15419600a801f040d418e04d801d0215356e08082f88b8b171432d4c798d2201a4033830b18f2356a68bc06500d2019c6608d9102b6345a830c29120bf027404982d8901b20342ff505d83ca2402495c1311255227e34887e090d721ac310889ea0b7252c3108886a06b1a4481a50578cd2415a82cc7770edd40fe3b5903ea0af0be433e90558dd2202a829c01d002a03fa828c8091dd1413e03580690c420794460504d85c23d8a825c06500ce14b40e5817aa0931b9c2574ccb82b605546655047813a024c16a50458922344e68987f2a087394c25650418d4a0dc281fc80b0cf140f60ac8cdca077011404150378cc21d8c3f0826b05e540d6310823310223edc183502b83ea07dc32d50258cb607dc18f501f9f420cb404050158192121a802c04f03be1b427ffc0bb04f2020a7fec199014d3fee0628ff98336029a7f6c46707993fae15482d49fbf11642424fbf83d2093a182c691060a1e027ddccfd005a351a658c429084a32c27dcc65d1f673f2c7744fa98836186a7d2c4eb081d3e7612e80711fb23faa7cac7df10253e4603482b3014d3e3e06f8f7c8ebf01343af4f87809600a27a0c6c70d753c6e052809904323c6600c80589e27067406dc0db021504260c18f9d02113bc60cf831505660d3216dc3151e290a2614480bb01050b4e16d809705a53b467a787889d9b15dc2bc84e109093afe24784ae9d5b138c29685769d5714ac25f4e9781aa0522749c4bf1d1319542d44e81893212fa73bc2b51df139be05e84869cd70bf43444e698cc21fe2732c0451caf0e0c1d94e538f7e204a71ec5110ab5388629384990981382e24c84c49bf7050c0be4def8756131a6f4c7f90fce180a6e8c7791e9e3f1a6c0c2451e6135b668f84ae9ad3162c3094d498a52350e0a185069a730eac7a04d1f8f7e202433e4d138f7612ba686c8010cf9341e2c7858d00511c5628e871499ff12642824cd98ca2141263ec3250d4d1b5e28986d698f73f441aa41c1839e0704053481f81f21302407c0e902c120363f387f88fef3edc39147d7848a18523bfc12302f11d6634c863d0cf91d2e40882e11f6e0c2a3a4c24506311d1e170830a8e8707a4128472f8d7e1af418c82b508d218da390cfcb0cf91c7e35b831a8e2b017c02e87118362057a36dcf470f9a200c33e46d7892213d22bdc0650172029a2bac017040d15c61c083e1078d15b602280808a7b00b402680ab071a04141e2cf990dd90e360ad807086ff16443094369815a10b401887f486c714b40bf43599a1a16ec681433d855e117431b433b80ce151c05342cb89fe380a143c4e1047715ec34e8574847301c439781b6846f030410ac03f1e25059606a819502ca0522108c0af006210dc03a41e58c4a1c420edc149029a038428241b985aa029424241a381920b52087c5971a710436274854e811b14bc353408b871a0e2c32d408980c20a8c7c84005800a1b6a003c3850765001600380a9103e0014044808d1b92022c66480ab0679022e108808d1b9238f46d1803901520cec6cd80b31ba2022c1118f1b1ba9022e0468dc91c7a368c68f80331b8238f46d182ad011602a41ae82d104b22012046c211011a3324055833b1b35023668f80a90676366c39081530fee368c3bf82f50fad0226003881f000a08e40468089023e04640dc4089811a0104054811f1cde043c0868088821f02a41b4805907fe3a6471e82231c150226054808b1cde047c0448de9021e02cc749811f0082394c0ed821500ca395c15681e51b023a5c068871f06020d3405181a31f363ee40838fa9099616cc74a8e8907fa0f3210ac35906c61a9a0edc2890105043e0548e6f023e1c52046c08d0476043c0dcccf7015637a2087c23b021e33dc0ed837f1b01068e3a38214811b019415681e5011a022404580a9007239bc11d8de900b202cc1e882cb025a068c1b48e57202a0a1c1ff8e971a86096416c80cd02aa08dc1a787470e921e643898733027206e429a8ebf1bf60f121b4cde901663a4a165c3fd1d250a1e01c808284770ab40548ff8847308e411d881f023e39dc7fe853c8473207c003823b023e022c072857106d2054c08682388477207c003808b04760a1c089812b1d5a07947fe90250e9508ee0f2856d0e860c0c11d87471f360b2c40681130eb115b60a986d70ad908e60f28cf71f7e))) (q (q (ReplayFast.packedGroup 6 0xa6c3f84d278312062c7b94cf58caa19640fc4ced81be035c0bc4139815e06340ac84eb0056407409c4ce98a5e12fa3d3c7970f4d339e23383c899a3164430d4c798706106a09cc0cd02b204e227fc4ff1ef931ae0f98216926b0a647ce492b8722196a06ec0dd0215248605b8058923f0ec402385ae922712bc3dd878892230cb40bd8363121f03547be490b88c618341c8841c91ff199c3348b4291f7070444747cf8fce1f3a47bc7b50ec123d627888eb8f92057a473c3230d4d239633a86ba918b199433c48c18c4610ea45cc6cf1e51224e320864320d9223e296857891071a8c34d8fc49103162c0f28e770c2520a62c4882890fb16ac2d4804b1cad21e62c5823f0c2921de1d383af005121ce26b8e2090e30114042486b8cc241e2424c09d003e085c411809f00d601a40f28637118a21944a1894b041e386471585fb1c69211633986cd0d0d21063f98f4f05d91a2636684dd0d1120f60328067039205d2131ce5119fa097472f400591ae208c13186cf000a20e633884e30d1100160028950905317ac2d4470d8cda120e2c08efc86c30cbc35e4263800a2544411826309061c341b0832b0d2221e4490890b1a52146432f806500ce20a413084910352247c294817a9053146432f806500ce098440981a90f7e05d407284ae86c30cac04f809b00ca01a403390730a5e05ec43c854f19f63714727830304ba39ec1b08e5c8e1b120c13188230e1a41cc41488408e1b098c42082630e1920a604f809b00ce247c2a788288e1b208c0328021002a19c443c890b1072239c47b806f073a0ecc67a448390461b3433886870a6601ac03481e50d9a027c04e85e90c6e1aea135c06b00ce14a4284426384c60cac41186cd013e026c049867104d6153c35d81c90e1a0dc2135c32b00ca019c29488b884c719c436688230d121374411809f0136098c2a78067090620f4488826b121d20a60988dc48907208c131848310721b3404f809b0a9e123c414886b108a2122435c535125d20a60328cfb012601a4727825d1cba1c3435d4825803e085a241c09f0136153c0338881104a21f4135c1310a6a3712131c82300d6019c83986711052142c24688870d9a1a2404f809300d6019403488390906098c41e891111ea2394037847304d633b2131cd290d2221ac28c826290d72124272884591d6148432f86911a5223fc1ce90429053208c338907300ca008400a806910720ecc41488eb1102212448888ff073a01bc49d8ce9046624d241cc6cd09ca1a22414c50f10461b34338868920e62314348882910ee21cc32f848f1106204c3df84ad073a139443848298a1e1a8441186cd0ce21a24839866f05ca1a44035806500d234a441488390caa1864131883d122601bc1198ce684c7197c7298262905334a428790730d2223d432f88130f7e20a475f483980ce01ac28685331a52143c41186cd0d1241cc348806500d220e441e806f108a31ac135c23304d5211640987df0ab211cc27288e4907334a4287801d003e197c2478efd0afe20d6175865a905320e4074889284c7123c75f84ad09ca098c0748839073a20d2131c893073a223a130cf950ab5001646290631046221c130886b000a21446ec865d013a0194034801f00ce145c09882e50d2236b46618d6504c61a643be830905ea085c6d34005910e09844358851000a245c31085210cba1a447d9400584c201ac034800503ca24d2002c88704c221ac0028851120e208c032806700de330c0988cd1125d13b607284b0800b208c443826110d601ac03488c10a4a001411984ed108a393441c44ed85ca197411986210a1e1a4481a869918f20cbc3ab90211a4d00164438261104621ac46085250a1e1a8417286690cba1a44002806b00d220a441e8845109a124430c857f1df90016172869100ca019c00289011256414a002c6690cba0274035806500d2007c03386190afe164410c800511f6188c0378efd198613b449748fba08a23d477e849111f52306411884911fe01bc035806500d2339c11981e5118139362068e4c927701ac03481e4917b1e4c45ac7bf0959225e28f872090d7102c49d4261910e0194033886b04c2225c19588bc912f221c435826120e62114288865d0d2220a44088f5900d601a40f2884d10722104416c40d1dc120a603580690c4207944264261905a225c130426b83ca244a130c823105a19a432e869100ca01a441e8519105219f440087630fc23d24135826119cd225e172865d0d220194033832b039205ec0ba850f0a52039444b82ef0ed634a434c482d8cba1a440328067209e20b4195905d116a146440987bf039205ec0ba852901ca41d282ec32b00ca019c45ec52f117307240bd486b910e1974348851d10d6417482788b5102241cc7ac88bd02623d1c45c505da0ba221a83dc54f0d814086810806f057a09c282ec6690a3a19743488d290e41414e0378cc29a53188c822486b910e208c28e8d290f7e12940a9869100ca007400a886b01d203fc25786410cfa32bc81b880090d701ac03481e50a3a197434888c51dd2200443587e09a531974348880910263ba48274d199a5234640ab8cae9b4314946684cdf90021d8c7e3482385fa254441188d719be221a441c06b00d2220a44ec89d05dd220e30f81e51105337e194806500d223143348629052607ec4528cad9e92) (ReplayFast.packedGroup 6 0x17b2869c76b21a545f632f8efea2f718844095179825e08bc18f50d98922410a686c2df0f023432869c64305d92ffe289851f0a322ffa420c6611081350e35090d31a86118c86c5177868642fa8bac64b05e145ce0ff8a1a828b05141a585070ca21afa8b8c48f223d45be16f866d0db9441e88390e48a07140c32d50438cbe410a810d0211dd145b619386a6a2d701b40b151698ce21aea8b3c043010945960eb8576a2c70b7c17650d18a520c9c868492b871e24aa522c6210c3e2912220c06f088145863288506a2bf3bdc139515d81d2448a4e1d15d22be26c428d89c2a2bf14742918bf0a2bb147c28c8521136d456e0218080a2b306c41c35157857a0a328aac4570ae5448e4499122a2a71a3432f872091ef23dc301513f81d2224c89f515183f60bb28a7c4a1028e141a8a6c6531e65452e22b841ca20b03a488251498cc21c8288ac61f2229394e72984b2a28f0e2422f841ca28b3abc75483d31d4d42fe85f86bea2873cc418c819f0295408616f9020a28320043ba8ee0a27f176c33e513d8ab6122c33c416582ca15da89dc6c521d536666cc85b0a273199c39051378552095a89acee1183144ce19782f6a2631b2c353512f837a029a892c6c711c943d636486baa1af1a342c086650f0243d2826c48f186d3d9633a85890bb937a67b290328f9f1a44330904c8c77118c15a91248c7337a431c863b0c061f3c27a4de9902237a47ac90d6a25b3bfc36b512b8cea1772894c391070616a2893c1f703d216aa892c257004e108a891c67d21cf20043b187b921cd448632584aea23f41a4257511d83f60e542d7511ba04219fa876c34321d9445e2f48589222d44660d88162a10317a484051178ce6174a88ac5811bd1176e2ed8800a227124436b8f5b0959444642b8ed106ad3f461ab8fd10cf135b62478d6c8fb33d643ec510f9e9e1f32886c19506dd442e1678294a1db1b2487651098e8e3d947a445ed83d216ba268c5dd0baa17b41e34101820213426b6c0e90cce35b23cdc79b1dd1441e3e091058ed6215a831d0631dd1440e63d8ee8a20308142d750ff93ba03a461850fd9e9e0bba87dc65d0cbe2b7287cc195014d43de7a788569bd31a346f450f5900219e2879c0e9096641a417950f183620572877c48f1df90f9e1fd83e6a1db1b0435f867521550f9e1f385d6a1d719c435f50e983622f0a6afcd331aba15546af50e7895e192c177474b8d221d2a84fcfcb0cfd23d628b88f4922314b44884239815608e2044c18b0111423e058908e9bc702ac6f14935815a24d219dc1a106754226313909ea10703348444ead805e420a440c6a311010e360e58eac805702bc01542a3805a0e3211ac2a304692176295885ca1ab14a486a50bd8a4e42f20f8c1f10435428622390a0a12f068484b508b805a422a43cc62710f11a2617e8688a1cb146475f501f817a407a082c04d02093cce1918f329ad318946b444ff834213fa77cc2b31df14176362905c924300e449042cb83420b2a79ac60f1e693d7e3628f5e9c370ac470d50e38a22146c47c50e18a4623f286fc60b0502432e86590db0105431e31290c6a1bb107c20e8499070613126a1c41f083a009c1c78d4304a9436e00c801b04a2029420e50d98d421a6c35d86c10ca20c5428350d78c9213d286ac1430a11434e35186a121a3050c867c5070cb20c7a866c05f00c21d1a865c09701320944013841ca18f252486388a2a19311a415a80a6a18f1984314868d0c3a22143fc805d00c21d1413981ff10c543162328570a1870c541b750c18cc21a443fc50bf8ca60c62447c1d1111d42f60a190a4a1773d6427a50b98bd21a142ea85d3056e11942b88f850b5942de1a186bca16b0aac10e50b383ce086a858c58b0c4a16aa857c2ed0c9612b2856c0bd0e0542ae23182b50c2218da81ec6c70d7d367e02380fe936b144c4da45fb9d323a942fd8e50936b148428f89b4999b333481e8d9ea15314ac26050a781820b6227fc0e109fd403e05b900ea14b126428350a38cb60e142c98028a1430ddc212840e99cf172c6734f2383de3c8a06dc19f01b500de01b83d90745427e122828ca13b072419586c906d910f628d843c9dfb0b7c77e508f82b6423a84dc513092212b26f1c02d1bc51fc60ef87f08f071e0c23c50998dca19fa7cacf950abd425e280814a9df30c3477c5095830602c43af4ccd82b60554666509386ae157c3ef878ca12306442658106a11f0994038416f82de1a9a846c4a50765422e0ad80ab00e54226016815901dd421e07787090e3904e601a81389bc7056c6f146fb805a02ac37d50858caa1312841c26500e942062c485a8a0ff0f442f846e38dc611e283ec2331dc541de333867ca0eb19e4831cf7905dd1fc611087f0a0bb19c434250538a2641da827c64305dd1e6e400876310ad002e3cd87990b9e1bf40058106a08b16242d54d998be216242d747ef80be1fba2edc76305e5175e2ed864f0bad1bee0ad86fa99af41146cc815919ad41160ad8155198d042617a82a502114086400876305d9337e66f867e8df701cc37d80eea03b14642ad4fc59ed612ca79fc6711e7d39de1938e76899f123c2674f9d8c523caa7b9c6290d4d3ca617e88189cef14a40a181788fbb3d3c3ee4e5786863936191836e9bb3103421f4dad8a521a9a6b2d0691f8d34a62c485d88fe3)) (q (ReplayFast.packedGroup 6 0xc9c8278f53038e40ec61d817c9ea70c9c8278179187704fc01446e9865e17b425a8661064e14bc3fc80f9075246dc1d882e70b1e47b490486630d5604bc35385a703f2082461d9201233e1a6440886e91eb2480c32582f716c530ee5db91fe8ff30c9c29780f9209e17b48db83b107560ea433087f11876438c18d8319025e04ec09f822f0052091c7a984c11782123432880a723ea1b0c31586330ff1415e34690d7233e1c323fcc68d0cc21fe42ff863f20ad3d4e193852f01f2413c87184b51ea5438e17382e90051413e033806502f93d4e33091b70fe21a347a987f908421204193831b0632019c09d813f045e00a4851902b048e0f2c331904f038e029c235862b0bfe415e2c08c5d1892301c28a91488ff31fac3f388030ff23ba48cf504f82fe02dc81d4f5396ae47348319148987717b429780f907620ea46319063176e2d525e0c1c7016e05fa5dbc2df065e0c9c33e910310021ffc0d487630eda05fc0bc916305ee019409f8313062a07ec10480290b1e07e23f8cc3b18c117b629791f1235617b43f8852f209d1cee18e831b00d2194c7a945ed8e7614cc3f883270a5e123432c85ed065e069c35883430a9e1a9c22290571f3219845e08bb71e062e9282bd0e3236e47f444e8661094a054c904812f240a47fc3348ee920ae440c40087ff1016013406581b3035a1d8c3b6878f22c60bdc1a98033053603bc3838ff2a1c7438c86351fda36e198432382df23e647f45b0473b8a5e1cec8ce4f638cc23d8a827d1b7209d45368a691f6a09f1314072904f113b1984177889d0ed63d3c31e880b0fe6467c77491f2a3230d0c1b6504f8cc2191c32582df23e6413c5b0489d8cc20bbc44e8f4f233e48043f94f99a36e19848c88b130cd23e64390473b8ca247dc32c87f1094a054c8d59209025e1cea904c0f90a5e0c9c0be91971e9a481e00c80828e7746dc24686610e7648168cf920110223d64901cc6918b22ff677a8f4717f94806347868d18ad2d865a78b45165a2d8429a8f028e7746dc33091ff0cd219f4400873b23221f847ccc68f0d1a2eca39dc6690cfa1ffc3b688010eea1d8c16f86550ca21234330889d22c607ec01985af0b5a1a6c2ef86bf065e415c37282f72206032c14d822103be06b407787051f321cec08382131e8e435c62a51ffa36e47cc8fc91fda292199c5a151f98d1e1a345a5475990161d628f9c51b0a222c923f8c52f0fe247c624c919ca3a70aa41284a8f8342474a3f8c52f0fe2131407291b70cc2317c3468b5505be0bbc3b591c90d311fc632a848d0fe246dc6318c5f16aa472416f868d0cc21a64386876b05da07ec2d685e9151d1fc629783270fe2126485e8143098a152c28580e5083a009c8cb82dd20c622727a9c6c906863d4c18e91b3856a1af2831c6670cd22cfa3f8c52f233a418c193848d0bda46dc3f88c3a8bdb19643288319063606842a780a508d217b45cec69b0d791fc63468661065e069c35c83430a9e2d54222846523e2415c33491f303061c8433e8b9d10021ffc40587630f021db43c782ed0b020bdc1a9820901623d944a087f0a0c714bc8db91f918761a3426280e5236647c483191cca3f70c6479a865aa3f319448fb8655236e12940a98c3b0d1a2d54334867d10021d8c16f8661113a1c841768b9d03f600cc2d785ad0d36177c35f832f20ae47cc3728183019602c47c6c0ef1f1a06da8fbc6c906861afa8fac68d168e473459388111eb23bd28f9c66922062e7439051f18cc2190c16f91cd0e4130ee6048c4b1876145434791b0a3df0e0c20e51ed85ce163c32d51ab8a5e46aa8f5c53520723b828dbd1b70c3e18845394fa7809a3e9a8f4c47317b9479e2398be895372a6c30f862114e92a6e54d8623182947968db861f1805478e29780f909b6131a8f0c0f922fd477e32884b50d0947760ff82eca3b704bc77a51d9a2a216b28ebc621152547562ec85d508ce0f1a8e9c0a1034e3d4a8e8c51b0a22300a8e7d1510b5d47365a38515164d472e0f68206a35713748d551c9989a145460551c795362d8451f91c583fe458a8e1c6692291436634790d8a3831e1c1ab51bf836246940b14b598cca19a45ac51bd83f616248ddc5df0b59428e33a90a2a373099417951b79826188c54c51778a3a146c4dd51698d8a45a2876c32321da1b248bb51b5870610828d9c4c501ca43f28d8c667229143f687e863d0c8e22728d7c0e50bb7176c33f51ad8a36144460051ab81f2131a8d4c0e5234f137471051a58cc21c9c3958f4f0d32191c17751a38a364522878c51d21e1468624b84eea33f467c28a85111819467e627851b1809467607c84c4a337164c32d519995a214545745197863e0c6c1598250a1fb197487e519585be22728c9c65d0e412ec62398558973b46445ce851517614646288851b173519ee32e867aa09f19743f98f4f098a039482791489fa306c47e8518f8cae0c628c6c7cb0cf9462e0728856951f2a3c0ff8a34a1fb45243f9864321f927568c589bf0a3627528c5c5230a3a30328c4c4db0981266e8c48b9d0a46266a8c4c51b0a3a265a4adc52312b5461e8c38ad10a4625fa8c3c51b0a3a25e28c2c5270932012c02384c48bdb17b41284a77892e29da372c6e50cf1306e7708c1aa307125c60d4c39891e30e28c0c16d052545068a08678a2ff07240bf45ed8b1e) (ReplayFast.packedGroup 6 0x22c436b837707461e5436881fd1dc923c63478bd291df0c9c52248c18a661afa3eac68f019e124c7a984950faa230420686610d1e204c3e88ee123862cba460cf530cc229e459b82df0fe63d3c8b982ec8fab033c5fb4713819a1c4a24ac0cf184d124e5ff8bf0873f0e7c2f680cf0926154c24a8ad715962b74578843b15f912561cf80cf092617b43fc90fb092a1f5455485531f651f562a985ed0ff243ec3ea88c11f662a82460c491073a102484d840d0f7e414455647d58bda3ecc551453f85520dba1c3c4ef070e13d224ac39f019e124c2a985ed0ff243ec7e58ee91549124e5688ac715562bdc56c891b15d110ee248840d08130e7423984ad08760e863d587bc873f054c1cf88c117fe19841d08a9b24021f8440986990fb61eb43df876b11de2f7c5a78c57126224cc5468c05073a11cc82184b31e7a3e542ac843b092612540758187081214fc45687d491df2a6c33086990ed6204c3e887bf02a6305c2488661060212bc86c80e701d60e741cd8b1f11e223bc5348beb1e063bd429c81370e3a22b636c81fd22c522ae0fd91ba87432ffc3308a7d074247947cc88011dd219848fc8b1710260e743df8f230c8245221d0ca7d0d1e2f4c248868f0cc20c047cc90d910261a648e1880107420e741cd87bf0fa21dac45688ab1636292c2578ef51e06039c29c81370e3a3b94630c1fd0db129f653e91e518022c9460ec68d238529f63478a7d17a7187484f8669217929f634791c31655246e1ce89198cd23d0a460cc63183a4014630439f819e435c7a98bf11d62198440987ad22262cec6118bd3185e246453e891b17f20b7c239840d118210fc1cf83970cc21a643b58f6305da07f412f8639019a40bc84151139ea62fc475891c31671435e7a98bf11d6219846148fb31665427e84f86230c3e294a85ec4910cc20b7c33e88010ec61ee43c082ed213615fc88e509f965218845264f439a3e426a389c1370e26004a630cbff0cc2204c3df91c3164e2c645a3839d2135291e7a1867c948b327479b91970b5e00643508fee8bdb29142f68a46989f033c56d4bfd981a2ff46278ef518c13fbe0bc8fef02f9415e2488ef4a073006401383b29f331ee43f0868f0c8a1a347cc84ac983b1a3c3468c4a97e32fc428d851117dd2fc65f885151839190e3ac876b05da191c3218720a00b475c604862315213e66600839d17b53d4e616862114f53cb625687c10f7e1dac4048ee49e47426c2568519168d3ac6347868d183d2cd63348665166935d616f866905ed327632b858f232d30ee161835297fb313c2488c2895db144c8894ae79daa37fc2aa8eda905b438c18c42478a222b9a067c82d0756091c0678aed15e9091e2978246976f11848f7482da35620b2547c671068647dc7af84690a9e026c5474aed8aa62b9456a8aef15f62b24206847323d52b9e7a3853520712b4e20f8acf88c2118c8b4482d8a5e47c4067882d15fe033c3f885530ff222768db9192905b1fe48db882c870f04bc1c3482da3322bdc83191928ff31a3c3468aec8fe319a43338aa68fd319a433d47578a6a2b9a382cae515aa2bbc4168afa8c07180c4f646e993da179c56446038bc62be22ffc65d213d17b63118ad28aa7146c2888ace819f14bc2f680cf048f126485e81430a9647bc28540cf8bda0ec41d483270a5e033c36286710d4e168482e91df097a47b4827824688a70c6c18e806921c50e1e299914c86f7019c034831c84e311a478e40cf819e14bc2f680f904e22eec5e18f9904e30c9c3648343039205fc1b780bb2075033e2f683b1075214bc19380cf0d8a19c435385a11e7e41748ef84bd23da04a47a94247864e438c014813f232d033e29785ed01f2033c22981a9048e14cc8db866104e2467c900826084e317b41d483b10a5e03e406784530352091c29991b70cc209c41bd868d04c20e1c33491f288a70c9c0bf8179207604ec796437b8a5e17b407c8533064e413c1d883a9235a438c904831902763c8c2a7809908d2119481d8f6502fe2d640d4918c84e347fc3348bb6848f46dc3f88c6320c61a348e49148819f0c9c29780f9209e17b41d483b10ff2438c904812f027604fc01480cf09822f042468651207605fc0d4858f064e413c8db866104e20cbc18c86bf0d8608bc0f482470d3618ac2d580a70bbe18cc1bd919f240231a45b0881105be415c7ac855286f746dc33f88010fd20dec34685ff0c7e114a1bdcb5906f509c68db8661240a440c8ff40cf8dd217b425a8661064e14bc1d584810ff203e482783a9084246dc1d8802305ce47b4851831b0632198c1e5812f02763c4c1178f23048e033c1bd868d04e2071c053846b0c56114c8cf88111eb21ed42ff86490b02154e5fe8c5288a746dc1c342718cc20c9c0bf806d070e467c34c88110eae3d64229827106a2098462c8535188d114e5468f4715090e1e8e8914886f746dc8d68c69229206b63478c54819f12048db866118761a3406781a90aa6467c1c340cf8d1a03e48db86610a5e12940a9817f207602a42a9919f1e0a1a64408878f0ed63d643da8355240606b4324864b0c0617fc44e82ed00c60dec229829f019e00cc07787050f4640140268d748aa746dc8ff91492206155c2a98eb0987746dc8d68c6922921a3c64e91e918011ba62f6852f01f20ec41d48c3b05ce1ba418a92089877)))) (q (q (q (ReplayFast.packedGroup 6 0xcfc1a04d438c620d0c0538d0d82760c7264ec32d00f60b3c1484c619a92435462bc49f0839313e15786bc985f050c2854c298ca212fa60dc5730afa151c0e04c1189224132602c51316992ffe289851f18012ff615a831c88f31bdc23c474f8e9e09ca21dc43b10212fc633986cb09be3dea5efc6cb09c639aa5edcbdb0a2614545fc4bdb9846147c6024bd3864e0d2c09d831a96c3072c2be4a77892229da5acc49123052d2e1a491b306312cde29784c09647197489c4b1f835201b40bf4b1b95ba3d1a58bc6db15c911ae319846a962319a46864afd8a3e2b4257bd1791de92bce83484b095e310ec3b04ae98d8a43ac547854e95c32b7c3f94acb8a5e2b2a56fc2df0cde1fb256ec12f02f12b2e3448651155b03e426e84c0954b40948cb4a898d1e1a345444a9b8d1e1a3462a4a95841e16f2547c6c51ebe11a48754a7d88c2153a535c52f0286419a534c4dd20b924fe15a82508e0b0e7475b8eb5085234022f6c2b918d506b62d4804b040d06362728a44819f033c0d68c4e819f06b457a81ad15f6063406781ad064e14a436286a7127e14cc52485ed0d1a146432f852902860c9c38282610f7e06a40bc80e521ca2b92522c5ef20b924fe29481431a861422382c68d22f51b6e33386da819f033c0d68af509261c1456d47f98b1242e2382c65f0ff246dc4088f590e0924ce05282b511dd23c6234854e91df1b2483d477f8cea1af224ac461083d10ee7ac84f088130e74239839f9eda426a0d6c18d035a0c9c3bf41ad831a0c9c0d6852902860e7c79f849520b90e7e067839f031a06b42f788ef090246dc330840908761a3434c876b14fa24cc2398a0b163a17f68e28a66887729a460991e719491026067839f031a06b42f788ef0bd246dc330868308121a3449986990ed629f42398b1d17ce2f5c49f8bd0881323bc2408a691826479c64b41ad831a0e7c0678493035a46dc2fe84090d1a10ea3dac32f227510ee33086990ed610ea204d05d0cc2307c5d98a8909ca10222fed05d14d6139433091b70d1e20443da88130fa2291409785fd0cc21a3c40987d11e8e1a643b588f0948b198434c876b064e327452282dd1ec60bb407281fb0b5616b43508a8d9fde2a16022817c94d741742728661236e1a3c3f087db185a436460991e7073a156429a8bd48bfb103477a84f30c9214cc2fe862b22d123c65358b23238a283a204cc011f322f6c3c387db08e61564299913b065e30ec51741ad892617bc2f491b70cc206b434686990ed6102421dcb4d15160b7c478440988122eac5d1843b17291026330868d0d321dac53e840d151a2a1453d840914cd2a366158be7081312442044a85881a198434688110f6a204c3e886990ed6160488a85fd0c5645a47af8533065e13bc782864b04b60bb253eca731656471450941ad835a29a68db86610d321dac54c8a3d238a2d7a525c39d2085291664e91971e6e006401383b30b59251643b85a8927f160433690ee92630b748a848f1a3ba28c2457c023004e128a3bfc73b02862a3a24ac1290efd0e7e8028661019e317c34688af0d321dac5498b5505be0e7a162c2c5057e1bfa0c6c18d15fe033c0c690fb236e12542bd8afb0d1a1f522bdc51b0a322b3224ac0cf031a2bcc3468ad915a2147c87d91b70af506360c68143064e125439dc3430e751256067818d064e050c64e8495153623c44988c3092671f843ed81430a520c9c7ca8559035214cc0bd90cf21961422498c5190cc231a460b8b63188e1a3416f848f0fe61c348218f4f18ce0e541ce916317da07ec2f585ac91e31254631472188c2107224ac18d019e46dc24a87210a3223c428c91b712651c868db8757126112560c691b720c61254605851f0cc21c84478868d177124f61ce8f3c92672efc60e8b12926323c45d48c1d162123c633081430a520c9c87e875901ca1e3c7f78179003206a48cb83550cb20cbc28590db063923be28c8756915f309c456c51f18151d5e28d8bf6831b033c249818d21f617b43ab8af10ff244e456f4757819e06344568add15ae2bdc87d849115fa1d5c78148ad831a033c87d80cf09261fe42f687d59f662aba2bdd13915c10e7e17681ff146d06361cf87d5031a31621cdc2df1ec506364578491019e124c33092011536204c3e887bf21b212bc07280e701d623c40c6839b14ea10347708a84873719849008a9b10261f44248839512621fcc7a7832702a60c04499870d127a3bd41cd8f03025e017c299853911de04dc329871d115a20a434d86a10d761afc0bc817d0c6618d41a5857a915b2514456493d982216242f591d8926712445b0493185ba0b7c47791db165906361ca84910cc22a6c067849324021fcc7a788130fa2054c1808c0d127e24f454a8bfd07363c0c097818d11de04dc16e82ed18c21c72478c0cf092619849008a9b0fe63d3c8e348af819e124c90086611536204c3e88c29185e2fe42068c1a8fab1f54067849323ca22bc34691c32292199c59e48afa3ca19845a58a8905be1d643b582ed03fe28ba455c1e923a51f561cf87d509221a3c33080cf09260f4419388f110261fcc8e190d90f7e1f447a78803072a12bc07280e701d622bc498812f193a23bc16e867f11560bb2498c4911dea19f433f8ee5237a2d6248dc5890b5922be1ca8327149a22bc0978c9d1dca22ac33f48af915e) (ReplayFast.packedGroup 6 0x32c0c18f8ca12f1494296814a9b2f1a8435282908f4f0ddc20887a70745364e01c91988a07140c18f4cc38c4e091418e83190cae037c84b86188ebb365c6c98cc285931d74164522d8a5e13126cbc15b198534b673a85b91c4934ae31b84690d7d348e15a8256844b19b4107922c8447088c7088e5f044238ca111c225044e088c70f42259c0a08947004cd58d92482435f4cd38ae6031c2bb4cc5998a05640aa8cd4998b33140ad8d969967334c6594d1d9972348c0ab8d329a37346c0ab8d2a99a734b40ab8d1c9987334c0aa8cc29b2705646c952a5807a472a412c825014d4a8e2be80c9254315dc22d8484a53f0cac0bd529da056093a94dc46118f14a668158f149acf06146b35297854a1e8a7eec3df1fb94a5604a80a309094a4e22b91eea51714ac945529185ca0c22947c1a102914a3602583a900514a2e26b857ca513018402f8cc09f2b009c0128f94a50f3c2c2be5285807a081c941c6290b514a06365857c856316242f485aa83df07bc15882169faf03047eb527f88be0e241e747fb87ea1fea92bc62524ad3b3e026804f05f5041e17d8107009a3b3a93ec5250a86141a93dc2b9043945562a091550a0949e60748521224538f629a8e3c8dcf1b9c83b4b118cc22c4293bc44708ed49d634d9080a153039485443918caa141c28583910e41041e17b82fb031e041a939c461083549c620c8504a4df0b9428e871106621c8c7db8308a4db012c8b9526b8d96137c3424f5d9eba13c23dac5330f6a0d52934c5bb0b6e3a3a933ca3d24cb187c5095263849608f40674f9f832a019c0638f9e82e306540a4416f82e205ba01bc425006d498605f857ca4bf113c1bc83c083ef094c12781f70c250d961b2835b0d4d497684583c50209496e1fe80c324b3159c78b52578b161852852c5272149495627288188b83083c2e0479f8f721e7a929cfc724a341a487248c1865e2302927c3ab0c5220a2926c5910fad492e0a192498cb20c6a923c51922451c7e329865102863524193871ea48b194c32885070d4a0c6a921c0b506ad207e297881ea483184420e523f82623d1a91ec0e910ad462629780f9231148ee8768504a4730b84184523789b6388291ac2e505ed48ce2978f4aa4631484259522789b6489a917c69105c21b72824d0490cf148b6172833105ed48ae40087b91e791d261928748a10b18a484285aea4531f5c122918e8faf189c3eb522787563a02912c3ab1051423e016908ea3231b248c84c2f8a5230ba556c52f1559223e367888e8c77184431d5089864a4222756c0ad1d590e36365838c854702ac15150eb8d8a43aa55bc529156d474e31491d29d03149c7404efd8cc23bf2386c68d0e19101e03184068213013c08446df809a1b7a693c1811a4d002e026800a8ff319cc3fc51c1830645428dcd1b9206f1a4c1349037238146e63f087f30f0e3d3c8dc83569ca7197c7295223859e0b3405352218a2a1fca2bcc6c70a4a15e2875c6710d760aec875521f89a615da90ec6750c6a1af290dc33d0d814866490828aa42f03a47e3493d8a3e24f241cc6c71071485602483b29ea33d447e352138d7a0ad45a5831d01be052a908c1d92411483e26b90a898f731ec33c520d86d6482e1578ffaa4130d1c1a280a691071b1c1a286bd055e220a8b2c4d722c915e62a18578a3230c8c8c85205836214742ad52038bce28f28ffcc690c3e305a8fec29505260b3412b510b80f6442a8fac6151c3617728f8d19d05a947ae328865301c5466605b80828aa7154c8cc51e58b1a0ea42d44ba7824e05fa5cccb991736147c5d350d98a2643628efc32b03a20d8a07ad0e301e9476e28d8b22a3b3126424e8f7ca3af14bc07c904e81eb14bc77380f50051474e2c782030b5504fe014813f08a5472607c81cb09ae15dc0ba84ff09811d2e119874a9733144c28a8b98a38f03e443951bd834205d2867c1ff219d096e12d835296fb14448f54b6b8752126c2624b6996d22df428a8b6a96d3144428d8b68a377188c3108ba0a367019c034831ea2e701ac8b951ad834e0c6a8cfc5190abd2ade0a08ab6a33b0aa41578614a32f025c12750638b1616ac831918d809616a2015c0310055460e0f48254835b195c0f581aca2f7067c7be5179846644222bac0230ae945ce1c18028a2a3032c08351318566095a897c38f0835444e26b84c6a1f714bc8ce50ef865e1d963b282eca1b7198487d50d7856e0862867cc3b1da23d2261cc5290942050461c90cb8e42142a61cc5291e6e141c20e81411e4d308e5ac8c39184542f609e850681eb409407a8327027e038c0888178a17311cc22150838c4609d283dc1ff0451419e0ff8f48a0c7162c30c8ff50b5541460228fa0a09b0ae410c502f8a3611cc2af50258a5e3b9c01480f509813f2e0bf817d037a3df27d9c12102e93e66330874a9f2b0bac1c24f7b8a5a44c206cc0d701b2196a7b6c52f098204a40bf4f53838e44ba7a1ca0b17ce178c5f64f378a521412791c3831a87118c20d4c5d8d063a0a51cca39041e3172488c1c1014e01ec4884ab78942141a44bc65d112d27a655b89e9041e2a7a686c58b0c4e091430a861908c6350c035832d0c62343403d90a705213bd656a847315913b961968e6b8a5a05da686c631014e0d2c6864d43848a162c31386190c2a118c0358245065a189c64e8d428683)) (q (ReplayFast.packedGroup 6 0x400230dc5090a0a076c328865523ee1b0c778861aa6273bdc053854d19a93bde2a5862f21e909d603785231dee09d2988c62d06fe186c3138e1a8b2716442c98256a61f188c9634fbd80c23ef2986c5751b3d4c2e33886889eb7125c213843509de3d6c79e4d138cbe344a905d20b0d7d3dc67b882f6a6130d0c90591f6a0b7189482d52b58d920c8c95a53078d220b943c04477889211da5d8c51b17610fee1fd8480a60b060c0db45cd8b9a49ea981c6750a8e18cc35d520b8d920db41b5920b0d794c060a4814f0342141297fc08b078d4bf615b8e6ca5f702e438150f38a4243ca97cc6750d7d409e81386bea5ef109421587fc9f4b11447d252f582f601040bc52f3808e010c0be5143864a09149668d0d22854bc606a814aa5df010404047d98ab61f6427751e9a3d2300a791cf230c3115162a28cb0a5db0c5427f52eb8d22464a974c627048a0c941494f058cc23c12973c32d02f14b96295857c9ff301ac2308ff8a5c7068453e52e1a09a18523a5c6610e954b7e19583230291359629080e91aca12ca8afc62300de148c8af475384da1d4c17652dd8c5216ba969c64f0ca234e293bcf2523894566312824d10ee11c285ec627048a1862046c32701193ff615d8ffca1270cac1b746d381661b4a7f5c0bb04f23faa83cc097042d35360f38d4c9e6313e40a548d587b2235278dc2a91e6117461f785d11e360f321e1c44907a60f0a82dc58b0b5d3f060648fc0a0971844691504781320f1a307c6b50c1e196a800c6bb0c9e184a788c1871e213f061578fc08017002c1e04fa987da37827c3c3d300fd3d9e81582569eaf164430885d48ba719d42e94f3184ee0b52211c4fd1f52108a724c44706ee104201bc377006d354e0c2829d0f4535361c28f869a3304348504cf7804e0f1a23dc0b508f532e61f2809c995f32e40958cae8b93374491c45c58b92171265bc32d00f605fa65acc3b1da247725bfc68d16fd1d763ae8d1887bf0c941ef4cb18a5242f25bfc68f0d222dfa4a1ccb11a99249e4938d53085a32da493c437084a32d239cc0cb0dbd1c2e385873891af012407f48d5884a49da443c467079d214637b8476907b147484940118ebe002c00883c08e33138c34243df9e62067c18c4311838a15da16bc1a109f20532111c65b0622186206fc0df029104de06886f10dda1bcc7cd87190e663d9c8008136813f030404ec03f00b100861ec8ec2803b0f7c2d44015924e1a3c111865d013a024c035806500d224ec010809f20b6241c28a89171296221c248840d002a2354969885119d6229400e82651c920b5c41e80e51a25007604f893b0042241c493894b081a005446b851520b61a3c111865d20f10056443891700d6019400e80151286229407f885100de411a4a1c3272096033a04fd1590bbe027c31488290b12027400f821707ca4b7a04fc22310ca178c4a1402180423d5c49d89270bbe23b41d5809f23c6214408f894b120e1034443806b00ca01bc67b40218bbe18a48ac848709b600828acc8ed1eaf4564111409f89b6417c04f8dee912f199c44b492f8a361a345914927925e088c49d89071296187c3469073122e147c591892691ab221c96988d5120d34767748f571dc52356035806500d2019c0378ceb1982103409888d4999b333468e4e8980ca019c297929e890f0eac744885c813f1a84010c3ab013e024c010848710520f3c20151598bce219282fc52b09a637ba111c951013e008411183c70bbe139482e504781d232d2696c32323653346035806919a1335e32986570ba532ce0378442928f14748ac48e386520c8c00248d9892e13c2111c5df25c6088c82388d910920d0c7f148d9a0be088a412c76322c5088e2ef882511b2088a433ccd71965088e4718947013a007c10c8093002a01641038343031a219c17f8222928f0194034862925b9238e04e809b10920d3246cc09d003e177c10b92e0918f3e1482248258bbe4b64463882511c5231e032806925ae001431483290521209643388c70bbe0d3c41288d90662251a412c09b013e024c04e882500d2019c1908fe305fe196432992a50445251e1a7809b013e024c04e88250bbe4b8c4a382ff1a594b8e049809b013e027441292e18b124b7e33a85d8a5bb0c9414852db813a026c002834ca5b341740958f3ea5af01a403392d49fc701a40338fe2a5ab0c8c18e52d3910e252c11988d6a5a3009c01282eaa56f162495b52cf8d1a187c29187e0a33719d48cd50c3864a430c14852cd8b16009412282e90fae07947988463028e106a880c62907624402844c245064a4224965c29301760202964c3170cb54b1e28e87e0a58b19a481f9162842707442bb41df83be0a6c1095151831e4542961c0c5052931ee3348c7aa5830b84119830aa57f189c2c88614952b19b454a52bd9c66361c17a8e7ca0f73f2483d4195833606548a6520d86862a3c89d8f5f06461b249069190a57716443168614a2af0cc47718353045e455a95cc32d0119402e170900aa56f07bc2ee4423871e13f421152b586860daa1b0c62b06c1317662e8eb6a567090479852b18c5216aa3fcc6c51ebe1fe48b4520b88d2482a957c62d22d14ab6234846106fd46b60d091aca55719d431685d4a46b083c91a52a98d421a8c0bd52a7804e007c00c83271059466629386a69e8b199c29a8f449f1b) (ReplayFast.packedGroup 6 0x3286646939106860c8c36485df0d1a2fa4560d3910c4a42c423886a72332012c29484f709ce330c24088710766328c6528c71128a10a46398ac1178a03a44d04c8da7224e6c91d939106861b2489d86c125f23fb48a68f13064642fc10f939918ef139c6548c9f191a328463b84cb05ea2c529cdc68f17b948ee8fb86510a4a48ea9ccd0ed19fd4e5e31688e4a72b150c3638576a727189c35353918d222d927bacf750abd3f668688d4904821282780c5910c5a185434d88e484bf1a3c7804235862a0532017c02f04be07840388fd90469412631e864520914e3e2478d12a71b07ec8104a478a66291a7d8c6cf06563ec219cc6270c290836172820d06720bda9c5c3291ee54e262958176a70f13e485f4e0b8a4e382a1e0c44907814e16274841aa707020c0ba53818c524ae2786c6291e19096e198825b1dc54dfe0bc901f02e948863479220a69b0b7c9a6537d865a18a47bd537b8c3e1c323bfc6c70efd1b9e37385211e794de6316912a950b093418f404980922a129bbc627048a360418e86570d4e1abc3eb4e038932380a984c32306860dec9844e938a96429266bd209241517b60e983708bb3195c32986590bb217b466b4e078c26186415a929c9c0b38143418e068ff318b43fc44d98bde0eac26c86850d361a747494d398a5e131a40ac64f0ca2136469c42fb902a0bea91ac58f03ce16aa82ac331246a41549a24d319a7e3fe43094cdb99b605640ab8d3099b732bc0aa8cdaa1f3343c0ad8dfca0f3019c87c4cef8a4a14ac25140ad815a33e405a8cee815b02b40578e58a08f33f40ad8dec9d9305d40678f7c9d7743d41a643d587020f94823402187aa00822e9cebb1d920f4c76a4011a46203a498b400f83ce00f42e9907880170044007800a999301740318cc89f4f017c7d353758cb64dce27e8461225d4dc619283188def0b0c54e4075888e10a423a86f700e94dbe030805d00c633aa9b5cee70989174e859936b0ba54db607984c2a6d717ac8595365a6ca153a788c0b31e214da6363921ca6cf196c250c4a1093e00a2942cb6317860cc45c745d38ba6079c2c49284a6cb1b1c35e46e186a21b824d9c9b1137e26cc4da91389ddb276c30f89bc9d83112422684471d81174e1fc8eed21660f942cf85d2a6c715f40cd8572818f1b1c81e8577018e15ca6cfcd9f11ae16ba9b0d0bd08c61f5a6cac0a30835256e28d895a9ad72e544d681b117c5359e3138597048618526b1cd630312060c0c78d949ac7358c0c0818b1ad5358e6b38d62a6bf0c941228f8aa66b4cd44de851d181549062319240a6bb051c25080e291ab02d446a50c980d2432206fc19f0626037a9adc5950b2e03ca68bcd170cf149a61a18d7186460c620c8c187032235c283cd07900b1268e291851f134503c607881749d4b3a949348e328c131954304850aa6b305d40bf852922f54a4e1698e5896c31a8434d8b609f931b241a19092845b3f24116479f89b64a4a1edcf3d0f3e0f6a9abc32d13b94d5612181f8a5ff4bfc2ee4f719ee20d529a9c5f108e141a6834905281230cc40488224a0b34ccc82c8224a6a306840a646eb86621bac999534f80b203040618e70a69b19a483a4faba07e3f1a7d1c29d1d5a3e8c7d5534b8a6648129a4c62d06fd4d1e05f901aa68b19942f18678a68717ac8224e5b985a187c5fb4e0f9c1e396c1108e2ea6830cb44d64a958b022a5299fc2ff02594cf60cc9026a677019414547738d4a1a7c22c8772a523187c56a4945804a006c07f415d826203a40ae43e9a3a6251200ec3e900392bc60988af11f8d3d767ae9290a6732a7c4c280e916054cde79d88d6a66b146c29189d2a6670cc49484f518d4a1a8c2d7905b072105767a8815ca6634cbc5ba531fa63e2bea997c99501d22ae21f1c5af07c616aa98fc99301d22dca87bd0f70e4d43a663190e913b94c568aa9314900b0a64402490b9216141298bd06905e14c06980850a81e703cc07d8028a623164498852938a4e4a4a063c0c7262d330e1928cc2a2ab14948aa4c39804630e2885c32b221524ce0508932901f148440747118a3a1c42724c4251c91037629580dca607136c98f51658d9e4592109c6cf04253e1e2248f86a55716449554e6f88ae39ba944c6c7260533fe2938cfe88e31894238419d80ba4a220a8c19d02a14cb605e856ca5c714ac88952138692484a89cc65f227122f632f88bc8c731a3c31c413f864e04fa8fec32923f9190e33086428eb319743ac513f8a4244fa268c67309a130e600b8c38a39314b48e44f6d81f23db256fc66115bd24ce1a2893288131464204473b86461cea0a2c54d028945b6294916c9e6314049714785808e1e12380c04d031e1c020b4c1a101aa05a4798532b856e087297bc81321b21f4497b84ee9bdf136c6f7483d836220f22e0c5e50b814ca615e9092a4171b2490553278cda48d2992c66523251f2e3e59076a64719cc88b8d291dda4112990c49923114c7e07d83ad0985170633783bb0b81037626a84c081a7037406984c0a63b135c40f531b8a2e04c421d531986920c727aac52d1ea92b760728adc9497147c52542138a5a084a949ce81252633fa881c33125220554881531788ba3ff28b2c52b22c94c5666984850ae548c6074923082bb03a4290815ca003153480085090a0a067c32886c28c37186c800c6a10d3a))) (q (q (ReplayFast.packedGroup 6 0x196a925c01700fa4d62922d2cf2442270291dc6a10af91e163c284c4a453069c0534c878a22321a8fdc1d51ff947d624b8af084eb188c13a4af18a2e2bc289ec4e10d8e0c44779913c934b14944d243a5874a03ca6b6c5211ad9031e36380c68a831504282888f0826105c8a550d58c6a31ce31980a6978f123c0749317095d2f161929228934f2f1c86a89a6934731cc4d18bc4a393144c2488af31f8d467620c8612a3371b3c0e8909298ef03a483a437f98ee0dfa8c7c54d2276067c852514f8a2a2f22188c549062142a624690a891d723ac27a514d9a561af289ed261014d43f677384c0818f031c35d41658a561b1c24c8e2124fa150c0b24bc78a2e148c5e350d58a2a26824d4c9a90a4614745e449a99352146c4d050d1808a0a22836c13b24453dde27f8f770d7d413e96d9208a053152431b86c0a02745ec7be8549207909c635f82710d793dde67f917a99373df494f49118a8e15241a289108383413c05381c11eee326a7fdc6611dfd3a4e297814314d63a4c53290dc9fe319c406391689e8b14447a24f6b8c5a3bea7a0c2430c3137ee32a865925fd23ee47d81c1014e02f41b14be1813602845f04d6b8a5e472498e80f909ae072c69c857d0aee011427f937e9a470d0c36491f711e21af2654c65324d1328e165814b05d247ea650c213193615248094c9f8a8648ea64dc52d1835325605d87029923150c3054c8f821e1f5a643c5350f95306e3638c1a98af150c93e8c570a11320e074925298ff187c44b4c779bc2177263ac62323b531ce290851f13412fae66c8c8097cb076c2844be181464a5447d47c38a4a1f0a5ead0430c82464a5e7c675251233525e5c4e303964a025cbc2571a460acc35e4b198b2247d2563c06d02e90efe328912f26e60efa560c32906e129961929376923f09148c790bc88a70c9c0a18a6b0832114a3acc3b1123e1312042c08510e2010c82d430f864e492c617424ba33a3fc2017c1cb1ced002e654802f0d8a002c9cd824b27220c3c29985430c4a45b45648b9517a22f8c4d686950c8a03a4563430f80162f44017939127361b1430586950c8e19144d68ac901d241b2017cca9005e19d43168d6924ae05666f092b6805f2c649cd93910eb229940ac86ad005e1a942f88ac082b3162c312800b158635a2017c759172e2c6431293910d5a31f435393532736152c2a6893b0c62029c0549391064e299464f800b0902329479d88d7207221c46398c71061e1404855926d18fe32446438159005d0c3e9c8832703ca328c187842918fe05644d04a658c4a1ac435c8d6924ae13dc53247599632002c9cd93910eb22f2c34e86a50d7e1b0485f821f248a3fb47898c7697974e6c9c8914f26a624ec2c58625001640e44d7804b0be216aa5cbcb190016139a58cc58b0c4a002c9cd85430d8e14949cb8759207a19442828ac38be221f24d7c4a124e200a23e1c543134a194498a460ba1aa45b430590d082030c9c6fd400b95864e6c24c920f1c421374005810117ca3ba458c4101801618f433e939104964e6c8398ac31c4213745e5852716d6126426283b10b16438c32d82ff0e3e2e5c4d781b1024e320a005cbd70ffe1f0c9cd90730932149c56184c507624e445b590e31796191431e800b049a00a48a7935d0a660402005d39104964e6c8398ac31c4213745e5852716d6126426283b10b16438c32d82ff0c4a185400586b3248a3c4c7a08c7497972b0c9cd8499241e388426e824b27221a543468b9317d62f545f0907710121f7c5e7871f179626ac0d891e70abd2f3e9c884990a4e13148398b6b076247b487180290cb6051c1c84ac3a7364e445618ca90ce213742938499097e03ec839935b0cb60ea48714b158ce2149c26a89a4958b149c24c85430d8e135c98a4ac381ca4e6c293849915862f3c5628b150a152f3e9cd907301ca2b0c9ad852709324e443518bcf0a160c3c30c4bcfa7224e6c839824b01ca2b0c07d8499083203cc871919b0be211c417f84bd19312c569cd907301ca2b0c9ad939109322b1458a865b062e079258ad39b158a33fc3598d68958b4e6c839935b01f612649c8841901e6438c126865b06321ad492b4ac38d2a1a343498afb21fa2faa4d2c5431b42031c640475984960bfc005cca127220d2c197939b0d2a18f43498c9917da1d6433e878f0ed620041a983550f7206a45618d6b1936002c27385250af2453c0858c75134a132c64a8de12052127c28249a5962a2b144d2923d179d002e64d818701624e441a5939b0496149c8a790a519fe042c7788de118ea323c64a8f41053211540054d6b99420cbc34a86930eb21e3c1aa939b0496150c6b54f41993633fc2658de119292b0e9c886950c8e191473b80e505de12bc07c8ac29943092c5ca4c8d8c5a4932640c5431e812b1e2578f6b2409299618686a6941306c464045fd869218c435e424b991a092c2a1939a84971a3c5ee8c8d2722152c654824b05fa17f2125c34325ae4c2495a91910ca63fec12592688bfb4e44191834325ae32342a5854d19421b2434a8693227a0dbc9118bed0eb217f43b58b1914ca2b1c8e28a08a27b1b240e98129014e32ac90e85f08bfb32342a6854b0a664e441a192d706461b2434a863d0d2644f43ac81a90ed60dbc9118b1d159217f45054ca98d1a2fa2650d39106864b5c65082fd2419) (ReplayFast.packedGroup 6 0x2706290852317e926ce34a89b5138226ca622cadb22722b92614c7bf155e2ce44c780e91d7e2d0a612d21b06dd30764af85e313b12e1e5c389f69667458c59c4a4788fa11fc9048bcf0a924da477943e795f24ebc1f345d7948e1e7a1f3cc65183a2d6a15bc6c70a56134c00a85df0cea031c2a48ef30c6a487415b83e70bae19547ee885c9347150c3cf401d803a2ccc008401d8022177c8e98629003a4ec430188ff184a268c9eb93bc984b2f648a4401d8cea162400e8eee982330449d44bd98d1a2d7c616917515f52e1e2f18b5a966718a46124b2797f6187c6224b2585be2c322ead3d717ee148c4e343e78bae0f9c2ea8fdd18512c8632c91ac95fb46f42a74ad98d221a344fe47858cca1e122bdc57b15fa2b62508ca11164e147c5994a118a361464590498d931a14742918b2692b7256c508851d12a926364c4851b131928368bb89d0934f136c74049a3941a14849d1490b8d221a345c347858cce19a45a040118022178205cc525017107ce8ad828c8173193c485401180221e142ef8589256207ec4d186e8805f02e4148401183e6004401789a683e71e144d385df002200545928bd9093243ec1d883a9187200a433a81f307012f668e8914f17b1269e8ca80110f0a162459289a70cea4a248914b258f0a2c943349024a32b2c94334878513524096689800b23252c9658e87858f0a179c2ef8589256227dc9c686e88f0b2c940089195005f162429580150bbe135c017931d23ca41143c28651204a079c8ea51a3a34626f428a89cea347148c28b8c02a24714ac89151958bce46dc4fb92031426257c2918fb8a2ff2cac291898e805f135c07c802f1a71448e2a18c57249a037c81e4ca386461b3c33a83430e76327c8fb86bd16c306846514b258bce27dc51e92032722284c374866924ca468a550cb2b23b62d0a4c3c5230a2e2c92008c5890022177c37489870b124ac40fd89a3a0422c724c3c5df256207ec2f3874ba04227da008c01117a200442f38a1c894f147c7dc402f8d46072c5b0905106c50046374874b0022344c2538b1d14ce00bc4bbc1ff2041129e2ef800b094e2a849e78976894f268c4c340118e96177c00886e90bce00be2ef802f0a1e147c47f867d1002202c3bb87b90f1e27dc810919503f6039425584a7123641143518a8d27522e8c539814304b62dba5f0c0cf18be2eec5aa8a93279a2e12017d12301ca2f8454d90af005e033a5f0cbe10cd22d7c52a862117ab2f5432150af8d221a345c54be18cfa20043dc87630b12464c30e85a9208a0e540fd90ae80234f4400881fb1236411430e93d710e24cdc8ba93d88e971d2c564874b14ce2c7481081ff1415261e005898717ab07ec5ea839512351d2e37493d317c207ec81093df16be1a343a54be1a7a60cac3648675002a177c48d9045072a187486c917f251223fc441867d10021ee49ea851f1656300c8ca854301ca2f8447d53d5a7aa2f528bfc5df12364114350832b0cea033c7ca83b3242a01148bf53d38bbe4f4a9ecca55131e4f6459553d3a7a64f4657d8aaf1306292434693d0a7a700440fd90450c3a4f4a008d02127be00449f0c68d16bd4f4e48d839527ae45d45af898f0d1a4f4a8bac6692386465434680e913b5344e5f4862114cd261e005865d0d321dac810898701d245d4689474b865640845af8a5503921d2c729c51f16551d2e31090d9169a14a472980e51cee05e4586812f0e954f7e1ce8b2b20422b52008c0112042192c5af8a55131e18849eec5211a254f6e84d8aee80234084008898ea7b301bc0748caea7af148428f89bc96632cc428a8b20a7ab191425653d3a086394c24780e9154d4f4631093cf8a423ee29e6c2331a394f2e0e880cea7930474091836ca78f0ea481253c58d221a3452c490b8caa150c4858c809af70cb47b94887910e35ec35d53c381764bba8aed25703ca18bc20d42ab843e0aaa6b6c60322ba178c6208c2b1ada27629e0c1fb0c854efe50e93bd8bc630aa9ddd07715c94ee691181d906520dba9dbd29115f54ed6021804702fd4ece89e8547018d0e062c48d29070247529d8d3af0bc6499a9d7cc650c3e303a901c68d2406002a9c8d39117c53d2e29686cf1e9548ee34d923a915b18a445c4757915a1d5c61348ad8a3222b29d6cad515f6103457753ab9dce4dfa9d4d09b095a4e9e28f8c02a74b14947b94a0d941a148c4ab53a38a3e25529d0c5e3152d457650c915ca73f18a41f44c07804a006c7c08629180d0aae10c82ab05194e761b680c505a9457650e89ed22ba257a2f0c5e11416178c5f345e18bce178451d539b839214c294ad29514394e462f38a36a6ff03cc9074785802e0ec49bf85df23ca00542d486550c9e1e12970c21f25c1301e00a85df10ee341c2d44bf38756478a50cca1917e6146428d85e31419286650c92950a3e178c6034c258756136c9c84a19984a178c50c5399836240ba8add15b05214e462ef91e5002a16a432a858f26d94dfe00a85df0b6216ac1d88d06a6ef195c0d685aaa6bb1a3444b4bf38a32146c5f94d1381d2344a1d2c4db1c420e94740535b8a36464a9a9c5250d4d4c5e1fe812ca62b005c04152ff8cba09828f0c32b23c14b960df832b0a5204f496dd2f501064a7a0fbc1f70c2d4ad626b81d725c94a5628c851f1421270628a89c0a4e301140bf524d8932)) (q (ReplayFast.packedGroup 6 0x125c77740d18cd20154008867910021d8c42b80e5258a07ec16f84a50ffe1db40a9852f16d6034438589fd03c2033c1938629210a4ae48eb83b10d5527f602a8011094a054c068870b0d2e1a344fe80cf16de476c5f049fd8cd2004433c88010ec6215c07292c503f612940a980d10e1614bc5b582df0ffe1db4314832d210a475c1d889fd16d20234355c20901ea47b412086ab254d27f634b852f16d642bc0a18b6f0d1a476c5c2470b8cd2004433c88010ec6215c07288090fbe1dd434691490c3e46dc5938c0b120e2dbc1f48c03092e3b842fb8b1083c32d9c28d8b7681a34b14334867910021d8c42b803305be1ffc3b68777279a0cc49998d1d0dca0be406881e104021c2c077499b865a26664908362866f260c28b8aee82070cdc08182f8932f0cc4999815518f525d642b90a91621015602a801113fa266c02a80110cd219e440188010cba456455d89750932265c96785171735265e4cb922113312aee8ac8a5892eb1d8c9078abb01ca4b3c42b89749577483c07288571575297e2a1912494071a3489149fd957e19a433c88010ec6267c91e8baa9337015400886690d1a266c8ac867a80ab432c0e5869f0022280c55e86690cf2200452f8b9f22b62e6473b89fd175e14b4334865d00aa2e425ccc68d1732464a5cfc32d0c5239aa5c8c7b90d1a123c3c08581172224f45cf4a5f8cd2297a55ec6690cee069452fc67901ca20043b18857157d280e34f8abd203e297c50190208d3f2f0434f83271ad5407e1968bc11755280e0ff8a02834b14b40e584e1267e3c4c0bc81750d3e15dc2be81a5203e005c0854bc18a5a03e426b8def1a720ec45e08058a26721dc96e50cb97764564334868d2326146c5d150af8932432c8524ab3a3162bea52cc6690d1a19ea104cee70cb242bc120820922664dc24fec2df1565278e8b1801113c61b948e28a5893c7278c12d89fc9aeb146c5aa46e58cd2458c37282211ae946561618a82a2ef471453d5137852644dc14a51758d1a17fa8b7ca91205e29c28adc62114c5456630f8ba295670b9455951538c46147c1ce93d497eb2fd49108c1ea29f187c59551238c424b1a857cee7048233d23ead2910fa90f2e1e5838b097d24be26b892ea0e7198496743118d8e0c42827c661245d3f661a1904e84d709ac7ec50558cca4152211c46108453d563678f54874b41cc1d250898d9e4ad211ac19f04692f2e2968bca820314a4080491f864a247a40ac5ef1029182635086089873009461c4cc980be3322831c6612371417e348931a901b1a344064f239e4618527adc5151eb51f6628887d88e33146433d418b8d961c6209bc18b026d41160509212a04b17a49914fdd80d245626a9c0b11aa51b4e0c386d288470e3c2114fb98c4e4222777c66122dd21ae348886a9bf71894831482d86f620b252cc33114b137660088afb269a2d7a6b6c6511bf531fe0088b7f092617fa632ccab0bfd31865d58b39185a29ec9e68b74988b4cf481e4c299852273428a89ba9853145c2918c00980f45dc506852318112f563648b0b8686453206ac1d10a5a477c06a929e9433134c49791e287d314a473b8101035201f42ad85331fb10f9e348868d1615015636392890cea150c6308c57027a409a00ec09525c900461f38b5f0d1a01545aa80110bbe2e1c595851b0c3e00745f98b3917aa2aba1f3cc2900220f9c2c4801d00aa00542ef8a19153642bc06791d30c520fa49588c07187130a61f385df0c3a41140fd9021276d286602a8011003a2fcc3ab8fb887cf004400e8bf300aa0f9c3468669276228648c94055803a01545af8011168630a459c868d18fe2caa614c0f920bd2b3634d869f0519268e28993a6925f1b3c7858f5480ab00740088bf30cee24bc00e852d0396004427085d700aa03943cd4055a67e3c4c02a805725ce4e0a497c01d0022138400a86cf1eaa24bc0728a471345175e2eb8ada93471e6c301492f865614b48ef8f731b251f5657d8af515ca24bc56a45d795f62b94948935d15a9121e9d089e487cf28f42f18c64856f42bc3f041198cd227c200ec2b7003a00442ef811907ce25e42eb43e7803a0adc00883e70bbe046629584d3090e417c34d81190af90f9e1f393bf183a2e1c074879a8f5b300c30f8c5487cf17541f3479f81d21a34290839a887f1b241a192f8856f197499a82b715f61a3494887d4856f4cd4008843f0bbe1e7c1d59021056e07ec30e85b08f3f2e1c0089335087e493c8db8c44887f10fc99a85d795f64a44557866922a62b6a236c12f02bd10fe6b6933507cf004432e88ff07ce408433e81fb10024d0c30e8bd90fc10f9e59c898f16562d7c5a180e90c3e1a349c742b7a3861e6c54d80e5246d00760088acd003a0adc4d191a2856f4cd400ecacd00220f9c15b860300222b341f389a3003a11b454d865d236e470c4098a55131e2cac5af8b4d0f5a01bc6ec43e7803a10fc566846d002246dc1f386650f3e1a3454d85d718bd1e7e99283e6887f004400e8acd1dde2bec34691b708da197456a8a49130630a4037853310261e7c3d693ad087d3bbe00e91b7159a311600885df07564f0448d4acd8baa2b324d9c9b51366148c5f7c51717dd30a632e87fd15e92b3600e91b717b231148db865d1026470c6144979959a25ec28f8978959b14842918acc938327044e2851f1375) (q (ReplayFast.packedGroup 6 0x15602a8b5f06a601547298055167201542d8869f22fe0d4a3eac987131214544c5470b980a2cc2372c7d5210916c602a835316aa1a5c3468aa086a7004402a868d229e17fa104d1f32399069600885fe80ab015457d82df00220694334907501ca19e440185b10cba08241a986e5138221cc61446e583961a7c3728e7716da147c5b946e58d2e2ffc5fa420997421454291851f176626748e38ba8834b08248db805515f6004496286e503fe19a416f9075034a1fa4385895d01d2286a385c05515f60b7c008866920ea03942d8887315351b9602a8afb05be0044334820920ea03940d285b112de03a453c887315022a248db91b0834b01541048afb0cd20044372867910021ffc40587630eee1db43c789e30b62015457d82df002219a410486e520ea039434f852d03960c9c73b8179236e1fa434781a518011b962d880550cd2004433b8ba1175a1a7c5d48dd9123219e22d8c5b100aa082457d8669002219e4400876310161e3c3ff876d0eee278c37243538cd219e4400876322c6202c3c7877704b60d4a372ca61238a28122d8c0550412033c603805504122bec33480110cf2200c16f907501ca20043d4876322c607ec06786e510121f7c2d8870b0c46099c00890051fa226ea385c61d152225bc93c81b114f221348b78d128b6301541048afb0cd2004433c880305be41d407288010f521d8c06786e510121f7c3f4870b238a16c43fa805504122bec33480110cf220043b1880305be41d407287a90dca1fa440487df0e1647144ae47f5a47a286a2d8c66900aa004433c88010ec62bec10482df20ea039440487df019e200c3d486e50fd21c2c8e2868f145e015457d82df002219a4104907501ca19e4400876322c620243ef80cf10061ea437287e90e161a3c40387a10e4a149c5b590af025e16c462f8fd104ca1c422d8c5b113751c2e548896f151249e453c852714e237bc38546e58cba29845dc899d24f214745d48ba1237648840378bb30a4e382c6f7839521722e4a032c06900ca41821a9c6690cf2202c3c787ff0eda20043bb8763258a0b7c83a803306623b8c1a986e510091aae292817687d314949ca42098cd2004433c88010ec60fa402a8afb0d5608244e087f5247a396c33480110cf220043b18afb247a215c32e889f0fd24c7c75883250d8e4e923fac05507d2276a104c6ab0cd21fd4008867910021d8c02a8afb10ae03941f484d70a56483c26383b113b6004496281fb0cd219e4400876310ae0b7c3ff876d0eee252c104910317151aae008805515f619a433c88010ec6240449186ab247a396a355c90100aa0fa433480110cf2200457d89230d2e1a4c31492c503f61ee44e286ab1391248e31486690fea004433c88010ec6015457d885701ca4b140fd83e9109a304c4ed8c5f0cd2004433c88090fbe06c48178be892030fa402a8011120227045ec87e89203015460987f50022015457d92c503f619a433c88010ec6215c0728629109a0fa440487df100e1e84401865d244216c429187e918be1c2e0d8870a909b136c1d585af0caa130a385d02f001516c6008884d1392274450689cd1646149c24c8e0b0d222dac6f783950762264c85790e31356051c8518edd13ad0fa65cf83e8834b19a4008867910021ddc097933300aa1d8c55987b9100619dc32e81a5244216c428f93d50fd20e7400545b196e6050c60f43e980aa1fd433480110cf220043b18ab310121f7c4ba85b11812240428c83e90d1e1a444cd8c008b6325d43fa80550a3e16c43498c5f07d318a433480110cf220043b18ab310161e3c40487df0f721ddc1968afb258a07ec8ab870b0d562de461a892307d11aae24786ab1e7916c64ba851f0c5219a4008867910021ee402a867715f64b148e193d503f60e541ce85b100160bfc2008c9893370fa45b649758fea015461686290cd2004433c880b0f1e20243ef88010f521ddc401832d01f214bc5f98afb258a07ec8429157072a304c19691d7002225d434b8b2718be2e2c8f383e91e8a31524bac32d0a5e004432e92211336146c3f489750015266e5c18e93189525d68f3902f163e110a48cc0e510021ee449e81a517251fd602a8bbe8fab08149b5470b89222464355cb11072a15fc2d745d780d20194149455f8c3e4912236c2df18ed0cd68db867a846f1a5c4d940b583f6455a02ac0b500221a3402a823712f24a443f4423780aa02d433485d50669015605a85d7046e072c05a866900aa004433c88010ec61a3442b80e508da46dc8a4855f0a3e268c5398e77279a2dba2afcbf718c2145473b8c2088db19dc334867910021d8c42b80e5034a072c4cd4237816a19a411b89c30faa0cd634691490c3e396c93c89bc846f02d433480110d1a08dc8db87570cf508de05a866900aa004434682370af64a4433d4237865a18a433480110cf2202c3c788010eee4b140fd91570eae1c2a068c921046e0a5205ac011016a034434f86690cf2200432e8983259e2b52068c7d5016b19a4008867910021d8c346867710ae039405a84d70a561a7c439897516d6108406891a3229103462fb82ff1d2902d602a80d1266a004496286690cf220043b1885700661ffc3b682df1d9e202c3c788090fbe1c9434691490c42187c59389bd1816040c9028fd11ed206c4299853b0a6a0cd42af8c03016a42943fa846c83c3) (ReplayFast.packedGroup 6 0x3a044268a890bfd246e2f5891a92a746dc32e867f10021d8c4a9896b12e62634529896320e629324b9ca4312e6280c57d495393be27cc4a98a0313e928be26d936c92ff46dc8c3917515f525ae3b1865d12fe2634548896b20e629ba4bfc97f15a24b3c57d495b8ec619a48db895b13da215c33d80e50d1e1a3451749a9865e356a08cc119177e18a433b8d9913520b3c04e49a98652248414a4119994a295463d8335196626a4334867910021d8c65281191cca325c64a84811ca64cd453989712386215c239835302b631ba652cc7b1cca04647398335179e3292739c669207e4712732c3350f51329633f8f791319325e08c833518f6325c73287a9090219fc4008763131a4cd45498a6714e617fc2398ca49ccb046433b91b7216217c482d83b11362187464b8e0f00b2047c04c8e2118f24d2264bc3350902046463d867f10021d8c3d48cb3131a394c99a8a6714e611cc2ff812b192d394e19a8a92931b07fc8e2898d0c8532ce33b91b7194f42c44c9c9930be11ea632e8c7b0cfe200465391870f5226a42ff868d15f6416c1ca8af51306292456a84731965329e3498af5130629249878ad4945f382c517411998f60cd45e0848112b62efc33b867f023220243ef8a371416284c5d889c90bfe4bac2998ca713fe10fc2f8433598f6394c1d584d320b6217474088ff2346195454d92dd0669394e5df908922ca116c06184849c8f215c1779121167138de56d905315dd275e57d8adb15ea2abc34689d6846f19dc11b444195aa2bbc22083a1213536163ba8af915de2b9455793ad0b02125c6a5c387260e2ae2220d1b714924eb42204c25984a36146a54dff8386074c62b4def97fe17c26ecc549014d365635282949acb3ee402292e89353002c4d485fe8bbb17c4312858b0bb92efe02a8bbf216226c45ff44b38966426c99889cf1aca2bba6c2c623137a49e456a4d4b949248c44b84d29985630641dd8bd0977f0154858905b07f219dc5df80549a3b1d1c18582e5155d346e4d893549a23172c7878d68998b09045024cb1940a4bbc04b82568b5b17c42d64caf8d9e4d4a63dc5df2162004253cd0b107f2416a52dca7914b530a66148fcb0086286a63bc2431e451bde37b8a408d871b0c12a4c7380d22812630c62d24ad315e49d880c98ab4bec856857c989704949434c4388ba116c3604c359e6243b24f3c961142a01bc4f3437f8b220dfa37bc6f71785171e2c8862d2556171c8954bff8b16189433a862d17fe0dfa1efc3df029530a69798fee901b18c431780a686c308cc81a83611019291e20581d10d92223c523847f08fa26dc7ec919b0d8218c416a4b6783a21b2406a8b672551124e8db801116fe124c33d4c2597ee188c53d4a798c462dba2eec6750c5a29e49a48f0f0bb9307e8158b9698271b241a2921c94f318b40f792bf14f1302618586d7180f08bc602c40503c92f3e52a862316552eb633a86270c5a4d245d68f2a932718b44c989b11ec907666d08a4703b10466333811883b3150c2bc81d9179d30062b88d2897ff495c6b485eb03de3d5a5fac5eb13252fbe0d886ea97c306c47b84b5d97c22d143358b5c97c319b43378c4297b3189410d89b124692f064f2862314252efe2f890b097731db49934bb38262416258fc3a722ba2c7c4fe4bad89ee43d25d4c5df08e200425d3c6c90142028c1a3902897432c4454e4b9d92663efa538cfcb14e22a325bcc6c70c5a4afc9cb877f047e2de25cdc6750c4e16449cb937526910c7e122831e973343ac31b4b938d463d442d780671a0d2e4627093b2971b186430986311f7d2e2e8ae838303c92e0e6628d1b195d2de62a4834c96ef1a443468b8c96db3bec7c486bc96d349cc35d46c3849e3c5405080a50c624d943614b67a2f63df40d086c09663185430b859508352c9e0a6819f03421afa58fcf1505660d340138d949623188c60b4ae78a9a32c220ac415157b18bc3094abb9f720104974461ba002186a4e0d09b17ed157e4e089b51002200c2af4ab38d6649cc30949fd88364a6c4fe4aa18c6235a2087c97500d2043c8ce8028950304c427a4a798b2218b433a8e1b1e02185497e8b9c94e3011450d4a6196de147c5ba431f863e29849784a6d9cca07922a2c545014d298618c819f063d1dce3b983cc94373f2c04180951ef928360a18529093e106428543938ca2193c1c945d39b262e9a010c5d300423adc1eb8eb2940b4b2c14649fd8c5e1b024f1c46121e9275e334871893a3360c73c82f51c59273699a867a928701bc8414927924e250c6a549c9946e11cc50949c5a43a31cc35e49bb88ce43d24dbd209184926ce6f08fed1ad126c60f785cd24ad26ae4d585b70b723a424d5ce290b6a38d24d1ce9d1d0e10dc67e499da0b645cc0f241bb9db62b9c6888e731daa391c6ff81870896017414d804f0375266e71d8e3707a638fa4c9cde10b9635a24c5c0c523e1261e15a824e92eb185430b806b021d25be7e68f9706dd06ee05581ba92d339ec6c282f51c6122ae13b88aa837303240dc49658d6e0dba4aecd2f1fda45a24a5c52518ad21162f48844924711cc60b4919855e18da480c5291ee5227e24e8f768abf157c5f789b0909b2134291851512d121364b2851714d9201601281488feb126485783830a1516c628b8515136d122e21284371a110d4e817848b1dd5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a348ef8a1b1f420a24676888f23361adc32d472f9546145455445d58232124c2ea41b98232124c0dc80548af72a8c54f8a4315562a9c3488c74803b038c08c849300aa0cac00e8a110af6171c364890123f231ec2ff45c7a29e2d7a2bdc01d01c6284408c849318f646dc06783e70bfd007608c849300aa14b445680e3003a1c2c24993e118f646dc2ff401d8232124c02a86cf065619dc480801c875f0ebc1d3813e849f162c2bd4173864e39aa071c0e3049e124c0b9866918f62a6c39741738b8e05ca397c5dd24ce19ea38cc6290a5e3caa0b9c11902e6093c0718c7b0cd246dc0678ad90cf6177651b851b142505ce82d90b10cee05cc63d86690bba093c33c880320b642c407186770cba0bfc5e089b1252a2ffc3f985f107ea32622eec0e30cd2046463d832b0c4a1b246d6865d178219e440185dc8d3f44049e3445b84263d5422d81d10d9e14b49518485233602f435c8b668bbb28c4253d2211425093e08c8b9f0232093c02a8c7b0cd219e4400876301c627b451e918b03a20cac3bb852d02f204bc4f292c1037227fa127c1190cee1894858905b049e12cc2f886251cd60c9c3638f4b127614b41f883f5163e2a8460d4441866a2bbc9108ad4849f046482d90b10a5a1b1c2a18441158a189408c905b049e0e5463d86690cf220043dc80e30bba1a445e08a1d094e284a2eecb7514c23cf45bd444187e20fd42b9424f864e1aaa071c0e3023211042ee80550a5e093c63d8f9d0cd219e44018e73019e4f148db865d152641c453945dd82321a7c071457b9a224de2220c67701c642c482d81738756264a071c1190bba01542208629049e1c6463d86690cf21ffc3b68f4b10021ee419682df0e5e3cac36487ad072a4b7432a86570c9e163c2c48b9723fa2124146816d02e615ec16680e3135245323d6c7ad18fd1cbe19687c3072a4b7432b864f0b120d0c364872e8f8731ec334867910021dd43dc87c3182230b46138c21081a44d23e1c9c118051eb672d909b0f59177633b811908821c6468690b10f8629e42ee47c398f61c6408c84410c52162c82d8f231a1a24ec127910b0cd219e440087b90eee08fc11783950f863474819812f065e3eac36480e5109a06fc40680a70c2610544fe484d865a05d413c836e8f872e0484d8b748e3311042e3c629023214a42498f2b00a915ee314858f1a0e01f48fe44938cee42c44d88a791bdd110638c84410af6171c334849288831c6408c857b00aa093c63d8e7303a214b41958c7b0cd2110433c4719849e31ec73987c30b8e15ec8db866918f64f1453d871915251f0e08c857b0bab015433b801d865600742a18a468b8f04642bd80550372033a220c8010f721dd454c8a7314f6110454541b983a23d2c2e38fc9201206e22bdd05b0af629e479d9039007e02748cb899c8af7046482d83952162093c63d857b0cd219e473988010f7229ec84d8a8a8af70c9c2948a0d02862a341fc9214849f2b54334824f0af6175457d929115f61a349ad8af48bab1a7c08c45ada7b62b6a2bdc24f18f615ea0dcc40b03a214b47e4913d11060aa4654401d88160744367832b003a1f0c2a180b90af206e47d8919b02460d148ef88fb20a24a242d645c783a214b4367832b06863f2495193c923be3fac05d926905aa194c441457b95f64a44346866915aa2b6c28f867a8883415c56e9052849f093c82d83ab0cee329a127c4410cd231ec56d867910021ee4127857b0cee416c1ca90b113620464256848d0c8a175453c8d0d0be23cec81c82eb0b8d1756127857b18f6174e19a85fe849f19dc08c852d0c4a3b9417f90b11362416c53c82d31e7640e4707803f024202742e9899d012e0c9c1274441823218942208adb08db1b249194441823212943128f4b0af6416c1ca866918f619e440087b91e7a2b9219aca490c462b520ecc0e91126439c33c4119823231ec2ea81d916722abc4c780e911fe19e440087630f72391a0ecc1190baa0cd463d81d9185a396c52c41d98cd20cd463d81d90cf220043b18eed247a4eda0ecc66918f611b456a81d9159219e440087b9127a2b920ecc46d066a2bec4ad8669023217545df8c7b0cba07641948629195e4d0c9d68aef15f212442c0867910021dd46a541d988da0cd457d8bbf023217544ad884d0cd231ec32e867910021ee40ec8af90b022b946c2848f1d7e327c983932e83b3246c0ec8395088111b608c83350baa213463d846c92d7075c143484d909a276a4adc335023231ec4ad89d708db19a4236495b8cd20cd463d89db13a61a3438c49538fe219ea426cc7b14b11ea60748af324790cd682d90b107f20cd408c87a9131e49e459c47a9866a2aba259d2890c5a19d49a48c8118f10cd633b90b10be204643128bbf066a12cc5d685311e5512ce08c8335138631ec334867910021ee43b1905b072a1ea42598c2527aa45da19ac677216217c482d81191e7640e45df86cf066a35941758b9a866b0cd463d86690cf220043b181190966471453d923d12e112ce50e923d12bd0cd63348625177e0cd41948caf20b6359408c897918f619a433c88010f720e542598ada866b046463d867910021ee45648ad51492454c56d411982320eac5df8335065218a496e86550b1a163c9818c73145d0cd663d833502320eac82d89530cd219e4400895b0ec646dc4bf898d09b6) (ReplayFast.packedGroup 6 0x1a644088f6304be0df43b58f5905da13c40f180330e252c6e34e869b065a01ec9618cb6923f247c66190ec962b188c33087f284c314d4288881304c21f440d48b1a886308bc60284f4885f27dc4f68a31143a257c24b87a8858b26440748b3a84631bcc217843108a2018c05582a30dfe06d40fe8231058a09ba50dcd8d0d06362a0a7ca1b029d2a569da820694df400c88647f78fee203a005ca6f0bbe002c5f68011216207ec58e9021159129be0058bed163a00740fd92c51591299e7fb817c94171a64869867a935b37a47e346878ce61a1a17dcd0d1aca416a149c2df041e0bec8e2400b95920a4c5b2867100162e5417e930880172c744d68a670016177c2f48be7141623b610783068017282c4d68a6711da2f4458e866100162ffc8e28be30ed21dac5eb85190f7e1a6424784ad14de344a4d6d2d905262d94362862918fa143c19288ed17a22c7416f86610ce2177c2f48be714162a5491e89ad1b5a34345e68bdd17d212449bd4a958cda083c19287670ec21f943b682f7065e1af43bf862b152a2fa2476cb1d05be0a4c5b286710d8a137482e8a0b0bbe17a45f3820f0cda0c1c5338629178e0c944d69199208a1a249c4832f17c22f8a344c3250efe4532183d1c5058641ea149cb1d162a2f8c564867117ae0a4c1978331172a0bf4344909d17a2320c4d6429391da17a45648b1514162f9c17093270ede1dc43b187770f12419c7a4830714ce07ec1178629163e2e54194892105252c7e5f1835522ae06c49a048ed9e7e23b417e8b9491db2c7458a905d14162f8c5648661060219c436288ed0662433c5eb84dd14ce2f44247925301d226b43d68bcd17ba14d47818be908e242c47ca8f3b169d2c563388b1517be2e5258acb1d15920c043388a0b03162ffc2f48a6717ce4df411289ad163e1dbc58a8763242e2f425ffcb1d159219c48e281ff0586062c3b385df0bd21d0476f8be6978f1b149c0477f9a1a1dfa5a9c49b0ca2195426c85e923aa127432c868516a61a6c6a682b0902b14ac363854309323a041f4816519a615cc67f915507060714053914b101a20525dfc0bf04292d3e102820300510dd6378879706ea0e8a14ac6a50d420a4c14a82a9214d2cde2f492b094e314bc7108b371a7212745384253819e094a519cc53169e083c5194453864a1b241a184530efd2ece3638c90934b33644d24bad8756416a5cdc0f922250a3e04b828e8b97172c7f6447787a611da5ccc3131f1d22be45781ec970706640cd913a96f338ec1108e148117022c4434b73944e2d9e8ca8bae86ff18b41bf4b5f814a401a4b6c20f12d924ae495841a96a7130c26386510d3a1a12594c0c324c12c961568f5e963f26b45f38b1d16ca2ecc5ee4b09a65649ec7af4b019a5e3fb435d4af388ba45a256ec69d20812b6623490188d0f17a43434ad18362467a42ecaa315422172562cb9922d12aee5c1886707a62aae66d8d9d19b6332c6904aa9a1ae41347af40f3897e0ea40794aa38c52163c10185ae954319548808ee6805f00bc0f94a9f8a56135c9d58ee7075212fa548ce0325e2483a544cc311382277253cc6251e9513f627e854e94df0e542384a6185723d7a52cc1e725c1294e495842081fb14bc07e804924592946631851b182d248e631892317d929360aa8f4693b7276c55c4285850a0072508c241254d0eb631391e3264246241d6865518ee3b9a249c07d092526be034933a92b714b40e5901680cf14a455b80669223119423386c091cb152c31988e488a7256c9af440b88160b344d7440b83a2102c109919b07d23f24488413f942204fa0dcc52f0286114c07e80491c15046608c81b91ef9291e95d81ef2555290e11792ba81af035c1754a11849a20b22d8c5b1189a14744e74a03952614744b849f5804a052a4f9c2e116490be67c682f88083010489b49df991a2de24edc69112a5269e4d38aee902b0d24360461b8a96105c30d47f58a56487a34ac5270fe9165634a9048882b165420a45b18a2216c2211c6550845136640a84d8838314b40e0409381264ee2475c51711d5275e34b903693870cb492549c18a422f1a4d7c40b1941019e03389ae935306247d34805900a452a4c9c6371a56118c23486511e6d26361078c5a92ff0cac7aa93c923bd25e68b090f48eff091466190be8a8b18b43bf4541881614b42a0854487bf09147dc8d651576005c00d8e0b12e6195c1ef8d8092e742f49b0841a92b7091448f92d5178a118c83646e3853e1b8a480c1c92125227e968892a80cf019c03585088f870cac6d647ad865a2402397ce5b0bfd01d605780748e3303dc9384041808232c22eac6910d1a2dca2e3c48f209d157e32e86790abe19ea2bdc5af07f216aa249c52f002e03f47e5445b8a5e47820dcd31501a904660e8852d06564b6a071c0d91b3d03560e8852d01aa326a00ec4930232007402a871901c6124c08c85c718f606e406783e708b608242ff445b81c6124c08c81b9019e007463d857b0932033c1f385c70a5e43ec33f85ff0fea2004097877708b62c0428d8b0888b7116c28d8b292582293222dcb53258229420dcc0e30926046400e80550656171c2978c7b27c23d2c36781d1037228642ea845b0bfe1cbc3d687c319be03945b58179245a1084449c651113d1f0e5808515160d1eb60e8832b0a5e166c1d884bd096a)) (q (ReplayFast.packedGroup 6 0x1cc03b8fdf1c5101de1eb803680e70ff4717401387aa00e47158f0b1c4e00dc0098ce1124201dc69b80cb007238ac22883d107d601fc71440379c5e38c401b8081008b01cc02240819c6200dc000925880e701dc69b815b00e501164908ce0806f0fdc27083fd008a100471380391c5638b421280b307a238a471980371b4e068423b87b30f621e643d283c3214226ac27488f0806f005401c8e2b1c5a109405980771a6e00d41bc844f00a2018c00080cd02aa01cc670810511aa206c0408e1f1c6a38041578d3f006e38943ca87a701121b442f98e1903ba09e41284105884a00d41bc825c810300e471584250002235440d8e1f1c6a0abc7e7404583520fb40008045071234bc04086c50d0d020623283c70716006c0008077008a43142738e0b245a153c04081a119c21d74082404588ca159c24440398072338414c8ddb00ee34dc0ad823100e500e614c8ddb046238b4059803908c2011201cce2f05c6061c14c8e2f00ee403c6c9832d007215a42b092e72726140424a40399b2609648078153007208c4716844900a2061c14c8ddb016601dc69b8f311b4e4b9c02f80cd030214a42a7841f034e38940448e190c223ffc71a8e1f054e1b820c3c2991bb608c471680b3008b38c40c38555008a06dc0a9900e808b38bc02282e39f5238a2022c0451c4e1cc43cc8e3107ae3e1a14cc1271c5d01fe84884cb0e2e1e7403f40459c5e01dc69b804519c208c4039815b024e376a118c44b1c5d011602280011c5e0fdc02c4151819a05548438d7680eb2034647407380ee34dc03980cb1ae6033414c40739c5e01d41ca8e2d015e01dc69b8c8b007e0fdc0938ddb022a35cc0828e2908920544715838300e600b48468f8c80e701ac71680af0aa2155471884611e62369c039813788e6002a039c04d00ee34dc016800100e61fbc09b8297245238920a8c44903060134057802d00ba10a41bc80730df6378c37886ed0aae1c247cd86d90f2203b48e082e30822132426685871179041603a81271bb604546b981831c5a01dc69b90c51c6208c42aa8e2b0852378a03ace2d00ee34dc0168c891916389c01586f10dda1c247cd879100ea0f441e983d91c5238bc71983730b96378407780ed1c6a38ac25584a91c9217e42fa8127022a376c6b9810515c2470203ace2d1c4e00ac3768791086e01dc69b802d00da38bc03a8e2907da0e246f08bd71c56049c8508bc9134214d40ba81511c610dce03b8d3701962f8a03ac449086e0f4c03a423187c23782009c18300ee34dc065804d02b602ac01680630002322464591c108f21c3c7cd85cf0aa21bbc3838731211603bc076842d094a389c01f83f307663c5c1b98e310462004a225c45700020ff4242440f816240321f2c0cb21210f5e26583d597c638ba1c4c001197238bc0938e2f1bb60fb46f08be31c4e38b47158425088e02cc2a880771a6e060c6f18ce1201e054c98287830e690a667898da682a3119479881a11a3238aa03bc1211c5d01d6057885100e5002671783ed1c5100067178001018638b405480091c52014422480b719c201dc713843702a2389403a84011c6611dc3d9879907861ae44d54151817e376c0608e1f00ba0f5c0618e2d01520a740c286f880ef0fdc03ac3d7001500261eb83ed001500060618e2d1c6200042aa8008800338c40008e29016e3384004805d00a2030c71683d71e220e240618e2d08960f5c0608e1f053a0a647128e1900ea1ecc3d887990f4a1bbc03b8e2b06f210a492f8fa5081e132c6d384e91ae60c540a84077818638b405480970c220f947568e0103d21d0c8258259062a0f5403b43e5886e49041c18e26871338d41c483e4874713a463c438980ba01440618e2d07ae0a7c788800884bb1ecc3cb83a2800338c4000825d1c560e240608e1f053e0a6471a92411c310f560ab8da684bb030c716844b04ba1ec43d286ef07aa0f960608e1e87ab030c716829d0532389470c80b719c20f941ea8e2687cb428401584e909d6054c11a8da684bb0f5c0618e2d015211d42148ce1017611ec70f4001800202dc670407587ae030c23d8e2c80030004004c0bf1bb5000602e80c31c5a38c422583d7012e0f943c886d3000200240608e1f089a38ac214807508220964132825d0be638043a18e18889b015c6f043e587ae030c71680a90f5e11d421b84291c4e38ac1f28de087af38bc0618e2d01320f5c2268e3307b215c2226c3d707a2172c1eb80991c6a11342b8c5711c4d11e60ad86f5238111365ee8e31018638b422680a9016e02fc6708ddb086e2f842aa847897bb030c716844d07ae0f4405490c51bc2389c7158063084a049c06080b7022a376c70f8ce11ae62f8414f804d03063eb21ebc3d1018638b40548e29018202dc05f805108920f4c1eb8e1f19c2376c7138e3300ba2f7c3778bdd1c6a0a7c7f9818317c704546b94bdf807e2f842148e2b07062f7c1d984bd1a6d2f8684581211a6d2f7605b8ce100ba02fc6ed80c11c3e030c716844900a2048408a8d371ae6032c5ef86f10dda3e6c6a9909117b92f7e84785a51c012f7671886b91c492f46362867122d239b435e4bcd9f0215d42514b95828629925b2caa323a617bc81c4b1f83f631ea58ec6730d091c4e7c890c926c90df687f8afe84bf485c3b08f591f6e1b5c603874683c70b7c34786611dfa) (ReplayFast.packedGroup 6 0x25c1f480ed0c6e181427184d7158503262a180ed0d8e149476640898af2150c3638309233640f436082af01920222184c32b0af20fa4076830b0a86368436383471fb20d1447d80c9061103b61858543193e1b1c29280a50132028c0eb857908ae310c22e80ed17c90c2e363852527150c260918fb084530dbc15e822885c74be44c986c0858b0ca49c9421387562ea20b2c465137503560b282131eaa15247d080d485831b241a180cf2796424c50c92a2856f1b2472b42a78bd22c720edc80503b50a862658478853346342d5427381d234f2134c2c51561097e3528319063a0ba484b41d98b1a16ba0dcc6230fe506ce098825e835f26ac7524135868235c2099c52103b103b675d8119011319442a04039955e083c4f640359142228c32e81b915b6012c577868f0922144c01c8ab9035e2afc0448af527762004404880b0e4a1ee43ba87e10fbe1e3c2d68e3704d209cc14c81b3006a14dc27784470ab100d609a8133006a1bf438480ec836706cc921919e8533012c0dc81af277620043dc85ad072a2ea401c8abf15720ccc84c82c113d909ce0258089056e2bd2134c131240a06c438886d70a6e14e41aa8357066609a41b4408991fe00e40d78abf157206e4025867d10021ddc3dc85ad1c6e0e545d480891306265c55740898112012c0dc88ff15de1a3c56d851323261894735832d066908363e68779181106be01c8089035e0834118c6c90c5a304c9cb8675046108360d781b915b6012c57785130d1e180c2e941af8d92022431280391572012c57781af1e96260c55789ed026209cc19781d7041909ce01c8ab905ca02240dc8adb00962bbc28984911eba0c242998779272e1dc49938af8841b0ca436481af003a27b40fd8089155e15141b78af90c060af410782291fd219fa0d7c1b906521b247b9808900962b6c56a801d0a6207ec4f693bb1002201c3ff87b90e821db42d68395073a2ea4238800b0bd62be4364803915720724557820f264e08a41979328807308340d78afb05f627b4101858b217a0c943128677191a2be49708aaf041e00e417f83430d921dfa106c04b037208345d488ff072a347c2d6420d809606e456d8aef0a261a3c2e941af8be601542f9804b275a4a440dc8adb15de144c248868f0cba20447ac83868097012c044cafb0d1a4edc00881b915b62b5428f85fe8097189402585250d8e1aac2a1939715f2022445c832513da2afc55c9055155d022602586c70a864e5c47f81b915b62b5428f833501122ae434886030cf502265248335009606e456d8ad50a3e00745d9898322ce01bc57286e722720e7463884e10015012e312801d03f606e456d8ad50a3e1974452808903560cd4524820d03ca4d2411781e915f2199402584a1185e260c037915f04e619143a888030f7619e40d784ac8097292419a801d03f62b54025804700862ea408088c513062004037874e841b007401e8419114a007404481ab14920cd40dc8adb15aa147c33b90e315ca0834126926913da2afc16982c316460bfc649420d914a022400e82070357162c85e8203040a4b3420c8028811302242948ae513062ae434881b915b62b5428f848f0cce06ac19a89cd208606be1ca8ba88357199c0dc8adb091e1a4457a86250be62b5428f865d114209644f6867d0dce464c40087ff10120e541ce84350eee1ee43b687df0016467c2ac8ebf105206bc0d581550a762be455782e5260e083418585851f79022655c869103722bd43128adb15aa147c00e829917522b9433380890cf220243ef82a11e562a8c1028abf112e10d45688559130614cc03342a195721a4456a833523b50a661ca8ae5011306e456d8ad50a3e02220dcc1b900160eac4d382e313da0a840dc800b249e2be49a288010cca0a9c56a8af50a3619743478ae51e8a450421387e083730a8457a8ad503720b8c4c189ed06a606c455f862905322bbc2938f2a85330a8457a8ad5054e19fc40487df05322ec2171c2a7037200744c18ad505422bd428d83351492459c03782e3159212042398c6f0bfd0b8e1d582e30d1e269a171c335054e2b541508af50a36254a0dcc1b9054f2ea41d586e883732b541508af50a360a9c19a89db15aa0a8457a851b054e0cd42978327019e18943538aaf0fd21a3c57784991a921ac40dc42b7962e2bba153c9ed0c520a9c55f8aaf00aa19a468686791572200482a877715f2290c77142a7955e19a456a82a115ea146c32e867910020cac29786c908da3dcc30e8625019e0ada150c2a115de229426b881485432b5428a868f0a561b1c47f8ae5092e0a9c4c1801d0cfa464c400861d066a4edc3ba817718fa0a82153c52b0d8e23fc274865d0cfa200c6bd84408543220455c840515010a6629a8ae484bb083c00042318b1218946308b19255a386c94e8fbf07c635b203fd00900fd061e84082b1204a012c6ab41818c4e2af2082c66124ed03362948b9481674b1452a4089a45641da040c54319020aec81e407f8d920b549048c4e80ef087433a8c6a80e71b2485b404580023a7474c8cfd1ca2371c6c38447015e0a844d440379c823b642dd8ec48027390c2dc8ec680130c54898400180020a646ed400180120004022400980120f440098e2707ee38ba009c0391c560de401b80011c5a15540598451084a11d43d980770f320f02000c0010026))) (q (q (ReplayFast.packedGroup 6 0x1c845328a8c82a3099c21283e30c3a02340a886c5148105464f680b9146e27dc13383e30602129464386db20421e6c019815087b727b405c8a3707c6109419382670a5e1984705922d146219643478a2707b60982212c3d5084a4c2c133442592be02e451b851d04ce281c0d884dd1c4228c45138535084a44ec19783550f1a1f7c2ad442584ce257c4f680b9146e27dc50384dd1c4228c45138a69092e19bc34781b105be0f8c3308f2f08122ba42a7832f0d7211844a383550c3a1e1c3ba87811dc215fc2fb86131479102610a84c709861a9459043e384ce0f0c52083e3234e28c21f1c0b9146e099c1e18a4113fe10244af8a270a6a1774509869113da19841f1800b08e61ff45e38bc0881327dc05c8a3702622fbc9858a0687c70f0c52084d904cf27b4133842487b749945e091431479099e0c6826685b727b44af8a1d01d2289c05c8a3721ca1f043b589ed10ae27da133c267140e1b345138a1d0172002c3ab82fd1e7e177c50989c9073a0f6c1dd86871475099e50e8a27091e02e451b800b0eae27b42048a31085a257c13381a91cee27fc34886c51426292c3d68bc084cf02e451b89ed143a1d5c0058a27085a257c2048a310d8a099c1f1832f22760b6c29989ff203a1f747a443e3817228dc4e48f7484cf28740058409146202e451b89ed0eae289c216895f04ce0f8c3c3426793da02e451b8355065e0d5c3ab8a1d0cc21b1489d82db0a6627fc80e86910fbe204c30e82671b5a0cb44f2442d836203a421690e50f821e3c395876b06ae0d5488c8fa305e5102605c8a370016289c50e85350812284a217d06910ad10b628e9399073a3f1205cc9ed0172109652089f7271a0072185c6c9061505c649d8170881f061420741359a5a04d2210c6672281107e1d5885c88030cb424940938d9e024a1fec08120250fde289872c87db162459b43eb8f0a2d721f4c03515fd0f660cf8b9886431b244db431196c24d42127c58f1a3503461fc80d0845b27f421041d58c9e2aca0e0c6cf12fd040e12792aa81f714843d440dd8cde040a069caa30dc9024e04a80928173289c33889ed01a627fc27186cb010228c44fb8865038204bc0ea8a1d0a560c447f8854701ba138c432852b1fe214cc4fb866f010228c424b905d05be1984003895f0a2e1a3c3b08f590dba468420285e909c62194295867101a627fc365800712be28ec2c08a3d09b207946b48a6500162c0412680b907762a7c62a80fb10cd07564fb89ed000e257c91e80e920d107060408a31092e27b406989ff000e257c28b89f710ca070450e842f247a1d843b48f590e5213d4407842d1425070624b867109c61b2c29583111fe22a44299854709e21f347a780dd90ae039406e92e3250e19640ea80a70e260d2419040d389c6001c4af80811462145c4fb83d9140e2194098833126661de47a789ed242e2874513852b092e3d742998ff0817b03a4248813115e223042e44007800e14b436381cb038202f450e87f509a615242be80d301f24c5a05ec007038202f452089ed11fe072c0408a310d1e1b1c296851322921874270895b0aee2f04196856a8383002c0e08a4111fe08b450e867d1002289c1f1c7b9127a284a116c1c1148223fc32e808114621b1c33e880110061d8c116861d094d08b652089ed011a0da44ff41c1800e20e205ec4df1031001e0e583d905fe19c400385ef24d5001e05e80070ec627dc4f6885701ca266205ec0070eee1d8c4fb83d905fe1b1c503832d064e27944f689ff1ad6215c83e916303964ccc77180e5147a07ec097822f031a05d4536905a800f0f6417f8a270ce21b1c3e2818b071a14cc0038d6b143a063405e400787b20bfc0c683d9000e196498e8a1d05fe0e34299867103161f1451380bd8016133c2f48a3a800f0c9c1ec82ff071a151c2a4853309c62f2c0e589ed010228c44328a27092e19c436389f70a5a2d2c5c880a70382002c50980bd01ca03dc07c851510ae2874003822d073a34021f0c52d125e2e6a1ecc3d507af0bf441c43d594820f0e00e89ed03f61d2a1e0c39d00150e2e20290bb0ec10e261cd89f6870f14741328267237d0de61698e5c86e7197450543699e920d4e0fd801c866728e45ab430f9a2e2e12185c32906861dfa184c61f20dd08c6316867500e608c216dc32722da0c3c0a1810121be0c72116c7690f7e1d847ac806d09e21cb4097842d09da05d20edd1c51f3a2a720e2cff926222b620ccc2cb259105c60d582fa81db46bc70540c983fe08b48ee40899a8a1a0c6ae40818a861b1c04092f914be18d49cb92891b42252c0cf80a70186150c363808125f24a2452f8da123f615e2040c0810af2149404485430d8e030c76640898a86149422b845d17d502062a185250102049c4d240818112150c363852501023204360865124fa3bc492b81cb03321b1c09385731f3e0d240ed408188c6020431b80b983aa071462b4081a156118c3638525010218c415d86510ca649f405c8d7b26e205c4012841c8173118c040865124fa150c31882bb21561b1c20e91ef004a02e485f81cb02e102e600d80251f022e4a044c1d70616150c64f86c70a4a15e404480b912f21b041a381490046076c16d9256817302242bc80ed193e150c36385250192025405c939703b6252a05cc579019211fc2a180b90112149464f809517ca) (ReplayFast.packedGroup 6 0x19c402e806300c233ac5b68cc91e2a4a640fa92ed1a164abc04580db1a060b4c65d84cb19e22d9c42d400380c601740308003001a0024043808f19d6332489d916921d645ec1ec802301c2183c12b408f959e021c0068003011e0674338913b07b224aa047c009001a18ec8b4808780120034001805f00ba018404381a1034e3324660863b1ebd021e0068009000629f43388cc91efa3e3c27f80230cb6153c02e806300c233ac052846908ca164c04389408013000c02e8063011e01846758241048a3324004813b001a2ba2047c00d1a1a46d48d58757039e2412043c3590432338a006c003065a016c02f805d00c214a4006814302020334664817b1982090411e8c391ea603dc2098f26801b0cb400687570d8a431c6d6400d8a52000c19684990ce21b148c79393183e06749b78f31204d000e196805f00c601840e586c5000600342948dad27260a0486388a31b6a1d5c7378acf0d2a36dc86e8db101ca10cc2a288cc801b000c0e5832d178e18a45b2800d010e09fc82d80d12161021e5b2800d0b1618a402f806103ca2e2c7378f0f0b5236c46db8db30bde01d61e9800a801b1b14338805f00c601845698b971b69000e36281cb00f601f41968259010e0034001808f00b6017c031806100ea05145698db504fe09e46d183ed1b7a087c6d4822104021cdc164414580f601f41968529028a45b413582810a960c741a480a680eb360412282e9063a0d2c03a42f99192433444541cb8d8a072a0e7c05f00c601844a4892d0c3e18e20e5c16d1af5001e9be800682cf02045694007887a2f2c0b380070396137c36581cf07fe047c34541cf8d46364c1b14167800e2fc426f816707fe41720b3cf7b064e250429686cb00be017403092810ae64d8c0e7816f02ce330466490c91c36333c65f85bb24fe331a003c0071145058e9998888800f138c0038f7b218e0be42ab8f7b0c4a058c482851512590be627180071ef6431c365855102a6021c001805f1ad60e34299851f219a0b843bc8f4f0ee21f1c26788b311b6242433783310dd60be442b44cf854e250400584cf1249147e467851f1199001e36583271ad615a400382a70acd15a602f806310ea21bc866877b0fa21b5c040887a8acf0c9c46588d100be01744a08773077634140b58dce800f017c030910903fe001a21ec43d07ae253a2abc9150a3e24122a1d17d0dad14de36b87c9101d10f649c85370a86253a1d0c3a1087915166e890cc8a873ca402d82fd09ca13742a1889b123a23a4486920d11a643343bc87bb127a23e22a1cf2909ba139417e86cd0a86016c17e86cd1e52139426e85410fa61df4866920d0a89150e2a087cd0f8e22644468543112915162a087cd0f8e233c46888cb0a8714d426786871281150602f80630dae3b84484453b8a3a146c41b45379272253c4518537218e146c48245378d921f0c427930b0a3a017c02e853b02c214dc393453b81d2245229bc7bb1e9e215c177864b095e22ca289c8dd0102237a200c655093a126424d84ab12e6100401440b5816a458a280c0fd21c510962128af489df26fc5d281b1181913b662d84e1841e2d52269c82d13ea0c72255c0270c4e165c25544cd80d2124a255c243092512a63508a050d4244dc12b80970ad9129e01490e32565125617683e8892718546a1861888f317fc323847889131a647b1876b05c20bcc50081ff14b911ee5e18c632232277223cc2ed009511de50880ce8337066c78f434186820c6a23ac1ef216a0a320f0c68f03c1117670a8e1307a6385a22bc32f071111460279296807300e457c41f1843e07c4995937086f70dec411444f801612042398e3e889b120471f444b885a0972220cec31dae16ec71f443586520dac13b8d70883b1074980442da65642d41b5440b80220dcc57d42c1893a126c5a7801c81ab102c29582c101a910967e38b8487c70abc59243db87b6111c6f943db9bea113c6fc43c3865a1a848c0438985be205c42b4383949a38f218fc32d27250b6e7a7880322c62c7c33c41638286058a133c52d1af5078e26f8a4482c71a54740415187aa3ca403640dd87aa4c2c03640b982a201b44f680dd01ca27dc3cd8a4126160b6a036c06d24ce01b45e08163017228dc0a8895f140e06c44f6851d01ba03941928171063e0b744fb82ef22221da415e872922d64d7a0b1c15113da281c05c8a3712be06c406e80e513fe3f1c3b1878706aa0cc44fb406d817228dc4f6815112be147406e80e500da1f3c4ff406d817228dc0a8895f01ba03944f6851d00da28f4346838880db27b40a8895f01ba039405c8a37140e06c428e91a502c601b4878812f03c6279419282451b024ba418e82dd03f643ba0f1c15112be01bc509415182a2078c4ff8bc124ca343451e415193ee27b406e80e510ae1da43df8f4f017228dc0a886c50ce2078c4ff83270bba284c3308865073648843468a31147a14a40a181450c1617f4513854b21ca029c7a68a1c82a3054452041e382a2290405c85dd01ba03944f682e10d2228dc7b18bc1178e28749298a2682a327b406e80e5017228dc92380f91439037606e8267084a0f0c5658a4081bb289c05c8a3704ce0f8c2128a0707b60e0c51885110d1e27b44fb82df02a60c04330886310c219bc24b853502a2078c3f0876f01b90e0e193852f093229ac6a481430706)) (q (ReplayFast.packedGroup 6 0xe4c517853081ab3a1467d8e8d1d360844018843706e9033600086750c9e16a406a8911035e1acc06640d59e3a40b4066cea30b723a32047c6710cea193c7ce86290b5e4ac42f883ab0a61022e364864f0ca610d46b8827b0b5e2efc95840878d92304c47280a681074b5c4244063a2ca43fa030c14d0296005c269405f819e094c12a8097240d01760e8852d06561b3c32886591106294c02e801925ea0944934889280bb12740e8852d0656035425b91df02f2053c14482b680b70d0c19586c908a6091485f8bc500f60c740d0880c801b0bec0fd82ed00130b74003c1712285000e00180071dd2230a003c8010ec6228c461800306a6458a001c43d11c2000c02d88848007000c21e806c8007000c0ff88a280070b0c006894f0006017c02e806104da1d443aa8f4f0e521c5404381a900c6203c04182f3117e22cc072800910e6001a043c7450f163f9a031c00d05860174030826d0eaa1ca438a874d1eb2253c001805f00c606a457a86cb0102226c04586d702c2023c44a408385be017403082c303fe1d4a02dc00300c6020c02d8087019a210c4238827107e198429a8ee1092e1f343e98f4f0efa4334417882b106e458c78181fb07be212a066c94f010e016c041843d019a036c49488dd0e2a06c439387230e523d3c7db878d219a234c45d885706aa039419784dd22762ba482e8f2f0811036e21e88e100b6253c49c851700be018c38a81b10e461ca47ac878d0f6a13ca066c05f00c6017444d888b15ea22640d8849711d5021e02d8083000610f402f806300ba021c44d888b104e2bd444a8491036223aa043c08700b6020c21e80cd121a309c46d85410f921c52066c05f00ba203c066872711763d3c91e40cd80be018c02e8536810f016c3ab80830006017c031884310761a3c36b87cd1e9e021a045c89b0a2e209a02dc05b0106000c8d1405b929e1b1433880830006016c02f806300ba431c045852b09aa31f40638533019a1f4c27988431136234c86685450ef60394394815f0352001a066d0c70116253c362852b18fa020c001843d00be1cac3be82f9019a43340b140cd80be0174417815f02c206a4047408b80be018c04587270e463d3c7ac80cd0106000c421889b121a03a442b88ba8117000c045884e819b1b5c27a84971211022e48a805f00ba022a047c0e5000d022e40788a28107020c4a78003087a0204413888b01162bd2041c083129e000c21e805f00ba023c06d86c501c204044648325019a236c40780e921ed040604780e1129e022e38a81b10e561ca43f1878d06aa0cbc04540e1929e020406d808f00be017407087690e52203c61391a921c20582070c08110ae48f48d48c2681b7020445f894f0d8a023c041851d218e036c2938c7d114d036e047843d115222cc38a80e90e4e1eec87288b6811f020c4a78003105e02043628325108e0334047882a819b466429d90c6811f000c0408847129e020c417866100c6017441d8757106e20fc04784e5106624f41ce84730741023e0018837129e1b14153882100c601844a081f1222a083c42582451c39020e041800c810f20ac8b1883f03f61eec2478adf1e7a15fc1ca92dc8107253c043808301022bd48d485448107021c02f805d01022bd40418c26810f021c02f805d0e2a49bc3918fb7219a2222045d34b2275021e274894f000610f402f805d0a2620c428e888b219a1dec394880f02c246a446d40838fee4332006c003109d00263658938800f14ac94584d725c6483c9968f090aee0b2c6644003929e10f4003800d125a0024362800300be018c34780870a22431c046808f0cc2022c43688b1010622ca047c68f00be018c4348891112a188c2a1408b80121b1400180870a22431c046868f011621d44798623020a2162045c6610d8a021c288868f00be018c36b87cd0fa23d3c4098885238a188c42a408780be018c43f88bf15ea23f428a90c7011a309c36b87cd1e9e471442f40838c4644b2006c0090286000c0678a0d064e016c33886c51b5a182486387570932140492640098006016c02f80610ce21b140048acf001a020c89d9169010e36e41478ffd1b22067402f80611cde36dc2aa8938810f18445b64083801a002400186c50ce2021c0418f5f011e018402f8daf033a1814306816f0496022c6c8408f913e1c82045cdab06a22382041c00d0006002404380830d72069c56786710a9e14a41c884230cb6018402f8dbb25a24bf46d284d1128249fc2dd8db281070024001800d010e1ae4211806100be36ec0ce808b0c2a1a8c863875701fa0a3c041408b80be01842c88597128249fc6d985bb21ae3692043cacf0d8a19c45b686111ebe069c27e9298801b0024798913b21d6067c1a640098d8a000c004800d010e05ac0b6819f0d4e431c3ab91d91559021e006800300121b14338805f00c601846da8b6d1e2a4a641598019010e45a40fb90c70eae020c24c8f2e810f018c02f80611b6a000c0068f1503ea386c6d48f6b1b82374c4a086c50ce2017c031808b0d0637342dc8dd4801b000c00486c50ce2017c03180611ebe00346da8dc91c362db44c386071e6a36a40f4816f0496368c6cd8dbd04420d44429400da276000c00486c502d605b427f86a7218e2ab43ab40098d8a19c4031805d00c233ac6648b6d001244ec7af84ff0c0e3cd470340098d8a) (q (ReplayFast.packedGroup 6 0x203419c86170c9e278a07dd2b1226617c2047c14b25be020a031c6610cea19c463386630c9e194c32880b916c6311c10782df00c60bfc12e932b03de42d4859807724f6086c9b88339159a028405286c10046009c9428b8f18d24a3c08583cf05ee36fc72585811afe39d43b784c90609018e33889dd16c60b7c33a8c670172083c331808f065e0d0c35b82f707122e3c3b7806321fe1d8c63181db0a4e0442047c3290d9219c433a8c6716c602e41078c470c9e020c62c84971f3a18a407d8c63011e058c0fd8c6922c616040f0876081f727740eb852b06fa30c442b80fb0ece0e543a085a90b5e177c0fd822882c719c448f89dd171e04463388551022207ec04741119e921d847ac8c59247e311a066c16d1451020e02586c9010203340b0811102c6020c162891f0a4e05aa0b6c9610292287a0b5c67107d219c461889dd0ce203a40b58c3f22e210920b5c671188e0526074925321ca2c3c88287c0810703340b181610ce247fc0b6852701062cb456b89bf182a1e7c5fc414793f227bc51f89610f3e287a041c67107d2193c33880cd02c2058c0b686a10a4e1b240b58c430a961b04231804b032e04a41b78123010616bc38d816e8107193c33a867101060204066816102c605b429386c902d619442a586c108c61434025819709ce028c08887fb0292051c9cf4149a1b647fc5bb81490046005c25481fb1e4a03120cbc16b0a961b24621816d0a4e03340b1867102c2012c0408125023e318c1f490ff1abd05be1be892682d70334025867501061b240b5812506dd05b67ce80cc82d71b2416682cf0c6e029c2a686c082c719d404186c90ca224042948ae7059a4e4c911854b05c50586066801d03f619c41f486c91f3a1eb42938161131e44fc59c41618ce240841f440cd819a00740fd815f8ce20fa40409021179e2cac6ba8642829f20043b18478828b1a4c070c5ff179e4b1419a40cd8ce21b2406683d501c218ac09dc1010d81044633886c90ca2143c3ab89d50d4e3db487d90d1120104063128d6909ee1a9a070c6750ce2319c36483e916c6311c54e82df03fe47143b387e50b82002c31292271b5a2a22066c6750ce2198c06640db87d22d8c6238a9d18d2083c8e282930d1a16043b387610fca3bbc26485c2819b319c57f8a9d07aa2d8c6238c69041e4714149868d0b021d9c3b087e51dde123c2648c310b7e489c2f28f42818b458c13482f2809701143648675085a00041b6836b018a19c4329865100963e7435382d520120aa46b881c90c4a0004066801d18ce0f541078b62819b3e042ba841c80971b2433886630ca61a8428785270a52012c0668b63003a07ec21a867d10021d8c1f480d593e61252066c67121b60314331864f0ca60b545e7898b055235c41f3808b156209a4244408b802219ea025c6710a1e1a8404080c503521b2433a864f0ca6012c16a898b05520abc8db8d710d8214cc1ea820f18ce242c97f8c5a809714a429380810d9219c433a864f0ca6012c2ef92b103f610d4066808b2042180a066c20f18ce307430189f318562704620404b8ce219d4066820f18ce00740fd92c50cea19c40258c66819b19c41ea408b866627bc5148961143e03a40a740458d920db40eb80d50cea19c4364842d0002022c06685330d820db41b580c50106070c142880d0d4e004436485330d8219d404181c32446118c4888fc1213a19c4329808f086a080c13b8283029a036c75081110089036e32885f10b4a036a022d2bd00890356364808b06d614cc36082af273903366338a33066614d4066408b8d9219d4216800106da06a41b586710cc6022c06a80e1020228cc0a289f913de057c09d8a1f247a42744b0413b8ce204040a286c906da0dac33a842d0116198c0d480d5000228cc24b80c50276279c381896119f623d40988f1d0d6611840978a011ad21cea0afc67113de27e424b868f0c9e1d847778581147e18944c541458cea19c4364842d00020404199836d03520dac045866301aa03841078ab114ae07fc0a28ab11676053c0e48268829f494417941458ce20404364836d06d619d4216808b14ae198c0d480d5000228cc24b80c5165a04ec4c8870300de33ec47a8f1d0d66118409781311ad21cec587413b8d9248cc0df86252012246447741018d920db40d4836b0cea10b404586630ce2035407080010172083c08082090f950406364836d03520dac33a842d0116198c33880d501c202e4270800081c319c433a8c67020204ec0708a35190e28b209dcaf5190e2baa080cb51190e2d22070c6750ce2319c62d8c8712ee2a1a06ac42d01c203546338a2514fe2b8c4bb8b4081ab1a3c00080cd0cba035451189e113d627c428882db0372283a06ac68f041e178c5278b3f154e07fc2888bcf06e503365a2825d1451022e04580d50cea310431480010d92198c32980cd0bbe19e400e880103f610d43b18101154e083c4f541019e922c1412e89fa81c330cc59e825d1441035604581a90cea03547ce850f0f962d1c515825d189103560d4808b190e2bd436486750cc6194c31480d5019a316a06ac5df003a07ec21a830e8117072433886750d92319c31480cd0be23e741668259018a020c045808f040609dc7e985a501aa41e40cb8f1d12d239ec7278dc506062c3a06ac3d10cea020c36486511886244406a8ff901b7) (ReplayFast.packedGroup 6 0x2e747c0915c82c3058400e81fb0d92057c31292330eae194c01786771e6630d46fd813301c30f4409c868f01c1058600e815f0c4a193c01785df17520a647fa8b8a82bf198c0af81611139057e008802f02be007407281fb0bb6154a0b0c02f1535057e328802f0d92143c3ab801d098a169c91985b0829f05ec487817e828b1afc23486bc82470754360411789561054014410fa512304c1a1843f25ae024c6ec408ba4460b3c2a48cd4805f020433b815f005e139c00e810f068605143148f9d02e2045c091808a828b00740fd815f01021d5c0a781610bbe05140f78034829f057c040801d03f61d5c30e86250022053c33f416182be020433b802f09ce043c1a1801d0aea045c0b78fdd0495043e087801d03f6057c04086770eae048c33f88010ec6098c2ff86470929048e00e85df1752169c0b5410f803a057c0408677005e139c3148117021e177c0b541178d9219d44728c13105217ac7c28c00821f1b241948629005e212412b82650252043c0b0836f0d7e3bdc2a69222821f00bc42486290cee3e7412b8265022e048c33f8801003a07ec3b1858b040a080c25082410d6a184c08784fb23d5099636487ad065209941a2834704d21ad430d92230bda4822134c3290d923bdc98992230bd909960b0920a84c70cd47a48a5a84af092c12ac677003a07ec129c67f10021d8c06ac0d50069022e00e81fb0d4a092c36487c302be02040b086bd229a025c15a82af03e6022a125c6c906460d0c47381610d7a1afc8a684f917f9022e04586910d1a175498f8594805f00bc00e4133936217c433a837e805f1b2412587c3005e07ec2ef8133006a19fc400876322c6263a099c02f0bbe057c0fd867f10021d8c01a8133166500be017824b02d7004463d81fb17520e5436487c302be291c085c603183a43cc9df402f8102057c3ab8cab02d642c40fd80e102d642c4125815f0d920ca48e98171005e09dc11f810b027609466ff836e8217162c14c893b094211c436487c30216183c309861b10fa078602b92088217194c0f08057262500be0b5824b0d9205c43e1802f0216094a0b5c6c904961f0c12883291f3a474c00e816b04aa0d0c9b880df25a9095612886c923a600740b5824b0f8600bc129835d1d41094e194900f052100be19486c902c23a8435f88230a961534911802f06dd05ae19486c904ee05ac5cb9131010505ae03483290d920d0c11e816b1c9a058458581d31389094612586c904a20c8c1a188e70e7613e485f86c1224e24fa128c08102be007465586c903f6022e045867707d2408484f424b8102057c3ab861d0c4a007400885a318c9022e3ab808b02c7197431f86630cce19a43f8840b160a058c52742418cb60b7424a415f803a149c7ce918503f612640af91ca845319ac2e34013802616dc2da8e3881bf037c18b938684372ac410789ee8433310455a89eb264e2a9a108c6290b164b3412281e5273e21f2104d1c51da23f9a100c68f0e7904fe193813e83ef1afc1388afc835f061414e840f0e6606ba023c047239507d630e8493236d07c6102801c83df0dcc31e86471f69078679d903905d5000e0018fe483b7000c39c41cf80061b8a0e5c0030e01041e00181068387000c36a41bf80064252084c003021106e600186de836b000c36841af80061bfa0d6c0030f45067e00186d8833b2bd48058b84832f151c38941938a2e3edc7ac813108621d1a0c8d0b308e9062e0ff917881e72a8407984c082df0c8c0d6831882db1a1c34d82b081df19c45c1854904761a0c0c540b594622d3405a8bb505fa21140778c50816b05b46108aef169a0b7c5188139016a138c6268c37220e03a44e7816f1516061c65a8c5106621fe40678b80830f1794476416f9842313461b813907a218a4601818723d20e7449e8c510f7a0eec3d083dc816b2bbc5a686c50ce2417415385df18a22c24518866d041e0c1c545816f0d4a02d45c08191139e411407484570d11064609c83d126fa31342278c02816b18a4112876f0ee21d8c3bb8789016905be3148d7b18fa273c5c080e906620e220b6cb4d0d8a04e41e884dd054e28c46288b09041e30dc4ae83bb1c7504e609c8c59031a002a0b5c195056d058e31082e106c104461a186c904ce044209cc01d03f62bbc8108b4c80b70d0c02d891e825b3d249628b0682230c8c53c919b03a214b445592a7152903be584825c815f13947944053913e106a015c02b02423a82015c02b00a602fc6f680c10152248467e8fbb1a8e02bc82382a30de21bcc38487330222361c09680cb260a03bc2a884a51e7e139a088c1151d4102be72f8cfd04b209941318ff51c2102ae0018183019647043af870f1f361bbc3988071057e06d201dc1830aaa0a82015c003124233f402c901b007638446a380af1d4600ac747845502221bc43988ea1022a049c6c381911bda411c06584cb0156423c15181b50ebe397c12c834f052e0b42015cea1015e3a8c02c803b1a8e0274743801b0032248467e8127208e0f1c6f08f0700563a6474e81391b8d02be02c801b015e0ef474740af815e3a7492d8ea082233e6c750811507ca361a057c09d00ea3a1a015c003088a02947438cfd08be119c23284591d323a8c74e89a306ee02bc01586ed0f2210442f985fb04ae0c5473e819308a207bc000410b868e189c167893b2412))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c01b8323010500de1a1832303a6072401b8125009500de1a192d706461b248fb86bd208a066a017c1271e51004600881d30cea1b2431686bd06be0d6c1a18cd1272e164460981c519ad004e347843a80231b2400886711bfe35a47af9169159e0d0c1ad810100a500460eb80110902162c312800518ce248c2f890b10b5229647c18dff0025006e6338923090217c4009c013006d00460e98dff03ae24ec2c58625003600447af9169068a34c200dcd69127618943648f9d10f2359c7fc86bb0d8219449048417082a072429883ab145d00460028c6717b235a492b81d70c4a1b2400887c30c363f64360813b1ff20c8c1b3824900020e94199821b16c6097406640119ad2495c31286c912663fe436090ed06ca2e745d6939a800b010c002801d04061b24194802f002225bc081801d0036023a008c011003600740fd85e1008d006e0028015003a08143648267065200bc1a192d700b60112008c005002a007410286c904ce0ca4017801b008600441a18045821e39345d382cf1e36134a008c01b00220952021c1d70029006e49d8015000a3e7400e82050d92099c194900f03ae010c14385470a92158491189650035010e81883f308e1006e49d8015000a0c2c2c583290c5200bc364805d0116014c7c58d69056a006c81e836f0126066a00dd2110d7208ea00ac01b0d9200147ce8329005e005400e8203040a010c6ee8059268e0354022836f1e5e44c49cb85e08087001400e82030086006c92783ab10922a8426d8a2f0b1a035a022c6c9000a005400e800f040a080c9c0900f00363e741948629005e19dc1a78ddd00b24d1c06a848115ba0dbc7979131025604cc0dd401586a619dc00a8c7b01e20fa200ac04300361b240028629005e003c01a80f10bbe00545d4801125560e547ca80450b3e1784085915d00ba09fc0f081f681e3006c33f88010ec63d248108b0c81af0b041d5865b01ae130a06ac9211bba365a047c01103f6011a02ec62f082a2da40c040458b3e03645a7404380862ea400e81fb0cc6006c0b74043800a007402182cf1e363e74287802f072a01141e883a7075604e48ae868f002219fc40087b921361cba022c01d1bba010e00283290c52010c14886c9003a0114480881d06dd011e0b0867e808b001432780430d6a0ce4008867f10021d8c00e81fb00360352021c0050d92193c33a801d03f6198c00d83290c5200bc33b822f12663e4c0b58613080a010c2ef813307a204e4022812f1e621b0419782352702067433c842110021ffc3b187750eda1b5c10c8f4916e1011601786c9000a006c33a801d12663e4c314832904fe21240f880471202011408b9209039a0dc408f8174808f00bc33b8005003619d400e89331f2618a402181330b4a080c42481f10ca23e740238029082a14c426d84c3023e19d4002801b065221247ce804b15ba02fc9044047800a19d400e80430b4a19dc00d802f12663e4c3148133040621243288025145e001401785311f39010e00286290036193c00e802f12663e4c194816b0c2609fc10181f11f3a4a0c894926d0836026402180450a6212ec9698058808b07240784043800a18a400d86c90c9e19d400e802f12663e4c194816b0c2644a4941822d065e080c9368395080a08bc0fd8663025e08d49c08f3b07a204e40ce86db188219f457687ff165e285c5dc8b7080370014194802f0686006c329804524d2007413b8125056d006e00283430d920ca401791f704e2348c7978e4d03420c7478d801c802f49e45814005802e00bc364801d00360014312858b171a0efc44f81ed0d864572002c01b000a010c00e8017005e011c29581190656074473593b500ba07b40474119a36e00bc00d8b7f002200740fd86c90232058c33d4119866e40843ea4047808600bc00d80470132028c08c814e808f006c0028043003a005c0178047242222bc0a7832b0a5a2a520a7d1b711fe05c2023c0430036007400b802f0d921af402385890221011e8db87851232466c0b84043805e006c00e8b9d1f0245745bf80430b6246dc0d24043805e007400d8b9d1f0245742ba90650656005c364814f0caa341c0238043039205d49ac8a6f1d91053e017801b003a005c364814f246604462ba8110829f0724017801b003a15d419580170d4230a454a80f9115d04464578bcd1069023e236852f1dce169c2ce84c501b220d200dc6c9002e007400d808f019e17f41a191f7005e240479782d4811f007400d80170d920d0c35e91f725ae0c8c017867706223ccc39d8f390cb20ba4312823111ce14c494684711f0228bc2f8401b802e1b241a186bd23ee0c8c017811106223ccc32c92a4802f1b24329801d029e006c19183431e6609045378017011d006e0a7815f0cc6193c328802f000a07d400c801b04964dfc0bd41f5803a193c01781f50c4a3e047fa849283eb053c0af86630ca200bc8db81712112135c7858eaa82e32dfc0b8414f83ea00740af8675005e0cac53c852d1cd604449da8ba7029e3e84144888f0d6e466a125c01d005e1b247df918303d2261c1a28625024509067fa926882f745745bf817a83eb075c0af417ba2ba07d40b8c0110abd05be33c816190021d8c06ac67701a9057e0b0815e82d71ad4364825082c3058432986c906460d0c799801d0aea29bc047416182c2057e00e815f005e) (ReplayFast.packedGroup 6 0x286c0c18de2820311044ec40718152025c79482d717a20a3c8258abb228a358c03840f19a76249c4c48955041e26e2038c99b009e0a9408080711a6635046ae80f11aa904066798d0f19ba3424078c447035d01c6016807104721bb41ed81ac81c3038406080e107c6138c79482d881c319c44d780f105160384080810309c6031a081c0810a92065a080c0f101c21b2c2718b2881e3138c0788a45001503c61e8892081c31a846ca40df834e02040a6834906750376040806c81b70bfc37b837881b30024002c005003a00f402a8ddd03f619dc00580d91242081c9af8252800b015400e81e90b1e009c3129257092600740f58677093200142e285f081b3179c06e40d797ea26ca05ad1c5017100ae1618a72800b001405a867705fe00aa05ac00b0bce02e2036c0b501ae31640368b4d003a2bbc0fd92c50bce04e206bc00518b1033617f9292818b005498440bba3820f1484540a58b66112a043cef515e9020e05d81c080b7160411440098012015200bc32516961a22004c677000a029402d800905fe00745ec800103f6020c4f49021002e2612041c0a5003a07ec01a902105c22e1c88d4009810e495c312893b00b60024002801d010607c40d583250a621a9c35784d3012a3f840f94087848a021a052c01500aa18b46308d6902b218942f58a4680cf0b9c542405b80aa016c033893b064e00747c08575014a14a40a18f3925e600a2052c00900b6019c33b801d03f6015400a80a51362177c3ab810301c217c2052c6250b160c9c23890b105324ddc6fd85751fea25d4281862f18f1019e686805480b7016c00a800900ce021e00e808383f619dc0048757019a0fa2033c0551276162c294832d0f5a07c400e820300ce4d9c35682eb24ae35a479880d914cd016e00480550eae029402d801d0956085c0fd81030106058433f867d1752180c32083951e59020e33b8b75166a32b41f4405b80aa029400a805b18f62ea47df8f9522b9016e33f880b0f1e20043bb80050cee016c5d580870105016e33f880b0f1e20043bb8763000a031401a805b0259031640087b9213601541ca905b002a162c08840a580aa005431880a524ae092436140a5814a189c06b400980120314363852d063e015206bc23f1661031602a8081002a03142c581110039031602a80090c4a05ca049ca7709e1014e1fb91a11831002601a8053001200740fd80cc80a7020411b400980a6002401a405380a600740fd92c500690176107898080a7015431380150b16038c00286770d8e0bfc4ef801d127602042ef8ba9183a084402e805317162c9c440827f0eba4e4c2b28c448013001402a89df003a07ec004876b10162d6c33b934507a900267a482f305da002499c40158ce200541f4405b95162e045a6825b1769005604980150d8e020402d8267003a07ec810870b0189022e5e781ee80b7024c00a808b00b6020433a86630ca626d400e81fb019a00740fd8007227e408460e8d171309033681080c5979e190a049c671002a02045ed808b0c4a308c33a805b0d8e193c04985f108e242c414c8395171607ec7fa8267018a22d43b4409381161894327857b002a02041e8813901161b1c3298093019a1ad435980d7000e42fc01e8ff481af0054045867100b62e3c3128e6b0ce206cc4ee40cd802a022c3128e6b03f61b1c04092571ad208bc06686c1065e08d40fd86710cea319c33180db01ae1d8406240d78eda3edc81980d681b719c4045805b0ca6001c799930d13ba0bfc16986f704e5035e5008f61161d0336202801501161894735805b0ce214cc1fb87cd1e9e0312049c6250d8e0204049925704fa3be47c0812281271a9449d862f0c6244f2047cd7711b1022e0458055800a0152045c015010219c433a8c67240231a42c08671002a02041f4867518ce308c5b18eef0ec2022c54e91c51481022e33883e90d8e099c031405b8ce2016c6184087967229ec12d8b7481070fa49628b38808714b418f40158086005402dc05b0cc619f44008763003a07ec599405b8ce20fa200ac043006a0054247801d271a2d0a00ac7570086021c331867d10021ee4256839524f2005402a864f0c4a00740418ba903f6016c4c78d170e3e2c32043c01500aa19c4331864f0ca61a3c248801d07d207ec33e88010ec63d24312808322922c340038bce81071d8c3dc84ad223a458a02dc043002a015423886750ce241fc09c404b806e0ada022c64f0ca60112023c0372321010e338804307d101163a486b50fad010e3388c310ce219d4633875721b6198c3298c6301722d8c62382df091e010c180804518d21a342c087ed0f021e4c32687eb0ede1efc3b58f61095e471419790ff1e420c6438f822f18b20c2460b40458ce2311c5b18951017219d4633865317b2097417f83431e660c8c02d8083025e316454e8f47221e4712021c67116c60b7c33a8c670172083c6238c630cc6193c5c7814924a6277407280430c4a2f6412e82ff0d9207243e18c590a6a01140fd8f490ec23d3c7ac876d041a3b847b0812f080a0cbc0f2884d1719011633a8bd90c4a19c432785ab0b5e17c41fa83a703aa3912021c691091e0b7c63491ff090500de0178011000a1b241918343032a4b5c0e481d3006e021c63383eb00864c248fb86bd0252046c31590c91c420c7493491ff028e037c7ce80da8087)) (q (ReplayFast.packedGroup 6 0x1ac435686a91fc60c7418d822f047a196416e8657014e07dc03d8405228e2edc0be92b725ba03940cb81fb05e2160447b404983d6050c19380e3003a01b40358655071e0122078c40d0d1a3fec12040498c52129c5a780490b5d038e0a181eb0409020677f8240808305a4314808101e2075c7e1804108fe0ca43678f0d0ad6038c09a865323ed04d619491b3026a077c13b90c281c703c431483290ad6038c02041d7808203c423f862902d20ca436785d7271615bc2b1832121620fc482d40f1808218a41948f9d271200540eb896b0a9203c406e853307d20204127825082d3010423e854712d501060cb85f10452010207dcb4f01f5038e3679389002a212435d86bf05760d1c779896a808318a41948081049e1b3c06e9389002a010407186bf23ee1aec1a3814d04b6118c894938481c718a41949389002a0fa47ce80dd0102093c2b2854901c603c6185821b17a9038e2998250808318a41949389002a3e748e980810d9e038c4a286570b1603c42b0856302d2221c0108f330b3e0102078c62901020ca49c4801501c6162c2bf80dd0d1e0fa486d91d3049e47dc078804103f60bc43b0816307d61b7212dcd591ac213ac6924257802a1af212ac1930ec10946094810123ea054210dc3230d9e0cfc29f825e836b086c0da86ec849f093c12883d703310946072825084a702040e886cf06560dbc16a8f4b002a220a128d1df0102364a127c0e525c63c2c844424b8d8a44ec547914d01420432124cf5904830464770815084770eac24042398012078c2604229845202e209cc5110a2a04e2005c3b7001508de1dc800a846b0ed40054231872e002a116c46f001508a62f2800a84370e6400542198776002a109c4e90a61084627484a2829b13a40a6406d8a0e01b2102c50900d907de285806c83eb105c036413d827a01b20f9c41900d907c62a6806c83df152c0364143828601b20f6c49f00d907ae294806c83c7149c03641e18a4a01b20efc3230681073e10181ce839b19b47b0410f821e07320ecc22103bd0756471837a83a71a3c1304003809a000a0e7c24f216107360dd8ca2838b1a7c67441bb8c5a19d403940cd8bd612040bd8171019906be09d8523025106b60d882088283379c3418df68043100c010800a81e30b8416f80f081b70504036406183620182002c00501b506ae002821a8037001400d4063800a018a0d2c00508f5067600284ee833700145284199800a0df20cbc00518cd065600289e68313001487f4187800a2c420bdc005124505ce0028ba082e3001437b416f800a4a120b5c00521d1059e002935682c700145ac4161800a3c820afc00512a10566002894c82a30014623414f800a2f0a0a5c00517f105260028b2c828f001453a413b800a305a09cc005181904b600289be825300144ee4123800a31a208cc00518c504060028b8e81e3001458740ed800a285206cc005132102ce0028c3080f301e414440b1800a47fa02ac00516c500d60028a9c803b2adc0364009893201b2002c0d9000a2fcc004400581b20154002893b003a107c004401d806a015400281010012084c1d580b110021d8c0068035003a07ec08080b110021d8c7a488090fbe1dd400480ed00da0bcc0788b7b07062e12058c7850cf1022e05881ae800b00d405c80b303fe00240028213075603b496291a3011502ce080801d03f6121c0594117952e0b0c5de411185862c4a085c65b26c242f48978325217a09142814103a1f23572080c0d900aa1894912800881e300d41b4899481df126424d86550c4e133420040e19c1601b206fc2ab00010356282806c8127429403640818a5a22b2038c4db2732002a030c06120c646fa030c69713ae446439387291e9e1e34179838706ad015e248851925ed003e27180571e1620640928061004a2064794805701de02045e5814b20ba003c365928b11ae21c41fc800b054e33344c7815112e227644cf818713050186030805707f24172030c05700c200fc1d9406180ae2064365852b1895017652480e914f5015e82e86710d96015c1f782a71601015e40c812520ba015c1ff80c30d964a842b18af30909015e06a809300ae11740054057a5021a94296852b047601c4040802524e601742a3800f1b2620640778671023e015c666871301be0182049c6cb2502143c296852b047614cc0388081004a49cc02e8023001e48ec6c9881901aa01b434782a703c616bc554800b023e15fc4cd8ccd025e038453b80930f9a00e45418adf14a903860a881ff00710176011800f1b261b2c07882a703c62aa40058971133603840ff805d131d03c682e80d508ba17bc0054071a47603540ec905d0bde0204940852b0476128c939881901de425c29686a5001e364c91d800b023e3334070905d0016003c06a85df1e5219c436582a720b616bc32b858f154a2aa44cd899512e201c44c782e5041e03244c040e192ae1c144aa40d59032003c33885751f02035409292a519de4a0206acd7920b901c603882c3133d01c64b68962801f0384271881920ba177c12c80810ce21b2c2a8800f024a35e4940823b247614b4295900f115e0a9c0f185990b4a2c040058ddd203603540718113012e02a4038868926be066435c8167157603c44cd804f02023b040818eb51a02398c6e58d891d7a10a40c481ce82070f4c2458d051bee) (ReplayFast.packedGroup 6 0x340598491027605cc058818707d21a5c30e81290332064c258810102c210e418581a500f205da021c00d016600540b980b107d201a43638043025202040d9810080d305cc06b832d00d1035e00680b3002a05cc05883e90252084c7ce816b01020574080406987d203bc08082e1001a02cc24880b10d2e0bb417781fb01ca416c1ca8033025e08343dd84ac806702c40b980690b16187418f8179163606f401980cd98ae1852006c13b016205cc1f486970c3a0334097800d02020b84098812902ce14bc2368e6b0232035c17682ef03f6039482d8179035203da06bc1510a6a1a5c3b087691eb21f7c12084270ab100362c590bd064a0034202938904921d82066c151092e02c42c5817307d21a5c06b80cd217a0e2c00640d782e61874297832d02ee2fcc08540cd8202054424b80b107d204a412a83e902020b840a881730162187424a82ef03f6039482d90b1175a035c08584b3019a08640cb410b823203f60bd824681ab05cc05880d501fa0b7417080070201035608c80b10b1605cc0af861d02a606bc0a5800903c61d647ce814f033a035408082e102922fbc198812f06aa1d94049878d03f614cc3ef8bad02f6157206ac58b000e035485e40fd823202c42c5817302be18740a981af016600240f187591f3a053c0b580fd075203dc871800681fb034c25f80e505de1da43ef807081ef053c08c83ab02f605bc7ba40bd8d9212940748015017a037408c80f5a4a60542077c0b50092033a02ac1af00aa06641cd40d583e6438a053c39b00a902160a580e9025901be03782d302e2029a036c1730276198401a819b00da02e416981710c4a07fc4358101000a04a4042806f014f31b413a406d817200d40ff813b0c4a01b4080800500aa04a48e287670e8a250c15e804a80db00d40ff819b02e621aa019c697065a39ac08c8151006607ac2978535016604ec7ad839f08562df2019c15f04b203c408083e9065a39ac08c822f016208fc0a8806d1e5600cc059848f24a6039497381a9037a3d4c4068d69080a07d429a87d880db04bc3a3877b0fa23d1c0f5813d014e07bc0fa81810caa0352019c22f065a39ac08c83e904b203c4080815100da00cc2998535012604bc0cd8f9880db08bc0af86970162090c077858b075a057c03680690eb205441968e6b0232053c12c80f1020243ec0bd83a9097a00a402a816f1dc63dd43bd81a90fbe4b9c2ac853501b500ce0a88119065a0fa4330815f01ea1234004849d0936144401980f70052090c09140f5823201a412c80f102020fa4170869101ea04ea07bc3e90cc2125c781813a81eb198428d8f6301ca1ff426084db026d014e19686291cd6066c08083e905c2198409d80b10246057c7ce846d193a07ac05980150922103402a870d032e038c299805302a21f347a787bb1e923cf40fd93430781038e36486bb0c663352066c629019a0c949c440cd8a56057c069813b0252040406e8131241e037429586290ca21954550849d096a0ff406393731b9a10347a08122816b189400240818b16042c49882fa80f301a40b980b1029e0fa403c822f048a040404080b503c204a40d980b2816b00541f4869d025202d419786bf0a6602cc90b87690fbe481408c40b5833226b2040c173016201e41228101045e0fa435081e3010242c45d68132810301a40fd9109026204a203cc0b102e601a435292570c62429c8078f8a80d3143c35081eb0a5e0014034806b07d202c4080807924ae079431784050746416c0fd8f4902c63f5203cc06b02e602c411f822f0d420014080815f07d214bc00a806903d61a7403c832f028a04ec0598f53010207ec13f8f4922121d840978f5902ea0fdc072842b23910206858905b0d4a1a8406840798a5e07ac81987791e9e1eec7a481fb0166416c1ca909a80d714bc059852d0a5e07ac09d90db00d20464347805680d314b40f581190a6a0542033c3c121b100ce297868f10261f7c009812f25ea06a42ad401d8d9e07441b783e1038201e4129400580920c9c73580cf000a050c0f580670d4e00cc03481f5010201ac00e8f5325e902061939263263101a60f58143064e038c0fb86b1249100ce0f681f303ed001602481730d1e02d486d83271cd61d5c040800500661a643b580cd0092033c20286570c32087c03480150cb2088c17382dd032e0bfc9bb80010be206ac1d791ce806701241938e6b019e101432b8619009601241938e6b019e004418b82e9019a03d2002c0f7009601241938e6b019e2f4c8d98081080a02d4347875721b61a643b580fd06360cbc6b486b9101a02a402a8119000a14e401a8159029e02cc1f4813b10ae458c782803301ce07f415f840681fb0c9c7358119064e02d486d8e6b0eae1a3c40987d1025e3d1c0a840f780920b4c5e98327016a005473586c9068601ec8fb40f5a6ee3fac2f8817501ee093403488771d96416a040c3271cd602d43ab868f21b6020200ec13f00521ac400e40cd80920c9c73580cf2576498c0dd80cd118e4aaa078c049006902d60248035009205cc02a83271cd6012406780f107d2198408c82011e9e02d2078c32723ae14bc0a1800903ee019c07e81f301e901ee0a2810c80db2a840e2404980923434091813b064e18a4735813907d202c41938e6b01e101261f48d0d024602c4193814303d63dcc02481ef03e2))) (q (q (ReplayFast.packedGroup 6 0x12c02080c51e7e011c366805715820db41a380891bd63a5c6e18157278633e202bc00500aa3ca408e8d4480ab001479f800f07f63ca2029c02f0009012e0028f3f0082011c021804b138e0114422895d13b202e410c805312e207fc70485a51cfe0f044de4053800a011c05c884513b21b3419480a5131d012e02389ca809300140238049001e274a024c0050086003c02080c5170a309c3ab80e9242e1da43df84af091e30f2023c1c9000a011419586cd06e23774002832b0d9a0dc402482cf008a0db4794812112420164023817f13860c541e14049800a1b34195836d06e20ab47bf404792423eca021c005015e011c02183c115a9011e572800505fa21141eb848115ea3bd47418f831d16086457c4045815e0012021cadb00834c2c0024037826e2a4a01ac0050ce617a4343838124e90046002801120b9007670280048037409c03d90230219004600284d9000a1a84352801b1e52019400e8013002100763508655093a126c25c8b4f0b5d006e2ef869d0a56006c00e8af50067001405c8a9316aa0a9c4c68306803b006c297801d000a04dc2958481103214bc0198971036204946fe4033800a02e409b8f2905a60b0c738401d817226f456a8b2b035a29ca00dc0050a561204794869d17762e8c0028f29026e0a9c05c8b1316123dbc5de4015800a3ca470b81371745004e2d280d08023001440c811f098500360078004800f086474540058026005400886c9000a0c0400d8033000e35ec02981eb172e307c01180270421001e0088033000e004c00283e9016605440e4925301ca006c091800d006a08cc05c818b003a04bc563403382a2004c059800507d2001c0c492528037054400980b3091e0fa40028691001a006c9ee812880370034003801321b6054400280110d920fa400d831f03d602cc348813b0a6a015a00ed06703fe1d6a00dc0070aa201b2009c15100221b24003855100260cac297846d039203e422d8e8902f2007400480e101b6462438c828912020d1403b9381207602647ed85a716d618942cd85a10052017c0fc85d90c6e006a00ec0130a5e00443648007000a0c046bd852f01f20cac0e48179025e154453884db01f9004e0098497000e14d400283e90cc2003482f81288027078c0098f9d0021004e01a80050d2206bc00683e90cc2004c3f98f4f20ce0652009c3e90cc200140d780070d2200343f98f4f0026051c83380ec802706bc86087ab0aa21f3c072823901c2136c1ca817b088500460038551000a1a44006813b07d2066c33082e110821fcc40881fb0f76004405981511e7a0e541e0905b1236048c02d819680230044003855107d200140cd800d0d220b847b180e50cc208e4009853309b605ec3fe40138022001c2a883e9000a066c0068691060219844088fb7012604bc0b792388023001c2a883e9000a066c006869105c23d8c072866110223d6409d8151048248fc2068129024601ac036816703a5001e0a8813b0232037428a83e90cc20014348800d1e4a001c01a83e9000a419c05c400782321b1c133811901ba125c09d8515000a0fa4330815f001a04a409887cf01ca066426b920f0a5619440638533002500160038101027602e401b8005002200341f4801d0d1e1a3406e806d0245007601a866103fe09d40204005808e0d0c0ea804b06461b2400280b501de0f8400e8033067a095a020c1af020a036201bc011001a00dc07880b501de0c9c09180dd01720fa428a868d0cc22c540ff88131e9e0bb413787d10c960b7457b403780220b4c01a83e9017204a433081ff04ea01bc8b38c8480670d0c33a8c13021e01fc0d1808280230af40258170800f001c080812307d20124008804b059a00cc01b806317a900de072804107d2010c024804700960b3c1a181d5006e1b240d7868d001a19d40718073028a39a431590d5202a1f9c0d081f125aa08bc13c860115560214927817a806700cc09140418092043c0204043809204a2008c123002200ce02483e9035e1a3400680a68023004409180e500920fa40d786610d1a003440987d10fbe04ec01981290232053c0388239081a0902019c3250c524e22008c123001a01241f4868d00a9001e00381010c4e00141f48661035e0114347800d0d321dac0404007820224ec2c58006801b057c05881730b1600340088101000f001c85e8c8d259a0b9c0f980fa802300340b983e90c3a004479581eb03c604a405e80b280230c041f482e100660bbc3b18787029e00440d4816f06a9004602183e9006601e400680dd023202c40b9815f002203d407c80b2808700cc00680dd02320fa409480f501a900ce03c800d01ba05cc05883e902be03940198011025203a406a4011865a0042019c0e5016205cc2c5800d00d20fa40af81a9008600cc0c4406983ea0602021c0790602003406e817302be1a5c07b80d28067071c0de8f5318ae21e2008d2e7196e05fc06d813d18ae01f46b48d6703e600a2006c00d0166010c3b487bf00220394829401180d205cc021800d01660fa430e832d1cd603340588011009204041708f4f041a04bc3b08f590b1600cc0ba8ff70c32101412040cd80861da43df800d01660fa430e806902e60cb4058804902020b847a7820d025e162c03c80d701ca00cc0bc817d038e06f47fb80cc81af414c059406980861da43df87290ec2) (ReplayFast.packedGroup 6 0xa200cc03714e5002e052801f0032002c82d800d1242029c8db832f004a033c02781130bbe020402c811f024a1d5c06380f7004e008432380f4804f00bc6af810301d2021a012c0190016416c03f808100b2008e05a80a301a9007e490801900fe002c82d92dd0caa020431480db18fa02d405080d31ece0a2a005c07f0032020449085a1013a007c00580db18f9002e00681250016020403f805d013a00fc089801f1242177c00c811f076600941c282dd004600846668313014d008e0678175062e2672010c0ef00423b0c76984cb1b1d008606f896712fa03244ac401f812a02d200cc08100b2002c490901b007a377404a8099040e029403f80b526be0352005cf190007030c05f800b1bfa03c406180d900a203e4005805b003e00b400c8097012a404418080a903ba000c0ad8eaf269e363c49a8e5503d2027c70b8dd71f5e423a00fc0c3001602dc687400b812a4044078801f0042030c05b80c101520774011807d01f2002c03a8d8b1a0a35440268031086e032c84581b50df5002e6c48d011d66398c02681830892353c065802d02b600ec0558eb900161ae40e1829f1d79008e06c9038803f007c010c0d9017e37dc03a90391be1007e01180d90032014419780bf001a007c07f8021018202dc0138075018602a407d805f0105009e6828d511cce056c1a88076803f009c00f801900ad014601080d9016e030406180bf0152025c013805301f2035c67385cd022601cc028808b0107020c68a8cbd1b1603146be4083809a02ec7118d3b19ca020c71d40bb830a0a9417a80bb1a0a354492e822d03b502ee17a82a5030a01d422480fb039604240ed85a50e7e086469a81d91a81022e0768de51a6635bc6ef8449053a063c06582f50371014606180bf1bfa02dc0618d0f0007030c02d801902b6000c761934f046e01440454003805a056c0c280c10186077405d90391b1e454406580031f3608c4398840f1cc102ee05d8d8e80e70084013809701ae339c04a807301b2030c81c807c81f73adc6a78eb31cc637c468080c580a2020e224815b011501f67548eaf00ea3a9a010c0d90186026401380210132009c1e3807d01061a6c0624021879240e401040d981f2036405240ef93a604dc4de40d98022131c2d085a50982007c06c8097043a03ba07cc11f00a503de57a80338066018a07ac6990f1e02e44b88c3b00ed013e32f8661009d03ce5c28af52392309a078c09919ed03be006808100f6026404a801104721304353801b021a33d418680a6801f003c088401b801e006a002c24b000903b60a0800481c7003c08b40e182da001206fc00f16e50376534800481b7003c14a40d996a6001206bc00f17a2001206acac50009034e0078fe081a32c2400240cd8d0e0012063c95d000903168128004817b317400240b5801e409a059ca8f000902c60c68004815f46ac00240ada22e0012053d13b0009029682e8004813f003c77840939ebe0012044c4e500090216271800481071a1400240818d8a001203fc681000901f6339800480f719c40024079801e2e8a03bc00f133d01ce007834c80e3003c5de406f8bd20012036c00f162501ae00782d280d31a0c0024065801e298a031c00f1775017e0028215012e17a410e405d842a02647ed405b800e04ac6ae4059854e001202bc13f08ed01560078bae809f00bc4bd4007800a4954003804f0132406a027c05300ae00d41e68e8b0002013c08a81211242049c02a8d831a8a33e40568deb1cb2032c01681830536016c02c8235001606fa02dc053022a360c0938deb024235144908cf9000e00f402b800103ba081c12c853d041602e202cc1c3046e000a02bc005000e079c10b8f9714c1001e0038e5900ab003c16982591242015467c4007800a003c02b80b902da3834113822100b63a7400081170ba2001a02bc0b91c1a2b940ff8a8300b6396402b805880b7001405c816d1c1a0af41108001043e486202cc00f000a014c70680b915ca07fc541862909c630f40b68c41175e137472c883d16be24644e583cd1d3e0cb474585bb16ca037a02bc09f20b501560078053022a048409390a71fae360c6a28deb055a274429e405390320012025c005001e137400883250c520194079801904060c94662404989ba0012023c0111f060f2a022c005008a137436282a6808b2be40028b0909ba2b9401c84d912ba010e10c8e3a805f003c002800d184e1b143388bab03622b6c59c80b9041229ec017832f066244ec35e8a8f16ea14cc6618325240a01043ed81fb10490106002862905622464695823d051900be00780051756082453d862905be0d543b2878903f61dc415881cd1855003e00282fd000a21140028045008e00bc02580411e7e010c05c895d001e03a402e8d2903fe3a2c6bc8e08801f00147948121000a011479f8047001e3ca41fd8d44808f012409b8043009601045fb80e9018a2dbc024925317f500be024802f008a04dc023402f920e001402a83290ce21b34905834700a600bc5958ac10172488c0528acf02ca07bc2358c0e80a7015c0218041018a27cc029906b20a5015e0208bf680a7010c025804101d22fda023c05700a6001433883290082010c02580e9122e482c1a38b3900aa031402386cd158202e491180a5159e05946f58c2b08d605540f7814d1b85015e00280550652)) (q (ReplayFast.packedGroup 5 0x6461383c11ee607ac248800b00221a3c49b866d05be19845c280f30662024482c822501d6039c7b882c71a4e1dbc0db87810e62160c2c2819e8033005c00180b90c5216cc1968191002602c41078b9f0902002400a81371c7d005e04080050016000c05c86290b660cb40c880130162083c5cf8f7303d612043ab82df001200546058bf7120610bc71f80eb01ce005c03a80c71c75004e0028003065a002400a862901622ce4595800d07822d54240813700263ada00bc20f0cda124434784ad117a1edc3dc85830b0a3d643b687db033e041c112871d1c7a14d40474011801602e400180050012177c007800d02a600bc07485210b66005c197801900220bba00cc00502a600bc290864b16aa06c44898354802f00140408009003e054c01780e900320bbc7e382dd002e2c3200cc00502a600bc07485210023447c2478b42801f00140a9802f01d21484336820f247a0e243b38769065e1f943df80930c5616f432484ae800702e400580090bbe00440ff8003041e47143b387410455000e00581ff00120054035800f0162000c00e401194aa16cc068800d0012005405c820f01620064226400b801600240378af88017002c0068af4801702c42d98009002a154401c80d1010e1132004c0210149001606e80150022001404080091af6012a002c0dd002a03e400a8009002201bc006807b010208e426384c1003600141d886590136073c87e4007800e018a002c07b0102008c006801b034e0012000c00b000100860958000803f01fc000401580d20002004c015001a012440f80090ca202bc04080dd004a006c06786250119005602280490102003406e85df0066000400a811b01ca037400f80b900d607fc17987670e82009c010805500da020405c804901620164023807101a2083c02140218a3a00845048060804f02e40ff85df00ee263c0108edf00de276200ac01f017201140ff80dd0092004426385a5001a01ac00e82c3016208ec00a401f81720124008806b00ca292452a8a8312e200345498a03004e00a407284c714e6007c058823b026e39c200fc00d15262a0c29a849701ba02045248661017201247818a9900b202c42d289b1008e007c10c8b78805314d434781b105be44441778f630ec21da47ac87df1dc21574213802a804f0004024811f0471009604a821480430b0c05c4007826e01e2000c025000200d40298049019a162403780070d360a642d482b91aae02b2003c0e11f0a00d2000c053011200842408007004e03440004027804e02e4607820f1655009e09b84ed01710096044805280430214029401f81c602e2001d01b20ca3e042ba803d0006) (q (ReplayFast.packedGroup 3 0x3c299807106622e2400c801b8ed21f7c2ac8137181d0066004806f0166024c00f9163238a07ec54b82fb064a0062002c00900de000c5ad4001800a000200cc0810081005e0028756802702046bd4011810202d2007c0810d7d001e0028c2a8007000c007832d002202e42d98009016218a400a819100da083c5cf80070899003e00980b90012177c008800b001e01da009c06d00230044009898f0b6602e4008801301a2083c0048015016216cc06380431395004e002808100060cb40098f7303d62e7c00c8c270922005c005875705be198400d8d0d26f6317a00dc081000a005c05c80b100060cb4009820f173e) (ReplayFast.packedGroup 2 0x2c4006800900de000c62d8009002e005400280190a661204000400580060024037800b000a0b7c00780b900e232d454b8007002e007c91e89d90026120460781eb078204dc033839f017a4ebc29980251a1a004200cc003001201bc00d400f800a005c004806f003e002c05c8003065e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31195 : (runProg 6 (evenMask 217) (s31195,get4 s31195 0) p31195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h102 h107 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u50 50),(R Z5113 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u68 Z1864 68),(R Z5728 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2743,(R Z7491 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R Z295 u102 102),Z4228,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1112,(R Z5281 u107 107),Z1112,Z1112⟩,⟨(R (R Z2077 u102 102) u120 120),Z6307,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3106,(R Z7742 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z493,(R Z4540 u102 102),Z493,Z493⟩,⟨Z1447,(R (R Z5420 u91 91) u102 102),Z1447,Z1447⟩,⟨Z2336,(R Z7012 u44 44),Z2336,Z2336⟩,Z3388⟩,⟨⟨(R u7 Z707 7),(R Z4947 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R (R Z5563 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R Z7251 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4051 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,(R (R Z5157 u84 84) u107 107),Z971,Z971⟩,⟨(R Z1922 u102 102),(R (R Z5765 u56 56) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 Z2781 62),Z7582,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1141 7),(R (R Z5315 u90 90) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),(R Z6639 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),(R (R Z7764 u28 28) u44 44),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z4596 u107 107),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨(R Z1499 u125 125),(R (R Z5454 u91 91) u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2367 62),Z7063,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3447⟩,⟨⟨(R u71 Z746 71),(R Z4991 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1730,(R Z5604 u102 102),Z1730,Z1730⟩,⟨(R u114 Z2598 114),Z7308,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4088 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1054,Z1054⟩,⟨Z1949,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1949,Z1949⟩,⟨(R u57 Z2940 57),Z7625,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4356 u91 91),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1187,(R (R Z5352 u90 90) u102 102),Z1187,Z1187⟩,⟨(R Z2185 u122 122),Z6920,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7822,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z632,(R (R Z4699 u56 56) u120 120),Z632,Z632⟩,⟨Z1582,(R (R Z5476 u91 91) u107 107),Z1582,Z1582⟩,⟨Z2429,(R Z7124 u44 44),Z2429,Z2429⟩,Z3512⟩,⟨⟨Z788,Z5013,Z788,Z788⟩,⟨Z1787,Z5648,Z1787,Z1787⟩,⟨Z2638,(R Z7356 u28 28),Z2638,Z2638⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1083,Z5243,Z1083,Z1083⟩,⟨(R u71 Z2018 71),Z5848,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7707,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4459 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5383 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2286 76),(R Z6961 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3326⟩,⟨⟨(R Z677 u30 30),(R Z4919 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1640,(R Z5504 u91 91),Z1640,Z1640⟩,⟨Z2481,Z7170,Z2481,Z2481⟩,Z3563⟩,⟨⟨(R u1 Z817 1),(R (R Z5064 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1846,Z5689,Z1846,Z1846⟩,⟨Z2674,Z7428,Z2674,Z2674⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3863,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z5131 u84 84),Z917,Z917⟩,⟨Z1874,(R Z5734 u102 102),Z1874,Z1874⟩,⟨Z2751,(R Z7524 u28 28),Z2751,Z2751⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4255 u90 90) u91 91),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z5288,Z1118,Z1118⟩,⟨(R Z2081 u120 120),(R Z6409 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3120 u122 122),(R Z7748 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4555 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1470 u30 30),(R Z5424 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2345 u125 125),(R Z7023 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3415⟩,⟨⟨(R u7 Z716 7),(R (R Z4955 u91 91) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R (R Z5578 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7268 u44 44),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3616⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4060 u90 90),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z992 u28 28),(R (R Z5163 u84 84) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1928,Z5772,Z1928,Z1928⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7590 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z334,(R Z4319 u91 91),Z334,Z334⟩,⟨(R u71 Z1158 71),(R (R Z5319 u90 90) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,(R Z6691 u44 44),Z2145,Z2145⟩,⟨(R u127 Z3243 127),(R Z7778 u44 44),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u76 Z591 76),Z4623,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1541 126),(R (R Z5460 u91 91) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2384 126),(R Z7072 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3456⟩,⟨⟨Z758,Z4995,Z758,Z758⟩,⟨(R u114 Z1746 114),Z5613,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7326,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4096,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1062,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1062,Z1062⟩,⟨(R u7 Z1984 7),Z5818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),Z7637,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4371,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2204,Z6926,Z2204,Z2204⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7828 u44 44),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z646,(R (R Z4711 u56 56) u120 120),Z646,Z646⟩,⟨(R u127 Z1594 127),(R Z5483 u91 91),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2437 127),Z7139,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3522⟩,⟨⟨(R u76 Z796 76),(R Z5025 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1814 u67 67),(R Z5656 u102 102),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2644,Z7364,Z2644,Z2644⟩,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1092,Z5256,Z1092,Z1092⟩,⟨(R u71 Z2023 71),(R (R Z5869 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z7718,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z459,Z4483,Z459,Z459⟩,⟨(R u121 Z1280 121),(R Z5390 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z6974,Z2295,Z2295⟩,Z3339⟩,⟨⟨Z685,Z4929,Z685,Z685⟩,⟨Z1649,(R Z5534 u102 102),Z1649,Z1649⟩,⟨Z2486,Z7182,Z2486,Z2486⟩,Z3569⟩,⟨⟨(R u65 Z843 65),(R (R Z5074 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1850,(R (R Z5702 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u114 Z2694 114),(R Z7447 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z938,(R (R Z5141 u84 84) u102 102),Z938,Z938⟩,⟨Z1894,(R Z5745 u102 102),Z1894,Z1894⟩,⟨Z2761,(R Z7529 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4271 u90 90) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1126,Z5294,Z1126,Z1126⟩,⟨(R u57 Z2089 57),(R Z6479 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7753 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z579 76),Z4564,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1484,(R Z5433 u91 91),Z1484,Z1484⟩,⟨(R u62 Z2351 62),(R Z7032 u44 44),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3425⟩,⟨⟨(R u7 Z723 7),(R Z4964 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5593,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z7295,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4071,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1024,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1024,Z1024⟩,⟨Z1934,(R (R Z5786 u56 56) u120 120),Z1934,Z1934⟩,⟨(R u127 Z2866 127),(R Z7594 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4327 u91 91) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R Z5325 u90 90) u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,Z6893,Z2161,Z2161⟩,⟨(R u127 Z3247 127),Z7788,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z609,Z4641,Z609,Z609⟩,⟨Z1554,(R Z5465 u91 91),Z1554,Z1554⟩,⟨(R Z2396 u102 102),Z7077,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3471⟩,⟨⟨Z774,(R Z5002 u102 102),Z774,Z774⟩,⟨(R u114 Z1758 114),Z5625,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7335,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4112 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1072,(R Z5215 u91 91),Z1072,Z1072⟩,⟨(R u7 Z1992 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2956 121),(R Z7650 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4387 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u84 84),(R (R Z5366 u90 90) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2212 u44 44),Z6934,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,(R Z7839 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z651,(R (R Z4724 u56 56) u120 120),Z651,Z651⟩,⟨Z1614,(R Z5489 u91 91),Z1614,Z1614⟩,⟨Z2454,(R Z7154 u44 44),Z2454,Z2454⟩,Z3530⟩,⟨⟨Z800,Z5038,Z800,Z800⟩,⟨Z1818,(R (R Z5669 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2649,Z7383,Z2649,Z2649⟩,Z3739⟩⟩,⟨⟨⟨Z268,Z4208,Z268,Z268⟩,⟨(R Z1100 u30 30),(R Z5264 u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2032,(R Z6087 u44 44),Z2032,Z2032⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7723 u44 44),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z467 76),Z4507,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1312 u28 28),(R Z5395 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2318,Z6986,Z2318,Z2318⟩,Z3375⟩,⟨⟨Z693,(R (R Z4934 u56 56) u120 120),Z693,Z693⟩,⟨Z1658,(R Z5542 u107 107),Z1658,Z1658⟩,⟨Z2500,Z7200,Z2500,Z2500⟩,Z3575⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,(R Z5710 u102 102),Z1856,Z1856⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7464 u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5150 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1914,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1914,Z1914⟩,⟨(R Z2770 u125 125),(R Z7568 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4279 u90 90) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z5307 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R (R Z6555 u28 28) u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7757 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),Z4581,(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨(R Z1495 u125 125),(R Z5447 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2360 62),(R Z7058 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3441⟩,⟨⟨(R u71 Z739 71),Z4983,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1714,(R Z5598 u102 102),Z1714,Z1714⟩,⟨(R u114 Z2590 114),Z7300,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4080 u102 102),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1047,(R Z5176 u84 84),Z1047,Z1047⟩,⟨Z1943,(R Z5794 u107 107),Z1943,Z1943⟩,⟨(R u57 Z2935 57),Z7613,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4336 u91 91) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2167,(R Z6897 u44 44),Z2167,Z2167⟩,⟨(R u127 Z3257 127),(R Z7812 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z621,(R (R Z4663 u56 56) u120 120),Z621,Z621⟩,⟨Z1564,(R (R (R Z5470 u56 56) u91 91) u120 120),Z1564,Z1564⟩,⟨Z2405,Z7101,Z2405,Z2405⟩,Z3493⟩,⟨⟨(R Z781 u12 12),(R Z5007 u102 102),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1770,Z5634,Z1770,Z1770⟩,⟨Z2623,Z7340,Z2623,Z2623⟩,Z3708⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4151 u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1076,Z5231,Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R (R Z5835 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R Z7692 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4416,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5375 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2282,Z6940,Z2282,Z2282⟩,⟨Z3321,Z7848,Z3321,Z3321⟩⟩,⟨⟨Z657,(R (R Z4912 u84 84) u107 107),Z657,Z657⟩,⟨Z1634,(R Z5499 u91 91),Z1634,Z1634⟩,⟨(R (R Z2475 u44 44) u64 64),Z7161,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3545⟩,⟨⟨Z804,(R (R Z5048 u56 56) u120 120),Z804,Z804⟩,⟨Z1830,Z5680,Z1830,Z1830⟩,⟨Z2663,Z7399,Z2663,Z2663⟩,Z3758⟩⟩,⟨⟨⟨Z284,(R Z4220 u107 107),Z284,Z284⟩,⟨Z1105,Z5273,Z1105,Z1105⟩,⟨(R Z2054 u56 56),Z6245,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7736 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4523 u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1364 u28 28),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2325,(R Z6996 u28 28),Z2325,Z2325⟩,Z3382⟩,⟨⟨Z701,(R (R Z4941 u90 90) u102 102),Z701,Z701⟩,⟨(R u1 Z1672 1),(R Z5555 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2504,Z7232,Z2504,Z2504⟩,Z3593⟩,⟨⟨Z859,(R (R Z5100 u84 84) u91 91),Z859,Z859⟩,⟨(R u68 Z1860 68),(R Z5715 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2731,Z7474,Z2731,Z2731⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u114 Z897 114),(R Z5117 u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1865,(R (R (R Z5729 u56 56) u102 102) u120 120),Z1865,Z1865⟩,⟨Z2744,Z7495,Z2744,Z2744⟩⟩,⟨⟨(R Z296 u102 102),Z4240,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1114,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1114,Z1114⟩,⟨(R Z2078 u102 102),(R Z6311 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3117,(R Z7743 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z512,(R (R (R Z4541 u56 56) u102 102) u120 120),Z512,Z512⟩,⟨Z1461,(R Z5421 u91 91),Z1461,Z1461⟩,⟨Z2339,Z7016,Z2339,Z2339⟩,Z3390⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z5568,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),(R Z7252 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4052 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z974,(R (R Z5158 u84 84) u107 107),Z974,Z974⟩,⟨Z1923,Z5766,Z1923,Z1923⟩,⟨(R u62 Z2792 62),(R Z7584 u44 44),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5316 u90 90) u91 91) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u107 107),(R Z6659 u44 44),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3208 126),(R Z7766 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4608 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u126 Z1530 126),(R (R (R Z5455 u91 91) u102 102) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2368 62),(R Z7064 u44 44),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3451⟩,⟨⟨(R u71 Z748 71),Z4992,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1735 u50 50),(R (R (R Z5605 u56 56) u102 102) u120 120),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 Z2599 114),Z7314,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4091,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1056,(R (R Z5193 u90 90) u91 91),Z1056,Z1056⟩,⟨Z1950,(R Z5809 u107 107),Z1950,Z1950⟩,⟨(R u57 Z2941 57),Z7626,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1193,(R Z5353 u90 90),Z1193,Z1193⟩,⟨(R Z2186 u122 122),(R Z6922 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7823 u44 44),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z635,(R (R Z4700 u56 56) u120 120),Z635,Z635⟩,⟨(R u127 Z1583 127),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2430 127),(R Z7131 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3517⟩,⟨⟨(R u76 Z790 76),Z5014,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1788,(R (R Z5650 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2639,(R Z7357 u28 28),Z2639,Z2639⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1086,(R (R Z5244 u56 56) u120 120),Z1086,Z1086⟩,⟨(R u71 Z2019 71),(R (R Z5850 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z7708 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z436,Z4464,Z436,Z436⟩,⟨(R u57 Z1244 57),(R (R Z5385 u90 90) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2287 76),Z6965,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3328⟩,⟨⟨(R Z678 u30 30),(R Z4922 u91 91),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1641,(R (R (R Z5506 u56 56) u91 91) u120 120),Z1641,Z1641⟩,⟨Z2482,Z7173,Z2482,Z2482⟩,Z3564⟩,⟨⟨(R u1 Z821 1),(R Z5069 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1847,(R (R Z5690 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2675,Z7438,Z2675,Z2675⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z919,(R (R (R Z5135 u56 56) u84 84) u120 120),Z919,Z919⟩,⟨Z1876,(R (R (R Z5735 u56 56) u102 102) u120 120),Z1876,Z1876⟩,⟨Z2755,(R Z7525 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z305 7),(R Z4263 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1123,(R (R Z5289 u56 56) u120 120),Z1123,Z1123⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6411 u28 28),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z3123 u122 122),(R Z7749 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z4556 u107 107),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R Z1472 u30 30),(R Z5427 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2346 u125 125),Z7024,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3417⟩,⟨⟨(R u7 Z719 7),(R Z4958 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R (R Z5581 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7274 u44 44),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3617⟩⟩,⟨⟨⟨Z35,(R Z4063 u91 91),Z35,Z35⟩,⟨(R (R Z994 u4 4) u28 28),(R Z5165 u84 84),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1930,(R (R Z5780 u56 56) u120 120),Z1930,Z1930⟩,⟨Z2825,(R Z7591 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),(R Z4321 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R Z5320 u90 90) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2154,(R Z6695 u44 44),Z2154,Z2154⟩,⟨(R u127 Z3244 127),Z7782,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),Z4636,(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨(R u126 Z1542 126),(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2386 126),Z7074,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3458⟩,⟨⟨Z762,Z4998,Z762,Z762⟩,⟨(R u114 Z1752 114),(R (R Z5614 u56 56) u120 120),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7332,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4107,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1064,(R Z5210 u91 91),Z1064,Z1064⟩,⟨(R u7 Z1986 7),Z5819,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z7643 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4375,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1206 u56 56),(R Z5361 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2207,Z6927,Z2207,Z2207⟩,⟨(R u126 Z3302 126),Z7834,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z647,(R (R Z4712 u56 56) u120 120),Z647,Z647⟩,⟨(R u127 Z1595 127),(R Z5484 u91 91),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2441 127),Z7146,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3524⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5659 u102 102),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2645,(R Z7373 u44 44),Z2645,Z2645⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4192 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1095,(R (R Z5259 u102 102) u107 107),Z1095,Z1095⟩,⟨Z2024,Z6053,Z2024,Z2024⟩,⟨(R u57 Z3032 57),(R Z7719 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z460,Z4488,Z460,Z460⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5392 u90 90),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2310,Z6976,Z2310,Z2310⟩,Z3341⟩,⟨⟨Z686,Z4930,Z686,Z686⟩,⟨Z1654,(R Z5535 u102 102),Z1654,Z1654⟩,⟨Z2488,Z7193,Z2488,Z2488⟩,Z3570⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1851 68),Z5703,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u114 Z2695 114),(R Z7448 u28 28),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z940,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z940,Z940⟩,⟨Z1908,(R (R (R Z5747 u56 56) u102 102) u120 120),Z1908,Z1908⟩,⟨(R Z2766 u125 125),(R Z7542 u44 44),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4272 u90 90) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1127,(R (R Z5295 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u57 Z2091 57),(R Z6495 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3181 62),(R Z7754 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),Z4576,(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨Z1485,(R (R (R Z5440 u56 56) u91 91) u120 120),Z1485,Z1485⟩,⟨(R u62 Z2354 62),Z7047,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3427⟩,⟨⟨(R u7 Z725 7),Z4975,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z5594,Z1706,Z1706⟩,⟨(R u121 Z2548 121),(R Z7297 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3627⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4075,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,(R Z5170 u84 84),Z1032,Z1032⟩,⟨Z1935,(R Z5791 u107 107),Z1935,Z1935⟩,⟨(R u127 Z2868 127),(R Z7595 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4331 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5327 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u44 44),Z6894,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7799 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z615,Z4643,Z615,Z615⟩,⟨Z1555,(R Z5466 u91 91),Z1555,Z1555⟩,⟨Z2401,(R Z7078 u44 44),Z2401,Z2401⟩,Z3472⟩,⟨⟨Z778,(R (R Z5003 u102 102) u107 107),Z778,Z778⟩,⟨(R Z1760 u102 102),Z5628,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2613,Z7336,Z2613,Z2613⟩,Z3691⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),(R Z4139 u84 84),(R u76 (R u68 Z178 68) 76),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1073,(R Z5218 u91 91),Z1073,Z1073⟩,⟨(R u7 Z1993 7),Z5830,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2957 121),(R Z7674 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4391,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5369 u90 90) u102 102),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2279,(R Z6936 u28 28),Z2279,Z2279⟩,⟨Z3318,(R Z7843 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z652,(R (R Z4906 u84 84) u91 91),Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5490 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2458,Z7158,Z2458,Z2458⟩,Z3531⟩,⟨⟨(R u76 Z801 76),(R (R Z5039 u56 56) u120 120),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1819,Z5670,Z1819,Z1819⟩,⟨Z2660,(R Z7384 u44 44),Z2660,Z2660⟩,Z3741⟩⟩,⟨⟨⟨Z269,(R Z4212 u102 102),Z269,Z269⟩,⟨(R Z1101 u30 30),(R (R (R Z5265 u56 56) u102 102) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2041,(R Z6155 u44 44),Z2041,Z2041⟩,⟨(R u121 Z3046 121),(R Z7728 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4515 u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5399 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2319,(R Z6988 u44 44),Z2319,Z2319⟩,Z3376⟩,⟨⟨Z696,(R (R Z4937 u90 90) u91 91),Z696,Z696⟩,⟨Z1659,Z5547,Z1659,Z1659⟩,⟨Z2501,(R Z7217 u28 28),Z2501,Z2501⟩,Z3579⟩,⟨⟨(R u65 Z853 65),(R (R Z5095 u84 84) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u68 Z1857 68),(R Z5712 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2719,Z7468,Z2719,Z2719⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5153 u84 84),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R Z1919 u102 102),(R Z5759 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2771 u125 125),Z7572,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4283 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5308,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),(R Z6559 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),(R Z7760 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4583,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1496 u125 125),(R Z5450 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2362 62),Z7060,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3443⟩,⟨⟨(R u71 Z740 71),Z4984,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1717,(R Z5600 u102 102),Z1717,Z1717⟩,⟨(R u114 Z2592 114),Z7301,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4083,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1049,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1049,Z1049⟩,⟨Z1945,(R Z5798 u107 107),Z1945,Z1945⟩,⟨(R u57 Z2936 57),(R Z7614 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4339 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R Z5341 u90 90) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2173,Z6911,Z2173,Z2173⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7813 u44 44),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z628,(R (R Z4664 u56 56) u120 120),Z628,Z628⟩,⟨Z1574,(R Z5471 u91 91),Z1574,Z1574⟩,⟨Z2406,(R Z7103 u44 44),Z2406,Z2406⟩,Z3498⟩,⟨⟨(R Z783 u12 12),(R Z5008 u102 102),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1773,(R (R Z5635 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2632,Z7342,Z2632,Z2632⟩,Z3710⟩⟩,⟨⟨⟨Z194,(R (R Z4155 u84 84) u107 107),Z194,Z194⟩,⟨Z1077,(R (R Z5232 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R (R Z5844 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7693 u28 28) u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4431,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u76 Z2283 76),Z6941,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3322,(R Z7849 u44 44),Z3322,Z3322⟩⟩,⟨⟨Z663,(R Z4914 u84 84),Z663,Z663⟩,⟨Z1635,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1635,Z1635⟩,⟨(R (R Z2477 u44 44) u64 64),Z7162,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3546⟩,⟨⟨Z808,(R (R Z5051 u56 56) u120 120),Z808,Z808⟩,⟨(R Z1839 u44 44),Z5683,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2664,(R Z7413 u28 28),Z2664,Z2664⟩,Z3759⟩⟩,⟨⟨⟨Z287,Z4223,Z287,Z287⟩,⟨Z1106,(R (R Z5274 u56 56) u120 120),Z1106,Z1106⟩,⟨(R Z2055 u56 56),Z6269,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7738 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4524 u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1365 u28 28),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2330,(R Z6998 u28 28),Z2330,Z2330⟩,Z3384⟩,⟨⟨Z702,(R Z4942 u90 90),Z702,Z702⟩,⟨(R u1 Z1677 1),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2505,Z7242,Z2505,Z2505⟩,Z3595⟩,⟨⟨Z864,(R (R Z5106 u84 84) u107 107),Z864,Z864⟩,⟨Z1861,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z1861,Z1861⟩,⟨Z2735,(R Z7475 u44 44),Z2735,Z2735⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 Z909 114),(R Z5123 u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1871,(R Z5730 u102 102),Z1871,Z1871⟩,⟨Z2748,(R Z7512 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4243 u56 56) u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1115,(R Z5283 u107 107),Z1115,Z1115⟩,⟨(R (R Z2079 u102 102) u120 120),Z6359,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R Z3118 u122 122),(R Z7745 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4543 u56 56) u102 102) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1464,(R (R Z5422 u91 91) u107 107),Z1464,Z1464⟩,⟨(R Z2342 u125 125),(R Z7018 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3412⟩,⟨⟨(R u7 Z713 7),(R Z4952 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),(R (R Z5569 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),(R Z7254 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,(R (R Z5160 u84 84) u107 107),Z977,Z977⟩,⟨Z1925,Z5769,Z1925,Z1925⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z7588 u28 28),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R Z5317 u90 90) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z6675 u44 44),Z2136,Z2136⟩,⟨(R u126 Z3209 126),(R Z7768 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R u126 Z1535 126),(R (R Z5456 u91 91) u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2377 126),Z7066,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3452⟩,⟨⟨(R u71 Z749 71),(R Z4993 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,(R Z5606 u102 102),Z1740,Z1740⟩,⟨(R u114 Z2602 114),Z7320,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4092,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1058,(R (R Z5197 u90 90) u102 102),Z1058,Z1058⟩,⟨Z1977,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1977,Z1977⟩,⟨(R u57 Z2943 57),(R Z7627 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,(R (R Z5354 u90 90) u107 107),Z1196,Z1196⟩,⟨(R Z2187 u122 122),Z6924,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7825,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z641,Z4701,Z641,Z641⟩,⟨(R u127 Z1588 127),(R (R Z5479 u91 91) u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2431,(R Z7132 u28 28),Z2431,Z2431⟩,Z3519⟩,⟨⟨(R u76 Z791 76),Z5017,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1790,(R Z5653 u102 102),Z1790,Z1790⟩,⟨Z2640,(R Z7359 u28 28),Z2640,Z2640⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,Z5251,Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R (R Z5863 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),Z7712,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,Z4476,Z440,Z440⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2288 76),(R Z6967 u44 44),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3333⟩,⟨⟨Z679,(R Z4926 u102 102),Z679,Z679⟩,⟨Z1642,(R (R Z5529 u56 56) u120 120),Z1642,Z1642⟩,⟨Z2484,(R Z7178 u28 28),Z2484,Z2484⟩,Z3566⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u68 Z1848 68),Z5691,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2676,(R Z7440 u44 44),Z2676,Z2676⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3866,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z922,(R (R Z5138 u84 84) u102 102),Z922,Z922⟩,⟨Z1879,(R Z5736 u102 102),Z1879,Z1879⟩,⟨Z2757,(R Z7526 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z306 7),(R Z4267 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1124,Z5290,Z1124,Z1124⟩,⟨Z2083,(R Z6435 u44 44),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7751 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),Z4559,(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,⟨Z1475,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1475,Z1475⟩,⟨(R Z2347 u125 125),Z7026,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3422⟩,⟨⟨(R u7 Z720 7),(R Z4959 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5582,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7276,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4064 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z5167 u84 84),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1931,(R (R Z5783 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u127 Z2862 127),(R Z7592 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4323 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R (R Z5323 u90 90) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2157 u44 44),Z6889,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3245 127),(R Z7783 u44 44),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4639 u56 56) u120 120),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1546 126),(R (R Z5462 u91 91) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),Z7075,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3469⟩,⟨⟨Z768,(R (R Z4999 u56 56) u120 120),Z768,Z768⟩,⟨Z1753,(R Z5621 u107 107),Z1753,Z1753⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7333 u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4108,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,(R (R Z5211 u91 91) u102 102),Z1067,Z1067⟩,⟨(R u7 Z1987 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),(R Z7646 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4379 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1210,(R (R Z5363 u90 90) u102 102),Z1210,Z1210⟩,⟨Z2209,(R Z6928 u44 44),Z2209,Z2209⟩,⟨(R u126 Z3303 126),(R Z7837 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z649,(R (R Z4721 u56 56) u120 120),Z649,Z649⟩,⟨(R Z1600 u91 91),(R (R (R Z5485 u56 56) u91 91) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u127 Z2443 127),Z7147,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3527⟩,⟨⟨Z798,Z5032,Z798,Z798⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R (R Z5660 u56 56) u102 102) u120 120),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2646,Z7377,Z2646,Z2646⟩,Z3737⟩⟩,⟨⟨⟨Z247,(R Z4195 u91 91),Z247,Z247⟩,⟨(R Z1097 u30 30),(R Z5260 u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2030,Z6059,Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z7720,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4504 u56 56) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5393 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2313,Z6977,Z2313,Z2313⟩,Z3372⟩,⟨⟨Z687,Z4932,Z687,Z687⟩,⟨Z1655,(R Z5538 u102 102),Z1655,Z1655⟩,⟨Z2489,Z7196,Z2489,Z2489⟩,Z3572⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u68 Z1853 68),(R (R Z5705 u56 56) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2700,(R Z7451 u28 28),Z2700,Z2700⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R (R Z5146 u84 84) u102 102),Z943,Z943⟩,⟨Z1909,(R Z5748 u102 102),Z1909,Z1909⟩,⟨(R Z2767 u125 125),(R Z7548 u44 44),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4275 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1128,Z5296,Z1128,Z1128⟩,⟨(R u57 Z2093 57),(R Z6543 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3182 62),(R (R Z7755 u28 28) u44 44),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R Z4579 u56 56) u120 120),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨Z1487,(R (R Z5445 u91 91) u107 107),Z1487,Z1487⟩,⟨(R u62 Z2356 62),(R Z7049 u44 44),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3428⟩,⟨⟨(R u71 Z733 71),(R (R Z4976 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R (R Z5595 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z7298,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4076,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R Z5173 u84 84),Z1044,Z1044⟩,⟨Z1936,(R Z5792 u107 107),Z1936,Z1936⟩,⟨(R u127 Z2869 127),(R Z7596 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4332 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R (R Z5331 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,Z6895,Z2164,Z2164⟩,⟨(R u127 Z3255 127),(R Z7804 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,Z4660,Z618,Z618⟩,⟨Z1558,(R Z5468 u91 91),Z1558,Z1558⟩,⟨Z2402,(R Z7091 u44 44),Z2402,Z2402⟩,Z3475⟩,⟨⟨(R Z779 u12 12),(R Z5004 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1766,(R (R Z5629 u56 56) u120 120),Z1766,Z1766⟩,⟨Z2619,Z7337,Z2619,Z2619⟩,Z3696⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R (R Z4147 u84 84) u102 102),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1074,(R (R (R Z5219 u56 56) u91 91) u120 120),Z1074,Z1074⟩,⟨(R u7 Z1995 7),(R (R Z5832 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z7678 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4408,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2280,Z6938,Z2280,Z2280⟩,⟨Z3319,(R Z7844 u44 44),Z3319,Z3319⟩⟩,⟨⟨Z653,(R (R Z4910 u84 84) u102 102),Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5491 u56 56) u91 91) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z7159 u44 44),Z2463,Z2463⟩,Z3533⟩,⟨⟨(R u76 Z802 76),Z5040,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1821,(R Z5676 u107 107),Z1821,Z1821⟩,⟨Z2661,Z7386,Z2661,Z2661⟩,Z3753⟩⟩,⟨⟨⟨Z270,Z4215,Z270,Z270⟩,⟨(R Z1102 u30 30),(R Z5266 u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2052,(R Z6195 u28 28),Z2052,Z2052⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7734 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z473,(R Z4516 u102 102),Z473,Z473⟩,⟨Z1358,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1358,Z1358⟩,⟨Z2320,(R Z6993 u28 28),Z2320,Z2320⟩,Z3378⟩,⟨⟨Z699,(R Z4939 u90 90),Z699,Z699⟩,⟨(R u1 Z1663 1),(R (R Z5548 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2502,Z7218,Z2502,Z2502⟩,Z3589⟩,⟨⟨(R u65 Z854 65),(R (R Z5098 u84 84) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1858,(R Z5713 u102 102),Z1858,Z1858⟩,⟨Z2722,Z7469,Z2722,Z2722⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1920 u102 102),Z5761,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2772,(R Z7574 u44 44),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z325 71),(R Z4284 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R Z5310 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),Z6583,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z7761 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4591 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1497 u125 125),(R (R (R Z5451 u56 56) u91 91) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2364 62),Z7061,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3445⟩,⟨⟨(R u71 Z742 71),Z4987,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R Z5601 u102 102),Z1723,Z1723⟩,⟨(R u114 Z2593 114),Z7302,(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4084,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1051,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1051,Z1051⟩,⟨Z1946,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1946,Z1946⟩,⟨(R u57 Z2938 57),(R Z7619 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4340 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5342 u90 90),Z1182,Z1182⟩,⟨Z2177,(R Z6913 u44 44),Z2177,Z2177⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7814 u44 44),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z629,Z4665,Z629,Z629⟩,⟨(R Z1577 u63 63),(R (R Z5473 u91 91) u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2412,(R Z7118 u28 28),Z2412,Z2412⟩,Z3501⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5009 u56 56) u102 102) u120 120),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1776,(R (R Z5644 u56 56) u120 120),Z1776,Z1776⟩,⟨Z2635,Z7347,Z2635,Z2635⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4160 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5233,Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z5845,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7694 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4439,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5380 u90 90),Z1235,Z1235⟩,⟨(R u76 Z2284 76),(R Z6942 u44 44),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3323⟩,⟨⟨(R Z675 u30 30),(R Z4917 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1637,(R Z5501 u91 91),Z1637,Z1637⟩,⟨(R Z2478 u64 64),(R Z7163 u44 44),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3547⟩,⟨⟨Z811,(R (R Z5054 u56 56) u120 120),Z811,Z811⟩,⟨(R (R Z1840 u4 4) u44 44),(R (R Z5684 u56 56) u120 120),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2665,Z7417,Z2665,Z2665⟩,Z3760⟩⟩,⟨⟨⟨Z290,Z4224,Z290,Z290⟩,⟨Z1107,Z5275,Z1107,Z1107⟩,⟨Z2061,Z6271,Z2061,Z2061⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7739 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z484,(R Z4527 u102 102),Z484,Z484⟩,⟨(R u76 Z1439 76),(R Z5413 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2332,(R Z6999 u28 28),Z2332,Z2332⟩,Z3385⟩,⟨⟨Z703,(R (R Z4943 u90 90) u107 107),Z703,Z703⟩,⟨(R u1 Z1678 1),Z5559,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2506,(R Z7244 u44 44),Z2506,Z2506⟩,Z3596⟩,⟨⟨Z869,(R Z5111 u84 84),Z869,Z869⟩,⟨(R u68 Z1862 68),(R (R Z5723 u102 102) u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2740,(R Z7479 u44 44),Z2740,Z2740⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3862,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1873,(R Z5733 u102 102),Z1873,Z1873⟩,⟨Z2749,(R Z7518 u44 44),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4244 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1116,Z5287,Z1116,Z1116⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z6387 u44 44),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z3119 u122 122),(R Z7746 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4544 u56 56) u102 102) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1469 u30 30),(R Z5423 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2344 u125 125),Z7022,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3413⟩,⟨⟨(R u7 Z714 7),(R Z4954 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z5577,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2525 57),(R Z7255 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4059 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z983,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z983,Z983⟩,⟨Z1927,(R (R Z5771 u56 56) u120 120),Z1927,Z1927⟩,⟨(R u126 Z2807 126),(R Z7589 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4315 u91 91),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2143,Z6683,Z2143,Z2143⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z7772 u44 44),(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨(R u126 Z1536 126),(R (R Z5457 u91 91) u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2380 126),Z7070,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3454⟩,⟨⟨(R u71 Z751 71),Z4994,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 Z1741 114),Z5609,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u114 Z2605 114),(R Z7322 u28 28),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4095,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1060,(R Z5204 u90 90),Z1060,Z1060⟩,⟨(R u7 Z1981 7),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),(R Z7628 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4364 u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1199,(R Z5356 u90 90),Z1199,Z1199⟩,⟨(R Z2188 u122 122),Z6925,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7826,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z644,Z4704,Z644,Z644⟩,⟨(R u127 Z1589 127),(R Z5481 u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2435 127),(R Z7135 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3521⟩,⟨⟨(R u76 Z795 76),(R (R Z5018 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z5655 u102 102),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2642,(R Z7360 u28 28),Z2642,Z2642⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1089,(R (R Z5255 u56 56) u120 120),Z1089,Z1089⟩,⟨(R u71 Z2022 71),(R (R Z5866 u56 56) u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),(R Z7714 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z450,(R Z4480 u107 107),Z450,Z450⟩,⟨(R u121 Z1279 121),(R (R Z5388 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u107 107),(R Z6972 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3337⟩,⟨⟨Z681,(R Z4928 u107 107),Z681,Z681⟩,⟨Z1644,(R (R Z5533 u102 102) u107 107),Z1644,Z1644⟩,⟨Z2485,Z7179,Z2485,Z2485⟩,Z3568⟩,⟨⟨(R u65 Z840 65),(R Z5071 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1849,(R (R Z5699 u56 56) u120 120),Z1849,Z1849⟩,⟨Z2686,(R Z7446 u28 28),Z2686,Z2686⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,(R (R (R Z5139 u84 84) u102 102) u107 107),Z926,Z926⟩,⟨Z1893,(R (R (R Z5744 u56 56) u102 102) u120 120),Z1893,Z1893⟩,⟨Z2758,(R (R Z7527 u28 28) u44 44),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z309 7),(R Z4268 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1125,Z5293,Z1125,Z1125⟩,⟨(R u57 Z2086 57),(R Z6455 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7752 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),Z4560,(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,⟨Z1481,(R Z5429 u91 91),Z1481,Z1481⟩,⟨Z2348,(R Z7027 u44 44),Z2348,Z2348⟩,Z3424⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R (R Z5584 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7283 u44 44),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4067,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5168 u84 84),Z1023,Z1023⟩,⟨Z1933,Z5784,Z1933,Z1933⟩,⟨(R u127 Z2865 127),(R (R Z7593 u28 28) u44 44),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4325 u91 91) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2159 u44 44),(R Z6891 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3246 127),(R Z7787 u44 44),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z599,(R (R Z4640 u56 56) u120 120),Z599,Z599⟩,⟨Z1553,(R (R Z5464 u91 91) u107 107),Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z7076,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3470⟩,⟨⟨Z773,Z5000,Z773,Z773⟩,⟨(R u114 Z1754 114),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7334,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4111 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1070,(R (R Z5213 u91 91) u107 107),Z1070,Z1070⟩,⟨(R u7 Z1990 7),Z5821,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2955 121),(R Z7649 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4383,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,(R (R Z5365 u90 90) u102 102),Z1222,Z1222⟩,⟨(R Z2210 u44 44),Z6931,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3306 126),(R Z7838 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z650,(R (R Z4723 u56 56) u120 120),Z650,Z650⟩,⟨Z1606,(R Z5486 u91 91),Z1606,Z1606⟩,⟨(R Z2449 u107 107),(R Z7148 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3528⟩,⟨⟨Z799,(R (R Z5033 u56 56) u120 120),Z799,Z799⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5663 u107 107),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2647,(R Z7379 u44 44),Z2647,Z2647⟩,Z3738⟩⟩,⟨⟨⟨Z267,Z4199,Z267,Z267⟩,⟨(R Z1098 u30 30),(R Z5261 u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2031,Z6083,Z2031,Z2031⟩,⟨(R u57 Z3034 57),Z7722,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4505,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2316,(R Z6982 u28 28),Z2316,Z2316⟩,Z3373⟩,⟨⟨Z692,Z4933,Z692,Z692⟩,⟨Z1656,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1656,Z1656⟩,⟨Z2495,(R Z7198 u44 44),Z2495,Z2495⟩,Z3574⟩,⟨⟨(R u65 Z849 65),(R (R Z5086 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),(R Z5709 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u114 Z2706 114),Z7455,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R Z5148 u84 84) u107 107),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1911,(R (R (R Z5750 u56 56) u102 102) u120 120),Z1911,Z1911⟩,⟨(R Z2769 u125 125),(R Z7557 u44 44),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4276 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z5304 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6551 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3191 62),(R Z7756 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4580 u56 56) u120 120),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1490,(R Z5446 u91 91),Z1490,Z1490⟩,⟨(R u62 Z2358 62),Z7056,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3430⟩,⟨⟨(R u71 Z736 71),(R Z4980 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1713,Z5596,Z1713,Z1713⟩,⟨(R u121 Z2551 121),Z7299,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4079 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1046,Z1046⟩,⟨Z1937,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1937,Z1937⟩,⟨(R Z2874 u120 120),(R Z7608 u44 44),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4335 u91 91) u107 107),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1172 71),(R Z5335 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2166,Z6896,Z2166,Z2166⟩,⟨(R u127 Z3256 127),(R Z7808 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z620,(R (R Z4661 u56 56) u120 120),Z620,Z620⟩,⟨Z1559,(R Z5469 u91 91),Z1559,Z1559⟩,⟨Z2403,(R Z7097 u28 28),Z2403,Z2403⟩,Z3491⟩,⟨⟨(R Z780 u12 12),(R Z5005 u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1767,Z5630,Z1767,Z1767⟩,⟨Z2620,Z7338,Z2620,Z2620⟩,Z3707⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),(R (R Z4148 u84 84) u102 102),(R u76 (R u68 Z185 68) 76),(R u76 (R u68 Z185 68) 76)⟩,⟨Z1075,(R Z5220 u91 91),Z1075,Z1075⟩,⟨(R u71 Z2007 71),Z5833,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z7691 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4412 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u120 120),(R (R Z5371 u90 90) u102 102),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u76 Z2281 76),Z6939,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3320,(R Z7845 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z654,(R Z4911 u84 84),Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5492 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2469,Z7160,Z2469,Z2469⟩,Z3534⟩,⟨⟨(R u76 Z803 76),Z5047,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1824,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1824,Z1824⟩,⟨Z2662,(R Z7388 u44 44),Z2662,Z2662⟩,Z3756⟩⟩,⟨⟨⟨Z271,Z4216,Z271,Z271⟩,⟨Z1103,(R Z5268 u107 107),Z1103,Z1103⟩,⟨(R Z2053 u56 56),(R Z6219 u44 44),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3071,(R Z7735 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4520 u102 102) u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1363 u28 28),(R Z5401 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2323,(R Z6995 u28 28),Z2323,Z2323⟩,Z3380⟩,⟨⟨Z700,(R Z4940 u90 90),Z700,Z700⟩,⟨(R u1 Z1666 1),(R Z5552 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2503,Z7221,Z2503,Z2503⟩,Z3591⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1859 68),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2725,(R Z7470 u44 44),Z2725,Z2725⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5155 u84 84),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1921 u102 102),Z5764,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 Z2780 62),(R Z7578 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4300 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R (R Z5313 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),(R Z6587 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),(R Z7762 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z4592 u107 107),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R Z1498 u125 125),(R Z5452 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2365 62),Z7062,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3446⟩,⟨⟨(R u71 Z745 71),(R (R Z4988 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1725,(R Z5603 u102 102),Z1725,Z1725⟩,⟨(R u114 Z2596 114),(R Z7303 u44 44),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3653⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4087 u107 107),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1053,(R Z5188 u84 84),Z1053,Z1053⟩,⟨Z1948,(R Z5800 u107 107),Z1948,Z1948⟩,⟨(R u57 Z2939 57),(R Z7623 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4343 u91 91),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1184,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1184,Z1184⟩,⟨(R Z2183 u122 122),Z6919,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7819 u44 44),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z631,Z4667,Z631,Z631⟩,⟨Z1581,(R (R Z5474 u91 91) u107 107),Z1581,Z1581⟩,⟨(R Z2427 u63 63),Z7122,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3505⟩,⟨⟨Z787,(R Z5010 u102 102),Z787,Z787⟩,⟨Z1777,(R (R Z5647 u56 56) u120 120),Z1777,Z1777⟩,⟨Z2637,(R Z7353 u28 28),Z2637,Z2637⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4163 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5237,Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R (R Z5847 u56 56) u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7695 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4443,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2285,Z6947,Z2285,Z2285⟩,Z3324⟩,⟨⟨(R Z676 u30 30),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1638,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1638,Z1638⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7167 u44 44),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3550⟩,⟨⟨(R u1 Z814 1),(R (R Z5058 u84 84) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z5685,Z1845,Z1845⟩,⟨Z2666,(R Z7419 u44 44),Z2666,Z2666⟩,Z3762⟩⟩,⟨⟨⟨Z294,Z4227,Z294,Z294⟩,⟨Z1108,(R Z5280 u107 107),Z1108,Z1108⟩,⟨Z2074,(R Z6279 u44 44),Z2074,Z2074⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7741 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4528 u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2334,Z7003,Z2334,Z2334⟩,Z3386⟩,⟨⟨Z704,(R Z4945 u90 90),Z704,Z704⟩,⟨Z1680,Z5562,Z1680,Z1680⟩,⟨Z2507,(R Z7248 u28 28),Z2507,Z2507⟩,Z3608⟩,⟨⟨Z875,(R (R (R Z5112 u56 56) u84 84) u120 120),Z875,Z875⟩,⟨(R u68 Z1863 68),(R Z5725 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2741,(R Z7484 u44 44),Z2741,Z2741⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31195 ok31195)
