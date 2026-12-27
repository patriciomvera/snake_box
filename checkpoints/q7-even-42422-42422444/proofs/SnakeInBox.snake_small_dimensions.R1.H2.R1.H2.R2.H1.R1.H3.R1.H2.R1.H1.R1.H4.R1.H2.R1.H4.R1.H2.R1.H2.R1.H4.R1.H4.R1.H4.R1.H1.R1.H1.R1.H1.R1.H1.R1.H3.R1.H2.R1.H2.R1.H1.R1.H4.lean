import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s27355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 475147) (lf 57349) (lf 57349)) (node (lf 55528357437477) (lf 864791190724673590) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 6051198663690790535176) (lf 7449862223) (lf 7449862223)) (lf 3162371)) (node (node (lf 106507) (lf 123154362990688) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 981890278728876096) (lf 4228243495) (lf 4228243495)) (node (lf 1549291054346977364) (lf 8191210129628363997196) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3178801)) (node (node (lf 5570224147) (lf 981879282806915112) (lf 5570224147) (lf 5570224147)) (node (lf 135802505322647) (lf 16443179131) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690018337) (lf 7969786163542802956324) (lf 53332690018337) (lf 53332690018337)) (lf 3318163)) (node (node (lf 981871590588432522) (lf 864785693166534700) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 16443179040) (lf 5033746499) (lf 5033746499)) (lf 974899) (lf 981870489734168604))) (node (node (node (lf 1597573) (lf 981890280943468608) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 981884781036519478) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101206735) (lf 7010501413119470108680) (lf 15101206735) (lf 15101206735)) (lf 3260681)) (node (node (lf 774704907479523466) (lf 1008892084880736284) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416572945) (lf 17046683734) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410684874907) (lf 999881586956828694) (lf 120410684874907) (lf 120410684874907)) (lf 3440955)) (node (node (lf 10182836931262867980292) (lf 5771837480) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953559197) (lf 1103500665089097736) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 999900283486847014) (lf 6913040483) (lf 6913040483)) (lf 3309935)) (node (node (lf 1302559) (lf 94566053871660) (lf 1302559) (lf 1302559)) (node (lf 1459221259480481796) (lf 1103492970386636836) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1728691) (lf 9060515880))) (node (node (node (lf 4630618117) (lf 983051) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 983098) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569875) (lf 8191327221019652587528) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 1302667) (lf 10469457948) (lf 1302667) (lf 1302667)) (node (lf 3557187619) (lf 1144030862041071700) (lf 3557187619) (lf 3557187619)) (node (lf 15101304989) (lf 6493992588950267789338) (lf 15101304989) (lf 15101304989)) (lf 3211591)) (node (node (lf 84023517546408279781031942) (lf 1008922871206674472) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96114251527134608856825886) (lf 1103464382010146836) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 13208400238163494748198) (lf 3187075)) (node (node (lf 14966841503) (lf 105559961894964) (lf 14966841503) (lf 14966841503)) (node (lf 1712327) (lf 134702523875376) (lf 1712327) (lf 1712327)) (lf 7986667575) (lf 1105972))) (node (node (node (lf 188423) (lf 119855827861590) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 12885606464) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834291348) (lf 8191020978444014092300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244321)) (node (node (lf 3288473609) (lf 954848889621086236) (lf 3288473609) (lf 3288473609)) (node (lf 11437260579116744491030) (lf 139646433263702) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 140202833862875) (lf 972868784883023904) (lf 140202833862875) (lf 140202833862875)) (lf 3424597)) (node (node (lf 118757323341960) (lf 954857684640104492) (lf 118757323341960) (lf 118757323341960)) (node (lf 35738356162593) (lf 134702523662358) (lf 35738356162593) (lf 35738356162593)) (lf 13503584176538181550126) (lf 9060122635)) (node (node (lf 3422871587) (lf 6845808692) (lf 3422871587) (lf 3422871587)) (node (lf 1486230763019452426) (lf 1103500669115629636) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 2007229) (lf 12214951990)))) (node (node (node (node (lf 548869) (lf 5771837451) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 119858981978166) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040730831) (lf 7674512142180183867400) (lf 16040730831) (lf 16040730831)) (lf 3260675)) (node (node (lf 1155211) (lf 139647037456484) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 1144019866925072448) (lf 11879702695) (lf 11879702695)) (node (lf 1777877) (lf 765693303332274196) (lf 1777877) (lf 1777877)) (lf 3326257)) (node (node (lf 14161191059) (lf 100059182432296) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 675614719150833672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12986944728738600517712) (lf 1071957877390688292) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440993)) (node (node (lf 15944730714125) (lf 123156845821996) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 134704133701664) (lf 14161584323) (lf 14161584323)) (lf 811091) (lf 85771236081692))) (node (node (node (lf 1204363) (lf 14228185172) (lf 1204363) (lf 1204363)) (node (lf 95668720124038) (lf 100062404050998) (lf 95668720124038) (lf 95668720124038)) (node (lf 15101206673) (lf 7305658325498614562824) (lf 15101206673) (lf 15101206673)) (lf 3195149)) (node (node (lf 647185) (lf 94568469331996) (lf 647185) (lf 647185)) (node (lf 11215908654132681310224) (lf 139652607492186) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990912328639266970) (lf 7305658333195195957270) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309887)) (node (node (lf 117108525670547) (lf 105558888153128) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244535) (lf 1103464381473275916) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859747) (lf 8191246172719034187814) (lf 1859747) (lf 1859747)) (lf 3391859)) (node (node (lf 6375612447) (lf 100061329932340) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 1103512761596231716) (lf 1630279) (lf 1630279)) (lf 958549) (lf 139647037456424))) (node (node (node (lf 9463472261) (lf 17046683659) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 116556286296122) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972254741) (lf 666609712812425228) (lf 48933972254741) (lf 48933972254741)) (lf 3227927)) (node (node (lf 1433735) (lf 85768752545820) (lf 1433735) (lf 1433735)) (node (lf 3691405331) (lf 9371954912317672259668) (lf 3691405331) (lf 3691405331)) (node (lf 53332690034775) (lf 6494019610548032061466) (lf 53332690034775) (lf 53332690034775)) (lf 3342663)) (node (node (lf 819742003734659206) (lf 8053768232) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 134702523645972) (lf 140200686117047) (lf 140200686117047)) (lf 15973761226) (lf 3416479)) (node (node (lf 35736342732817) (lf 15033172020) (lf 35736342732817) (lf 35736342732817)) (node (lf 1630345) (lf 1103503966308384816) (lf 1630345) (lf 1630345)) (lf 206716307161204) (lf 9060401204))) (node (node (node (lf 1237127) (lf 6711590923) (lf 1237127) (lf 1237127)) (node (lf 846773498580123812) (lf 12885737536) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641470535) (lf 6125012663782550487052) (lf 52232641470535) (lf 52232641470535)) (lf 3211559)) (node (node (lf 5436219409) (lf 981870488727535644) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503480342) (lf 1008926171352268890) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140202699612367) (lf 999907975236206624) (lf 140202699612367) (lf 140202699612367)) (lf 3408215)) (node (node (lf 118759605043336) (lf 94564845518892) (lf 118759605043336) (lf 118759605043336)) (node (lf 106115691421881) (lf 1103496267982045206) (lf 106115691421881) (lf 106115691421881)) (lf 17114718415) (lf 85770966990876)) (node (node (lf 11476967587) (lf 123152013983796) (lf 11476967587) (lf 11476967587)) (node (lf 14698504387) (lf 1103496271471706186) (lf 14698504387) (lf 14698504387)) (lf 69826438225983) (lf 100064886964278)))) (node (node (node (node (lf 286739) (lf 9060515898) (lf 286739) (lf 286739)) (node (lf 94569074278532) (lf 12214796342) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 693629111553441800) (lf 14966972615) (lf 14966972615)) (lf 3350935)) (node (node (lf 80999653353768227677749252) (lf 139647037456504) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 14227898452) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 6493992585651732906004) (lf 52232909840411) (lf 52232909840411)) (lf 3473717)) (node (node (lf 12013756563) (lf 5771788328) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 1103473177297993736) (lf 12953526455) (lf 12953526455)) (node (lf 123710025212121) (lf 7674638259462424887334) (lf 123710025212121) (lf 123710025212121)) (lf 3391845)) (node (node (lf 103914386137229) (lf 139649520484396) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235342531) (lf 1103473179177041956) (lf 15235342531) (lf 15235342531)) (lf 2023669) (lf 100059182333963))) (node (node (node (lf 1597603) (lf 14630838362) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 105559827677242) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839167571) (lf 6494019600652427411464) (lf 5839167571) (lf 5839167571)) (lf 3326221)) (node (node (lf 647199) (lf 85767678754844) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 139653010145376) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241869853) (lf 972878684648833046) (lf 6241869853) (lf 6241869853)) (lf 3440961)) (node (node (lf 954848892909928580) (lf 14227767336) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956087) (lf 134702523580428) (lf 69823350956087) (lf 69823350956087)) (node (lf 59930162274341) (lf 891817192172601406) (lf 59930162274341) (lf 59930162274341)) (lf 3252619)) (node (node (lf 4228112407) (lf 475188) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 101166210834470) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8523817079) (lf 981879285827190828))) (node (node (node (lf 11074117765) (lf 116557561380948) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 8053768250) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726246480931749908) (lf 6493920523659648335884) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3162395)) (node (node (lf 1695919) (lf 116558702215196) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 1144030862041350228) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701911) (lf 747687700647411744) (lf 69825498701911) (lf 69825498701911)) (lf 3342667)) (node (node (lf 12416376969) (lf 123153356161064) (lf 12416376969) (lf 12416376969)) (node (lf 140200551833759) (lf 1103496267847827476) (lf 140200551833759) (lf 140200551833759)) (lf 130857051963562) (lf 3539325)) (node (node (lf 10625612834976808796176) (lf 17046683700) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1777861) (lf 134703731900490) (lf 1777861) (lf 1777861)) (lf 1007707) (lf 9060515892))) (node (node (node (lf 9740061023700435124228) (lf 139647037456470) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1433647) (lf 8043735284817523802176) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151174) (lf 7010456379322219577356) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326247)) (node (node (lf 11879456905) (lf 1144000075715608604) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091735) (lf 1144034160576233562) (lf 105015777091735) (lf 105015777091735)) (node (lf 1144037465621479582) (lf 7010510435711887654948) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3227993)) (node (node (lf 85231410240267290920763402) (lf 819749696892747820) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 869299194305118384) (lf 1071939182941552662) (lf 869299194305118384) (lf 869299194305118384)) (lf 1958097) (lf 85771235524636)) (node (node (lf 12013854883) (lf 139646433263668) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 1103503968992739416) (lf 5436465223) (lf 5436465223)) (lf 140204310388959) (lf 100064618643510)))) (node (node (node (node (lf 1106053) (lf 12885426183) (lf 1106053) (lf 1106053)) (node (lf 56628003282983) (lf 954863184614424630) (lf 56628003282983) (lf 56628003282983)) (node (lf 1513262256791076880) (lf 999873890375434248) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3383707)) (node (node (lf 95118293049477) (lf 864776894657396764) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 15033172054) (lf 16040583343) (lf 16040583343)) (node (lf 122610379350219) (lf 8191102047635353419796) (lf 122610379350219) (lf 122610379350219)) (lf 3408183)) (node (node (lf 46731190509587) (lf 139646432870440) (lf 46731190509587) (lf 46731190509587)) (node (lf 11585104751532957909018) (lf 1103486371437723656) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709958095056) (lf 891813892429758502) (lf 123709958095056) (lf 123709958095056)) (lf 3457383)) (node (node (lf 990895282651873428) (lf 94566053756972) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 101166076616740) (lf 1613893) (lf 1613893)) (lf 2023651) (lf 9060401192))) (node (node (node (lf 2483101701) (lf 1138788) (lf 2483101701) (lf 2483101701)) (node (lf 1333091880732508196) (lf 14630469690) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698586323) (lf 999900281473581064) (lf 14698586323) (lf 14698586323)) (lf 3260687)) (node (node (lf 1187975) (lf 100066027552796) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 17046683768) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305051) (lf 8191327228716233981974) (lf 15101305051) (lf 15101305051)) (lf 3195205)) (node (node (lf 10256632915856606773254) (lf 819240) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216672815) (lf 1103496267310956556) (lf 69823216672815) (lf 69823216672815)) (node (lf 61029808365639) (lf 8191327255104513048646) (lf 61029808365639) (lf 61029808365639)) (lf 3449251)) (node (node (lf 12819095707) (lf 8053538868) (lf 12819095707) (lf 12819095707)) (node (lf 14564253893) (lf 1103503965637296166) (lf 14564253893) (lf 14564253893)) (lf 8523800663) (lf 100064618266676))) (node (node (node (lf 13221798021) (lf 116557293076564) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 123153356161082) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002018649834406084) (lf 7305577262904345001996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293467)) (node (node (lf 2214731789) (lf 10469802012) (lf 2214731789) (lf 2214731789)) (node (lf 11363716796102272647188) (lf 123152013983830) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 105785658228184424664121374) (lf 792724797103849504) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260753)) (node (node (lf 14563844233) (lf 819749693805723692) (lf 14563844233) (lf 14563844233)) (node (lf 1144019871287591070) (lf 1103472078725873686) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 69826438291503) (lf 3441023)) (node (node (lf 1335331) (lf 116555078336564) (lf 1335331) (lf 1335331)) (node (lf 1712265) (lf 134706147819630) (lf 1712265) (lf 1712265)) (lf 958573) (lf 139647037456436))) (node (node (node (lf 1188972292932182022) (lf 119855828107354) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 7449485359) (lf 1008911876090413120) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348821) (lf 828752500785184780) (lf 53332287348821) (lf 53332287348821)) (lf 3244331)) (node (node (lf 1204243) (lf 864785690750451752) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 123153356210272) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 7010528450110397169700) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 120407060603027) (lf 94564711350316) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115490054320) (lf 1103500666297057306) (lf 106115490054320) (lf 106115490054320)) (lf 15973613744) (lf 10470121500)) (node (node (lf 1351717) (lf 100062269489206) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 630578716770140168) (lf 6375989323) (lf 6375989323)) (lf 140204243271902) (lf 1144014369970962486))))) (node (node (node (node (node (lf 90117) (lf 1138746) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 864791192066850870) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448523) (lf 6124985639985762959368) (lf 14027448523) (lf 14027448523)) (lf 3187075)) (node (node (lf 221195) (lf 1144037459715145824) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 1008911876358930496) (lf 7449468967) (lf 7449468967)) (node (lf 1549304248956297302) (lf 8191327223218675843084) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3211569)) (node (node (lf 10134659219) (lf 1008900880973791272) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1103458883646619656) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332689952801) (lf 855785095276511268) (lf 53332689952801) (lf 53332689952801)) (lf 3342687)) (node (node (lf 1286173) (lf 116559775957036) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 134702925594656) (lf 6644359235) (lf 6644359235)) (lf 1007715) (lf 1008892084880637959))) (node (node (node (lf 1204359) (lf 105562176782400) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 981884782378696758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712335) (lf 7674584199774221926408) (lf 1712335) (lf 1712335)) (lf 3293449)) (node (node (lf 139275) (lf 85768618180636) (lf 139275) (lf 139275)) (node (lf 91880723694654925561987088) (lf 123159932829786) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 999920078253867210) (lf 6272631657866327261206) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522875)) (node (node (lf 10182981046450943836164) (lf 6711361576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12684992669) (lf 1103503963624030216) (lf 12684992669) (lf 12684992669)) (node (lf 6913024067) (lf 1071957877524906022) (lf 6913024067) (lf 6913024067)) (lf 3342703)) (node (node (lf 2214846491) (lf 1144008871808630828) (lf 2214846491) (lf 2214846491)) (node (lf 14295802051) (lf 1103496268921569316) (lf 14295802051) (lf 14295802051)) (lf 1108019663920054450) (lf 9060532264))) (node (node (node (lf 2483200005) (lf 1138808) (lf 2483200005) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 17046683706) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 981901281160872082) (lf 8781650052977196253192) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227925)) (node (node (lf 1433739) (lf 981870486714007580) (lf 1433739) (lf 1433739)) (node (lf 3557187603) (lf 981901273710936148) (lf 3557187603) (lf 3557187603)) (node (lf 14832803997) (lf 7674584209669826576410) (lf 14832803997) (lf 14832803997)) (lf 3227975)) (node (node (lf 10671546515) (lf 116556286296104) (lf 10671546515) (lf 10671546515)) (node (lf 96114251527134608588390430) (lf 134700106776596) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16040878283) (lf 3219847)) (node (node (lf 35736342749213) (lf 14227767348) (lf 35736342749213) (lf 35736342749213)) (node (lf 14027382921) (lf 1103490772168654896) (lf 14027382921) (lf 14027382921)) (lf 17114783927) (lf 425995))) (node (node (node (lf 319495) (lf 119856096297046) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 119859653066816) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 8781316788803793485836) (lf 52232775721031) (lf 52232775721031)) (lf 3277089)) (node (node (lf 5435957257) (lf 954848890963263516) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 139646433280086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195679) (lf 999890383049900064) (lf 123710025195679) (lf 123710025195679)) (lf 3490133)) (node (node (lf 118759605059732) (lf 94563771777068) (lf 118759605059732) (lf 118759605059732)) (node (lf 175926223028272) (lf 855766400827375638) (lf 175926223028272) (lf 175926223028272)) (lf 2089199) (lf 100064618266635)) (node (node (lf 6644097059) (lf 8053768244) (lf 6644097059) (lf 6644097059)) (node (lf 12175256455500754599946) (lf 1103496271203270726) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1810621) (lf 954863185621057590)))) (node (node (node (node (lf 155659) (lf 119855827861562) (lf 155659) (lf 155659)) (node (lf 11544076450) (lf 123157516910646) (lf 11544076450) (lf 11544076450)) (node (lf 13893198023) (lf 6493929528659879837704) (lf 13893198023) (lf 13893198023)) (lf 3285391)) (node (node (lf 1269899) (lf 139647305891940) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 14227783764) (lf 12819243183) (lf 12819243183)) (node (lf 1843417) (lf 855765297221861396) (lf 1843417) (lf 1843417)) (lf 3375413)) (node (node (lf 10403111059) (lf 3892740136) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 1103466580228128776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12986944728738600517664) (lf 8191327236412815376420) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490145)) (node (node (lf 18143888187405) (lf 11543543852) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 134704670638112) (lf 15235326147) (lf 15235326147)) (lf 811059) (lf 1144000076319801372))) (node (node (node (lf 1335435) (lf 14228217940) (lf 1335435) (lf 1335435)) (node (lf 100066766635142) (lf 1144014369366769718) (lf 100066766635142) (lf 100066766635142)) (node (lf 1712273) (lf 7674593206973476683784) (lf 1712273) (lf 1712273)) (lf 3244301)) (node (node (lf 253963) (lf 774704904525938716) (lf 253963) (lf 253963)) (node (lf 106114751783085) (lf 15033204832) (lf 106114751783085) (lf 106114751783085)) (node (lf 1810525) (lf 8191102048734865047574) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 14295474325) (lf 1008911876090232872) (lf 14295474325) (lf 14295474325)) (node (lf 35738356244527) (lf 1103466580496564236) (lf 35738356244527) (lf 35738356244527)) (node (lf 59930162520133) (lf 8191327237512327004198) (lf 59930162520133) (lf 59930162520133)) (lf 3424627)) (node (node (lf 2080595991) (lf 981884780365135924) (lf 2080595991) (lf 2080595991)) (node (lf 56630687883331) (lf 1103478676869480486) (lf 56630687883331) (lf 56630687883331)) (lf 958517) (lf 11543863340))) (node (node (node (lf 10000343173) (lf 116554004594695) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 119852807929914) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 6051198665889813790732) (lf 51132995510293) (lf 51132995510293)) (lf 3277079)) (node (node (lf 1695879) (lf 85769960505372) (lf 1695879) (lf 1695879)) (node (lf 3959840803) (lf 116555078467668) (lf 3959840803) (lf 3959840803)) (node (lf 53332690034767) (lf 828755800259641370) (lf 53332690034767) (lf 53332690034767)) (lf 3162443)) (node (node (lf 10134659209) (lf 119853479051304) (lf 10134659209) (lf 10134659209)) (node (lf 140200686117039) (lf 1103486372243030036) (lf 140200686117039) (lf 140200686117039)) (lf 15973761194) (lf 3441021)) (node (node (lf 53328528777233) (lf 819252) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564335813) (lf 134702926594110) (lf 14564335813) (lf 14564335813)) (lf 1693419988264583256) (lf 5771788299))) (node (node (node (lf 1368199) (lf 9328951382) (lf 1368199) (lf 1368199)) (node (lf 846773498580123788) (lf 12885884992) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232641470487) (lf 6272586616372495335436) (lf 52232641470487) (lf 52232641470487)) (lf 3227943)) (node (node (lf 9731940489) (lf 1008892085149630492) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 119853613351002) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202699612319) (lf 999917870841004064) (lf 140202699612319) (lf 140202699612319)) (lf 3424599)) (node (node (lf 1269787) (lf 94566053478444) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 1103500666028621846) (lf 106115691421873) (lf 106115691421873)) (lf 17114718383) (lf 85771235426332)) (node (node (lf 12013838499) (lf 123152148201524) (lf 12013838499) (lf 12013838499)) (node (lf 981897982089117834) (lf 1103500669518282826) (lf 981897982089117834) (lf 981897982089117834)) (lf 14093884496544902529118) (lf 981884783385329718)))) (node (node (node (node (lf 548883) (lf 9060532282) (lf 548883) (lf 548883)) (node (lf 11544076420) (lf 139650191573046) (lf 11544076420) (lf 11544076420)) (node (lf 16040714439) (lf 738665108095631368) (lf 16040714439) (lf 16040714439)) (lf 3449251)) (node (node (lf 9887580933094851559428) (lf 774704900767809564) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16040452267) (lf 14228062292) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357961290) (lf 6494001592850987663380) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3506485)) (node (node (lf 14161240211) (lf 119852807651368) (lf 14161240211) (lf 14161240211)) (node (lf 12886417590) (lf 1103475376321282056) (lf 12886417590) (lf 12886417590)) (node (lf 123710025179345) (lf 7969786164642314584102) (lf 123710025179345) (lf 123710025179345)) (lf 3424613)) (node (node (lf 121506572181645) (lf 954857685714108460) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 1103475378200330276) (lf 14161633475) (lf 14161633475)) (lf 2007267) (lf 9060171816))) (node (node (node (lf 7158066364012550996100) (lf 14630871130) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 105561169854522) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107603027) (lf 828759097586614280) (lf 6107603027) (lf 6107603027)) (lf 3162383)) (node (node (lf 647215) (lf 981870486713958428) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 983140) (lf 12953460909) (lf 12953460909)) (node (lf 6510321749) (lf 999900282413105174) (lf 6510321749) (lf 6510321749)) (lf 3522881)) (node (node (lf 1237015) (lf 704552) (lf 1237015) (lf 1237015)) (node (lf 69823350956079) (lf 1103489670241091596) (lf 69823350956079) (lf 69823350956079)) (node (lf 13134604257418382426180) (lf 999907981276201030) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375481)) (node (node (lf 6375596055) (lf 116553870164020) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 1103490771497566246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121147495) (lf 94567060504620))) (node (node (node (lf 13221601413) (lf 981901276059746388) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 1008926169741606970) (lf 59926403964965) (lf 59926403964965)) (node (lf 117112149942421) (lf 828743704692031500) (lf 117112149942421) (lf 117112149942421)) (lf 3195163)) (node (node (lf 7600842271574581133446) (lf 10469687324) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 100067571941522) (lf 119853479051350) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332690001951) (lf 765702099425329184) (lf 53332690001951) (lf 53332690001951)) (lf 3178833)) (node (node (lf 14563860617) (lf 8053882920) (lf 14563860617) (lf 14563860617)) (node (lf 864796144030826654) (lf 1103500665894404116) (lf 864796144030826654) (lf 864796144030826654)) (lf 7315693613) (lf 3359103)) (node (node (lf 10625756950164884652048) (lf 116554004594740) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14564237449) (lf 134704134553680) (lf 14564237449) (lf 14564237449)) (lf 1007675) (lf 9060532276))) (node (node (node (lf 1188959098322862084) (lf 139646433148939) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719403) (lf 8265096213702441074752) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151126) (lf 765688905285763084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3457321)) (node (node (lf 14026940553) (lf 1144000075715772444) (lf 14026940553) (lf 14026940553)) (node (lf 135802505339063) (lf 123152148234336) (lf 135802505339063) (lf 135802505339063)) (node (lf 9371954918371161129118) (lf 7674593222366639472676) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3277145)) (node (node (lf 85232590831888008332066826) (lf 11543199788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115624304824) (lf 1103472078994309146) (lf 106115624304824) (lf 106115624304824)) (lf 1958065) (lf 819740903148535836)) (node (node (lf 15235080355) (lf 139646433427508) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 1103512765085892696) (lf 6376005711) (lf 6376005711)) (lf 140204310388927) (lf 100064887078966)))) (node (node (node (node (lf 1138821) (lf 12886007872) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 100062269718582) (lf 56628540153895) (lf 56628540153895)) (node (lf 184723389923344) (lf 6272631650169745866760) (lf 184723389923344) (lf 184723389923344)) (lf 3178761)) (node (node (lf 6346382602072256233604) (lf 10469310492) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 819286) (lf 1450033) (lf 1450033)) (node (lf 122610245066955) (lf 8191246162823429537812) (lf 122610245066955) (lf 122610245066955)) (lf 3522871)) (node (node (lf 46732801122323) (lf 12214255656) (lf 46732801122323) (lf 46732801122323)) (node (lf 11585104751532957843482) (lf 1103489669972656136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709958062288) (lf 909828290939273254) (lf 123709958062288) (lf 123709958062288)) (lf 3539303)) (node (node (lf 990895282651873420) (lf 981879283478380588) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55531042021443) (lf 1103486373316771876) (lf 55531042021443) (lf 55531042021443)) (lf 2023635) (lf 5771689995))) (node (node (node (lf 4630585349) (lf 835595) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732491784) (lf 15033172026) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14295916739) (lf 7674701293364533772296) (lf 14295916739) (lf 14295916739)) (lf 3293455)) (node (node (lf 1302673) (lf 819740900799725596) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 1008922871206690900) (lf 1466419) (lf 1466419)) (node (lf 14832853205) (lf 765696601867157530) (lf 14832853205) (lf 14832853205)) (lf 3227973)) (node (node (lf 10256777031044682629126) (lf 983080) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 69823216672799) (lf 1103500665357533196) (lf 69823216672799) (lf 69823216672799)) (node (lf 56631493189671) (lf 8191327257303536304202) (lf 56631493189671) (lf 56631493189671)) (lf 3473785)) (node (node (lf 14966579355) (lf 12885426228) (lf 14966579355) (lf 14966579355)) (node (lf 1630405) (lf 134702523826218) (lf 1630405) (lf 1630405)) (lf 8523800631) (lf 9060171828))) (node (node (node (lf 7231862348606289805445) (lf 116557293224020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318390292645) (lf 139646433263674) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406036) (lf 7453151215494289850380) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326235)) (node (node (lf 3288473613) (lf 10469818396) (lf 3288473613) (lf 3288473613)) (node (lf 1387172460461588500) (lf 123153356161110) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 105785658228184424395685918) (lf 101166210138144) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293521)) (node (node (lf 14564139157) (lf 94561892728876) (lf 14564139157) (lf 14564139157)) (node (lf 9371810785588483047582) (lf 1103473178237517846) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1648378493358686254) (lf 3506559)) (node (node (lf 2617548835) (lf 116556286296116) (lf 2617548835) (lf 2617548835)) (node (lf 1777801) (lf 1103500668712976446) (lf 1777801) (lf 1777801)) (lf 893021) (lf 100064618299446))) (node (node (node (lf 9731907717) (lf 1144034161180262490) (lf 9731907717) (lf 9731907717)) (node (lf 3154468903) (lf 105559827857472) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 7010501415318493364236) (lf 66526426882133) (lf 66526426882133)) (lf 3260715)) (node (node (lf 1543675923) (lf 11543085096) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 1144037459111116896) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690051161) (lf 828759099465662500) (lf 53332690051161) (lf 53332690051161)) (lf 3440987)) (node (node (lf 711654513434574986) (lf 1144008871808286764) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 134701180551200) (lf 1597507) (lf 1597507)) (lf 1007735) (lf 954848891969896476)) (node (node (lf 29139809902627) (lf 100063611666486) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731147) (lf 6051162634893771505672) (lf 7449731147) (lf 7449731147)) (lf 140204243271870) (lf 105562176487482))))) (node (node (node (node (node (lf 155653) (lf 116557292929082) (lf 155653) (lf 155653)) (node (lf 29140078338053) (lf 116560447045686) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027448519) (lf 6493920521460625080328) (lf 14027448519) (lf 14027448519)) (lf 3195139)) (node (node (lf 352267) (lf 9060532324) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 1008911877701107776) (lf 7449600047) (lf 7449600047)) (node (lf 15101272277) (lf 6272586620770541846548) (lf 15101272277) (lf 15101272277)) (lf 3244337)) (node (node (lf 10403094675) (lf 94566053412904) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1103463281693196296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555735073) (lf 936849888569327652) (lf 53332555735073) (lf 53332555735073)) (lf 3375457)) (node (node (lf 18143888236565) (lf 11543429164) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 134703328296992) (lf 13356277955) (lf 13356277955)) (lf 1007699) (lf 85768618082311))) (node (node (node (lf 1335431) (lf 105562176946240) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1008906378800791606) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101206735) (lf 7969732104954111623176) (lf 15101206735) (lf 15101206735)) (lf 3326217)) (node (node (lf 253969) (lf 85768752398364) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 14630551642) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 999920078253867162) (lf 828752501456273430) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244351)) (node (node (lf 10537312403) (lf 8053538856) (lf 10537312403) (lf 10537312403)) (node (lf 105565801250972) (lf 1103512759717183496) (lf 105565801250972) (lf 105565801250972)) (node (lf 6913024035) (lf 8191210143922015158310) (lf 6913024035) (lf 6913024035)) (lf 3482023)) (node (node (lf 2214846487) (lf 1144008871808794668) (lf 2214846487) (lf 2214846487)) (node (lf 14295801989) (lf 1103500666968145956) (lf 14295801989) (lf 14295801989)) (lf 991349) (lf 9328967720))) (node (node (node (lf 4630683653) (lf 17046683655) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 116554004594746) (lf 11745468587) (lf 11745468587)) (node (lf 1744981) (lf 5534689831825006821388) (lf 1744981) (lf 1744981)) (lf 3162391)) (node (node (lf 1695883) (lf 1008892084880883740) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 981901275053113428) (lf 3959873587) (lf 3959873587)) (node (lf 1008927827197329564) (lf 828753601236353050) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3260743)) (node (node (lf 12282159251) (lf 123151745466408) (lf 12282159251) (lf 12282159251)) (node (lf 106115691372719) (lf 1103472078591655956) (lf 106115691372719) (lf 106115691372719)) (lf 16040878251) (lf 3375485)) (node (node (lf 53328528793629) (lf 704564) (lf 53328528793629) (lf 53328528793629)) (node (lf 1777863) (lf 1103496269726875696) (lf 1777863) (lf 1777863)) (lf 17047675062) (lf 1138740))) (node (node (node (lf 581639) (lf 123154362794070) (lf 581639) (lf 581639)) (node (lf 103915728511141) (lf 123158187999296) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232775720983) (lf 5682272791614206427148) (lf 52232775720983) (lf 52232775720983)) (lf 3326241)) (node (node (lf 3288604689) (lf 1008892084881113116) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 139646433427542) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862863) (lf 122058139484192) (lf 140202833862863) (lf 140202833862863)) (lf 3539285)) (node (node (lf 972878684649324680) (lf 981879282806980652) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 175926223028256) (lf 1103489670912180246) (lf 175926223028256) (lf 175926223028256)) (lf 1958095) (lf 9060171787)) (node (node (lf 3422904355) (lf 119853479051316) (lf 3422904355) (lf 3422904355)) (node (lf 13893198019) (lf 1103500669249847366) (lf 13893198019) (lf 13893198019)) (lf 16376365244) (lf 954863185889493046)))) (node (node (node (node (lf 286731) (lf 119856096297018) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 12214632502) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972619) (lf 7674521149379438624776) (lf 14966972619) (lf 14966972619)) (lf 3318163)) (node (node (lf 1400971) (lf 9060679782) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 119860995244116) (lf 16040468655) (lf 16040468655)) (node (lf 1794139) (lf 999880487445200916) (lf 1794139) (lf 1794139)) (lf 3391797)) (node (node (lf 12013723795) (lf 105557411659816) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 134699301470216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12986944728738332016672) (lf 828755801064947750) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3514795)) (node (node (lf 51129505521685) (lf 11543560236) (lf 51129505521685) (lf 51129505521685)) (node (lf 13624729795) (lf 118755510911008) (lf 13624729795) (lf 13624729795)) (lf 679987) (lf 94567060045864))) (node (node (node (lf 1335443) (lf 1106006) (lf 1335443) (lf 1335443)) (node (lf 100067236438150) (lf 1144014369366933558) (lf 100067236438150) (lf 100067236438150)) (node (lf 15101206673) (lf 7969741112153366380552) (lf 15101206673) (lf 15101206673)) (lf 3260685)) (node (node (lf 385035) (lf 774704905868115996) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 15033221216) (lf 11879702701) (lf 11879702701)) (node (lf 6510321755) (lf 855785094336987158) (lf 6510321755) (lf 6510321755)) (lf 3375425)) (node (node (lf 14295408773) (lf 105559827677224) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244511) (lf 134699569905676) (lf 35738356244511) (lf 35738356244511)) (node (lf 59930162520101) (lf 999900284157935664) (lf 59930162520101) (lf 59930162520101)) (lf 3506547)) (node (node (lf 4228112411) (lf 100062269456436) (lf 4228112411) (lf 4228112411)) (node (lf 56630687948871) (lf 101166210785318) (lf 56630687948871) (lf 56630687948871)) (lf 2007253) (lf 954857688062918700))) (node (node (node (lf 11074084997) (lf 116557292945492) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 6711590970) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632900) (lf 6124985642184786214924) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293463)) (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (node (lf 3959840787) (lf 116556286427220) (lf 3959840787) (lf 3959840787)) (node (lf 69825498701915) (lf 8191210137324945391642) (lf 69825498701915) (lf 69825498701915)) (lf 3195211)) (node (node (lf 12416376981) (lf 119854821228584) (lf 12416376981) (lf 12416376981)) (node (lf 140200686117023) (lf 1103489670777962516) (lf 140200686117023) (lf 140200686117023)) (lf 15973564586) (lf 3473789)) (node (node (lf 53330676293661) (lf 835636) (lf 53330676293661) (lf 53330676293661)) (node (lf 1712325) (lf 134703329247300) (lf 1712325) (lf 1712325)) (lf 206716307144792) (lf 119855827861556))) (node (node (node (lf 1630343) (lf 9060532310) (lf 1630343) (lf 1630343)) (node (lf 846771849111306380) (lf 139650862661696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 47834326425623) (lf 6493947545257412608012) (lf 47834326425623) (lf 47834326425623)) (lf 3260711)) (node (node (lf 11879456909) (lf 9371954881531346681884) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 119854821310554) (lf 101717107957911) (lf 101717107957911)) (node (lf 1144037465621479630) (lf 6272640672762163413028) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3490135)) (node (node (lf 50031738724379) (lf 1144008871808237612) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 1103503964563554326) (lf 106115691389105) (lf 106115691389105)) (lf 17114718415) (lf 774704906874748956)) (node (node (lf 15235063971) (lf 123153356161076) (lf 15235063971) (lf 15235063971)) (node (lf 1695823) (lf 1103500669920936016) (lf 1695823) (lf 1695823)) (lf 14093884496544902529086) (lf 981884783653765174)))) (node (node (node (node (lf 548899) (lf 9060679738) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 954863182332723254) (lf 30239321546787) (lf 30239321546787)) (node (lf 16040845519) (lf 747672307484590088) (lf 16040845519) (lf 16040845519)) (lf 3514795)) (node (node (lf 9887652990688889487364) (lf 85765396955164) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226791) (lf 139652204838996) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357961242) (lf 828753600833699860) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522869)) (node (node (lf 7748434236364146507923) (lf 123151745187880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 1103478674856214536) (lf 34638576050203) (lf 34638576050203)) (node (lf 1013431976714764496) (lf 855785095410728998) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457381)) (node (node (lf 846763051944411276) (lf 954857687056285740) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 1103478676735262756) (lf 15235375299) (lf 15235375299)) (lf 2007251) (lf 1105960))) (node (node (node (lf 872488965) (lf 15033491552) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 14227767354) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107619411) (lf 7674638242969750470664) (lf 6107619411) (lf 6107619411)) (lf 3211535)) (node (node (lf 81605370723245044590002182) (lf 85768618278940) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 17046683748) (lf 11879686289) (lf 11879686289)) (node (lf 6510321693) (lf 8191210135125922136086) (lf 6510321693) (lf 6510321693)) (lf 3547567)) (node (node (lf 47832446984211) (lf 14630469672) (lf 47832446984211) (lf 47832446984211)) (node (lf 69823350956063) (lf 1103490769752735756) (lf 69823350956063) (lf 69823350956063)) (node (lf 13134604257418382426148) (lf 999917876880851032) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408249)) (node (node (lf 6375858207) (lf 119852807700532) (lf 6375858207) (lf 6375858207)) (node (lf 113263053914246) (lf 1103496269055787046) (lf 113263053914246) (lf 113263053914246)) (lf 8121147479) (lf 94567060521004))) (node (node (node (lf 11074183301) (lf 1008922873824018516) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 119853479051322) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510599237781) (lf 7010429357724455305228) (lf 121510599237781) (lf 121510599237781)) (lf 3244315)) (node (node (lf 1187857) (lf 119857237147676) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703204) (lf 119853613269078) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825364451415) (lf 792723697592205344) (lf 69825364451415) (lf 69825364451415)) (lf 3211601)) (node (node (lf 14564139159) (lf 139646433263656) (lf 14564139159) (lf 14564139159)) (node (lf 1144019871287656622) (lf 1103503964429336596) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1957999) (lf 3383707)) (node (node (lf 87046201075363972919820304) (lf 1008922871206674484) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613961) (lf 134704671424600) (lf 1613961) (lf 1613961)) (lf 1007725) (lf 9060679732))) (node (node (node (lf 9740061023700435124228) (lf 119855827943514) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 954868682172563520) (lf 3288719399) (lf 3288719399)) (node (lf 103367511405016791359471638) (lf 855760899175350284) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162411)) (node (node (lf 14027202705) (lf 819749693805658152) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 123153356193888) (lf 101717107859607) (lf 101717107859607)) (node (lf 1144037465621381278) (lf 7969741127546529169444) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3342681)) (node (node (lf 85232590957989897410068490) (lf 954857684640153644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624304816) (lf 134702523695130) (lf 106115624304816) (lf 106115624304816)) (lf 16040730801) (lf 819740903416971292)) (node (node (lf 12013887651) (lf 12214288438) (lf 12013887651) (lf 12013887651)) (node (lf 7449747535) (lf 5460866824533992112136) (lf 7449747535) (lf 7449747535)) (lf 140204310257855) (lf 100064618659894)))) (node (node (node (node (lf 1204357) (lf 954868683179196480) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 100062403936310) (lf 56628540137507) (lf 56628540137507)) (node (lf 1513262256791076880) (lf 6493992579054663139336) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 3211529)) (node (node (lf 702640716170477700) (lf 954848888546983964) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737416622121) (lf 835670) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610245066907) (lf 828747003898052630) (lf 122610245066907) (lf 122610245066907)) (lf 3359035)) (node (node (lf 46732801187861) (lf 100062269456424) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 1103490769484300296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709823844560) (lf 936849888703545382) (lf 123709823844560) (lf 123709823844560)) (lf 3260783)) (node (node (lf 8117414155484147122316) (lf 1008900881242652716) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042021381) (lf 1103489671851704356) (lf 55531042021381) (lf 55531042021381)) (lf 2023603) (lf 119855827861544))) (node (node (node (lf 1409392645) (lf 1138790) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 819258) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 8191210127429340741640) (lf 14295916691) (lf 14295916691)) (lf 3326223)) (node (node (lf 1433745) (lf 819740902141902876) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 116554944135252) (lf 3691421747) (lf 3691421747)) (node (lf 14832853149) (lf 855768595756744730) (lf 14832853149) (lf 14832853149)) (lf 3342661)) (node (node (lf 10256777044238822162438) (lf 17046683688) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 96111964126363120197550110) (lf 1103503963892465676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 61029808136231) (lf 3506553)) (node (node (lf 12819095703) (lf 981890277923356724) (lf 12819095703) (lf 12819095703)) (node (lf 13356277897) (lf 1103500667370799146) (lf 13356277897) (lf 13356277897)) (lf 7986798679) (lf 105562176487476))) (node (node (node (lf 1105927) (lf 116557561659476) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 139646433427514) (lf 103915728511147) (lf 103915728511147)) (node (lf 9002984002601856041108) (lf 7674512144379207122956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178785)) (node (node (lf 5435957261) (lf 10469965852) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 6845923414) (lf 1499191) (lf 1499191)) (node (lf 105785658223678075989245982) (lf 891803990382395424) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342673)) (node (node (lf 14564139145) (lf 864785690750517292) (lf 14564139145) (lf 14564139145)) (node (lf 1144019320927797406) (lf 747680009770287126) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1648386740299874350) (lf 3539327)) (node (node (lf 2885984291) (lf 123151745466420) (lf 2885984291) (lf 2885984291)) (node (lf 972891882010476680) (lf 1103503967247908926) (lf 972891882010476680) (lf 972891882010476680)) (lf 1711434936395595868) (lf 864791193073483830))) (node (node (node (lf 1122437) (lf 1144034161448697946) (lf 1122437) (lf 1122437)) (node (lf 4228243499) (lf 105559962075200) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769431) (lf 828753600296828940) (lf 66526963769431) (lf 66526963769431)) (lf 3309867)) (node (node (lf 1812111379) (lf 954857684640038952) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 8053899364) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690051105) (lf 7010555471708161441828) (lf 53332690051105) (lf 53332690051105)) (lf 3539291)) (node (node (lf 8043492070650799079562) (lf 105564659515436) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 91267719807008) (lf 4765294659) (lf 4765294659)) (lf 974947) (lf 954848892238331932)) (node (node (lf 55528894275619) (lf 105565330604086) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989319) (lf 6272523563778688778248) (lf 6375989319) (lf 6375989319)) (lf 140204243140798) (lf 475143))))) (node (node (node (node (node (lf 286725) (lf 9060401210) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 12214517814) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966989007) (lf 828743704423596040) (lf 14966989007) (lf 14966989007)) (lf 3227907)) (node (node (lf 614411) (lf 9060679780) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 1144019866924908608) (lf 11879702699) (lf 11879702699)) (node (lf 15101272277) (lf 7010456383720266088468) (lf 15101272277) (lf 15101272277)) (lf 3309873)) (node (node (lf 12013707411) (lf 1144008871808172072) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1103464381204840456) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287299617) (lf 999900283352629284) (lf 53332287299617) (lf 53332287299617)) (lf 3408225)) (node (node (lf 18143888236557) (lf 119858310889516) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 134703462531104) (lf 13624713411) (lf 13624713411)) (lf 1007667) (lf 85770967646236))) (node (node (node (lf 1597575) (lf 1144019867529101376) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 1008906380142968886) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1843409) (lf 828753600028393480) (lf 1843409) (lf 1843409)) (lf 3178765)) (node (node (lf 385041) (lf 85769960357916) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 14630715482) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 999920078253801626) (lf 828753600967917590) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277119)) (node (node (lf 14295408787) (lf 12885426216) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 1103463281961631756) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 7969885243834116915238) (lf 1859779) (lf 1859779)) (lf 3359091)) (node (node (lf 4228128799) (lf 12214255668) (lf 4228128799) (lf 4228128799)) (node (lf 116561454579844) (lf 1103503965503078436) (lf 116561454579844) (lf 116561454579844)) (lf 958565) (lf 9060679720))) (node (node (node (lf 4630814725) (lf 17046757502) (lf 4630814725) (lf 4630814725)) (node (lf 11611234467) (lf 116554944118842) (lf 11611234467) (lf 11611234467)) (node (lf 51132995624981) (lf 5682263784414951669772) (lf 51132995624981) (lf 51132995624981)) (lf 3211543)) (node (node (lf 1302663) (lf 85768618328092) (lf 1302663) (lf 1302663)) (node (lf 3691405347) (lf 1008922871475208276) (lf 3691405347) (lf 3691405347)) (node (lf 1826911) (lf 8191102050933888303130) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 12282224791) (lf 6845808680) (lf 12282224791) (lf 12282224791)) (node (lf 106115691372703) (lf 1103473178103300116) (lf 106115691372703) (lf 106115691372703)) (lf 16040681643) (lf 3391869)) (node (node (lf 53330676293663) (lf 14630469684) (lf 53330676293663) (lf 53330676293663)) (node (lf 14564253833) (lf 1103500667773452336) (lf 14564253833) (lf 14564253833)) (lf 1693419988264583256) (lf 116557292929076))) (node (node (node (lf 1122439) (lf 9060515926) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 12885721152) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 6051225687487578062860) (lf 48934106488855) (lf 48934106488855)) (lf 3162407)) (node (node (lf 5436088337) (lf 85768618557468) (lf 5436088337) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 1008926170010091610) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140202833862815) (lf 972886377069330464) (lf 140202833862815) (lf 140202833862815)) (lf 3359063)) (node (node (lf 118759605059720) (lf 1008900880973856812) (lf 118759605059720) (lf 118759605059720)) (node (lf 175926222913568) (lf 1103490770423824406) (lf 175926222913568) (lf 175926222913568)) (lf 1958063) (lf 9060679691)) (node (node (lf 11208532131) (lf 119854821228596) (lf 11208532131) (lf 11208532131)) (node (lf 14698537163) (lf 1103503967784779846) (lf 14698537163) (lf 14698537163)) (lf 2089087) (lf 100064618528822)))) (node (node (node (node (lf 548875) (lf 123154362794042) (lf 548875) (lf 548875)) (node (lf 11074289796) (lf 12214648886) (lf 11074289796) (lf 11074289796)) (node (lf 16040714443) (lf 8191029983444245594120) (lf 16040714443) (lf 16040714443)) (lf 3326211)) (node (node (lf 1663115) (lf 139647037456486) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 123159530176596) (lf 11745452199) (lf 11745452199)) (node (lf 52232909905947) (lf 6125057704176870785044) (lf 52232909905947) (lf 52232909905947)) (lf 3424565)) (node (node (lf 14161207443) (lf 426024) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1103472077786349576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944727638820388896) (lf 828759099599880230) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3539297)) (node (node (lf 86322065875085) (lf 11543707692) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 134705073340448) (lf 14161600707) (lf 14161600707)) (lf 111830139851395718072385586) (lf 9060122664))) (node (node (node (lf 1597587) (lf 1138774) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 12885426234) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728595) (lf 8191102041038283653128) (lf 1728595) (lf 1728595)) (lf 3293453)) (node (node (lf 385055) (lf 10469408796) (lf 385055) (lf 385055)) (node (lf 12953460911) (lf 15033368672) (lf 12953460911) (lf 12953460911)) (node (lf 6241869909) (lf 891813891356016662) (lf 6241869909) (lf 6241869909)) (lf 3408193)) (node (node (lf 117108525670533) (lf 105561169854504) (lf 117108525670533) (lf 117108525670533)) (node (lf 69823350956091) (lf 1103472078054785036) (lf 69823350956091) (lf 69823350956091)) (node (lf 55531981545509) (lf 8191327243009885143088) (lf 55531981545509) (lf 55531981545509)) (lf 3539315)) (node (node (lf 6375596059) (lf 100063611633716) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 134702523793446) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2023543) (lf 981879282806915079))) (node (node (node (lf 10000375941) (lf 116554004594699) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 6845808698) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632852) (lf 6272559594774731063308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326231)) (node (node (lf 1695903) (lf 864776897073512476) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 1144030862041186388) (lf 12282388643) (lf 12282388643)) (node (lf 53332690001999) (lf 8191327230915257237530) (lf 53332690001999) (lf 53332690001999)) (lf 3244363)) (node (node (lf 14563860629) (lf 123152013983784) (lf 14563860629) (lf 14563860629)) (node (lf 140200551833775) (lf 1103490770289606676) (lf 140200551833775) (lf 140200551833775)) (lf 15168258218) (lf 3506557)) (node (node (lf 53330676293649) (lf 983092) (lf 53330676293649) (lf 53330676293649)) (node (lf 14027366537) (lf 134703463465030) (lf 14027366537) (lf 14027366537)) (lf 1040507) (lf 119856096297012))) (node (node (node (lf 1122313) (lf 9060679766) (lf 1122313) (lf 1122313)) (node (lf 846773498580074636) (lf 954868679890862144) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232641372183) (lf 828747003226963980) (lf 52232641372183) (lf 52232641372183)) (lf 3309863)) (node (node (lf 14026940557) (lf 85768752889884) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 1144034160576069722) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926708908190) (lf 828753601907441700) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178841)) (node (node (lf 50031738740763) (lf 100067101294636) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115557171377) (lf 1103512760656707606) (lf 106115557171377) (lf 106115557171377)) (lf 17114718383) (lf 85770967089180)) (node (node (lf 11476983971) (lf 8053882932) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 1103503968455868496) (lf 5436465227) (lf 5436465227)) (lf 14093884496544902398014) (lf 1008906381418037302)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456442) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 954863183272247350) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 792708304429383688) (lf 1712209) (lf 1712209)) (lf 3547567)) (node (node (lf 95118293082253) (lf 819740897712603164) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 14630469718) (lf 16040452263) (lf 16040452263)) (node (lf 104576584816600607743361050) (lf 7305658332095684329492) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3359031)) (node (node (lf 1220629) (lf 8053489704) (lf 1220629) (lf 1220629)) (node (lf 11585104751532957909034) (lf 134702523547656) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123709958095064) (lf 882806693175001126) (lf 123709958095064) (lf 123709958095064)) (lf 3539301)) (node (node (lf 990878240020267148) (lf 94564711579692) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 134702523777060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2007219) (lf 116557292929064))) (node (node (node (lf 1409359877) (lf 15033524320) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 704570) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839151123) (lf 7969786148149640167432) (lf 5839151123) (lf 5839151123)) (lf 3244303)) (node (node (lf 1187979) (lf 85768752496668) (lf 1187979) (lf 1187979)) (node (lf 12953460881) (lf 983142) (lf 12953460881) (lf 12953460881)) (node (lf 6241820701) (lf 8191246163922941165590) (lf 6241820701) (lf 6241820701)) (lf 3178821)) (node (node (lf 47832447049751) (lf 15033172008) (lf 47832447049751) (lf 47832447049751)) (node (lf 69823216705591) (lf 1103492968776024076) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134604253569890156580) (lf 8191246185913173721150) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424633)) (node (node (lf 10671579287) (lf 6711361588) (lf 10671579287) (lf 10671579287)) (node (lf 14027382981) (lf 1103500667102363686) (lf 14027382981) (lf 14027382981)) (lf 8121147447) (lf 1144008872412823596))) (node (node (node (lf 13221666949) (lf 116557293060180) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 123152013983802) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330671253) (lf 7231790286609372577804) (lf 121510330671253) (lf 121510330671253)) (lf 3277083)) (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703188) (lf 119854821228630) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 105784551419033653416149022) (lf 101166075904032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244369)) (node (node (lf 12416360585) (lf 139646433427496) (lf 12416360585) (lf 12416360585)) (node (lf 1144019871287656606) (lf 134700240994326) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 69826438291535) (lf 3408255)) (node (node (lf 10625756967207516225552) (lf 116554944118836) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1777873) (lf 134705074077790) (lf 1777873) (lf 1777873)) (lf 1007709) (lf 9329115188))) (node (node (node (lf 1188972292462395396) (lf 119855827959898) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4228259887) (lf 981890277923536960) (lf 4228259887) (lf 4228259887)) (node (lf 1777753) (lf 6272631652368769122316) (lf 1777753) (lf 1777753)) (lf 3195179)) (node (node (lf 936845489248239752) (lf 94561892663336) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135802102669479) (lf 1144037459110953056) (lf 135802102669479) (lf 135802102669479)) (node (lf 1144036915530023070) (lf 6494019616045590200356) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3359067)) (node (node (lf 120407194837147) (lf 981879282807029804) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115624272048) (lf 1103486372645683226) (lf 106115624272048) (lf 106115624272048)) (lf 1712305) (lf 10470088732)) (node (node (lf 15235113123) (lf 1008906378532044854) (lf 15235113123) (lf 15235113123)) (node (lf 5302214727) (lf 5682227753418909384712) (lf 5302214727) (lf 5302214727)) (lf 140203773386943) (lf 100064618807350)))) (node (node (node (node (lf 1335429) (lf 105562176667712) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 100063611895862) (lf 56628540203047) (lf 56628540203047)) (node (lf 184724396580880) (lf 828752500516749320) (lf 184724396580880) (lf 184724396580880)) (lf 3227913)) (node (node (lf 774698310208405636) (lf 85767678656540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605737) (lf 983126) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245001371) (lf 972859988789952534) (lf 122610245001371) (lf 122610245001371)) (lf 3391803)) (node (node (lf 46732801122309) (lf 475176) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953559213) (lf 1103496267042521096) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 972878685722574886) (lf 1859683) (lf 1859683)) (lf 3285391)) (node (node (lf 990895282651824268) (lf 1008900882584829996) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1459212463387459588) (lf 1103490771363348516) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1859795) (lf 119856096297000))) (node (node (node (lf 2483134469) (lf 1106040) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 835642) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569923) (lf 8191246156226359771144) (lf 14698569923) (lf 14698569923)) (lf 3178773)) (node (node (lf 1695889) (lf 864776894657544220) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 116556286312532) (lf 3959857203) (lf 3959857203)) (node (lf 15101305045) (lf 6272631660065350516762) (lf 15101305045) (lf 15101305045)) (lf 3162439)) (node (node (lf 10256777044239291965446) (lf 116554004594728) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 96114251527134608856891422) (lf 1103512759985618956) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 13208400242012121219110) (lf 3539321)) (node (node (lf 14966579351) (lf 105559827677236) (lf 14966579351) (lf 14966579351)) (node (lf 14564335815) (lf 1103512761998884906) (lf 14564335815) (lf 14564335815)) (lf 7986798647) (lf 425991))) (node (node (node (lf 73735) (lf 1144030862645379156) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 116561118134336) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 7969660049559096819724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211553)) (node (node (lf 2214731785) (lf 139648446742556) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 8053882966) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 936839987327189024) (lf 123710025195727) (lf 123710025195727)) (lf 3391829)) (node (node (lf 101165137297544) (lf 11543150636) (lf 101165137297544) (lf 101165137297544)) (node (lf 1581121) (lf 1103478675795738646) (lf 1581121) (lf 1581121)) (lf 13503584176538181550126) (lf 9060024331)) (node (node (lf 2886000675) (lf 6711590964) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1103496271069052996) (lf 1663051) (lf 1663051)) (lf 2007261) (lf 12214919222))) (node (node (node (lf 1187977) (lf 123152013983751) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 981890278594658368) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769429) (lf 828755799320117260) (lf 66526963769429) (lf 66526963769429)) (lf 3326251)) (node (node (lf 1812127763) (lf 94563771711528) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 134701181263908) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018385) (lf 7674638258362913259556) (lf 53332690018385) (lf 53332690018385)) (lf 3277151)) (node (node (lf 981870491076804746) (lf 8043645201829859950636) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033730115) (lf 134701583253536) (lf 5033730115) (lf 5033730115)) (lf 974931) (lf 85770967367708)) (node (node (lf 29140078370853) (lf 864791189785149494) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 6493884492663606050824) (lf 7449731143) (lf 7449731143)) (lf 140203706269886) (lf 1105978))))))
set_option maxRecDepth 524288 in
private def p27355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9a20cac1970bc60652744c27701ca0d841514e8784620a9270fc1ad00c60b7c70f42a784ee0a9a1dac06d07693a1632486a48cf7158c2ff46578cf6195a354c7010d5119ae33587310d491b4635586d08ca31d0432840db8102036c12b803f01213a0e07d81388c8b19143a08e629d0300bc1d34e7f811606ec7384e7d8a0e106273dc1e71cf30a5c114c06b045139de01883a69ceb079c1074d8f817602fc27b46bf9b1e1afa33bc677048518e62038578816b18e405a461181b21842739c48b0a3939c607a8e6f880e034a736c36103a139ae0428de89cd336f430d460d80be021c3068e4a9c2f385c0eb4e6787020f8a6d2c27b1b49399607a8e5e9cc71b4c20e4e618d821b363a186cc9cbf023414380d28c67017c03ac0b50c661d0430d8075000e38e272ec2b501a5374605a8dd10275396e17f835c9cb301ac14480d29c8b017c7224e57880e13da72ac2df0cdd394e20a84f69ca30b7c6f44e4f806a025231dc0b50c76393638087210abd392e1f7805f07020ec2724c05f0761391e05a8d8f0c65391600480728c7b18f405a4e4380be04ea720c103026138fe2818d569c7b37ac36b4e3b8c6602d271cc21304451ca63a487290b1d38de27c841c9c6b017c119803900e138ce15983749c6337ac3424e2f81be08d413a866e9baf0d841544db18a061072337c05f1bae1c0433782210022001c6d84dd780be188c3268dd68d4f1c7c3534e2d8c9219526dcc017016a36e4302467d8e0219f235dc7310d7538ae0f4826a8d931aac36446358c6a02d26ddc315016a36ec0b84d57816a10746ab86329c5300dc02f80df030a01cc32081209c4f03b415c4e259bda0742113c1e7044d388e02f80d7012201cc710cdeb0c55387e07f8138847f0c5411f4e1d895a10d426484949c37132457b4239847238162d28e04847308e439d4e19865e0d8a34fc7490d3d385e32486608cf71c7c33d4e158dba1aac3184e138cfa1c043174e1181da099c15c4de1811203b41338de09c1f1cdc3584e0d8b9219ce2ee87350e921d1a11cc7250ce608e2705c6911c131c9433946158c2a1b8a703cd6d0a1538162d885c89c071d5c37cc7490df11cde39c87369c0318ec05a4dff86220dca6fec4270a3937ee376870d0eb51b7e3a486de8d5b16ac15f82d68d3b0d8c356869c8bdf16e426885ee9bf30afc16a4df783720d726fac2c5066e0c623a9c7550ea63652320c6410e8618726cdc5a5057e366a336c0630c7219b405a8557044937ce1208677816a36e433b46758e8219d26f8c1df0a7a08926f7c7310cd537b63308deb8e62187a6f4c061016a37440a04de78eaa1a726f2c0cf06b9378e2d582d51b26172204fc089013d1a0e33b8683054918a63a186289b4336841524d518b1e17746a887268c3318642f74de180a2026a6eec08500c6077c6ee82410cd237363a186768ccf018c6ee46118346061c05a80930c661d04313460d8d9202d4308863c8c07199c33786030c1a186c3638dcc8c6f18dc05a4dcd9b9a01d2361c7310d85377e33787010d8d37760ef82229bb70e0423783b29bb303fc3054dd780e2001409c46838e861a0a6eac08f0806034a6e9cdd10169182e30580b48c931cc43244dd18c921cc431b460b8c1618e26e7c0b50c760a9c343c60d0d0d373600483b09b971d043224dc980c200e406f8d9f80e202d46cf861a844f0a5403582ef044d371e38f86569b8b080c56c464b9b7a1972305c60b0c9604e204ec089013936b66d686669b8706ac09c4dc18e82199a6dfc31106f1194e3a186529b7b1d0435f4dbb8ca636e63a186349b6f19740e94db581760ae26d9c64b0e3e19b26d8c13900e236be3228dad8e82186a6d5c65f1b531d0c3204da78c1a19ba109c66f016a183431d420b8416007c1094181811606026d2c1df0441060608581809b470a8c6d0c0b50d02367e3a086329b3b16c42f68d499a92171a6a5c0210062082230cc7530c321d163a285dc8d37022c0c043578b62352a1aac357019a0d5230bc6170d35366e18c869d0c321ccc2e44d7f9afe1a726ccc1f103e6168a30ac6150e79365e08b81609b2b16c46c14d799af21a726c9c7350d1b1d2434646138e6e184c35883629b230a6c1b14d8f8c061b4c20d4d8d882e15e26c5c1eb00651ab630c86ac9b1307a4028820c9b0f16ec2f746978eaa1a5a6c2c1cd06c9360e2e785ee8d1f1a3c1b286130d6136063a98d7f8eaa1a2a6bec2d71ab717746ad868e8e571cac2c746e18e721b8237bc7550ded35ee37b8d798eaa1cca6bbc58f0df61ce439546e78eaa1b9a6bac7390d1d0abe15b82af01a535ce19085e49ae30a441244d6f8b8e14246b6c7370e721c226b5c5bb06620b8a6aac38d1aa935a605d80bf09dd359e2088d65837e13ba6b1c31f0bc90006004800500020fc423383af027635863628d5f8e3e192a6aec1bf09da170c0a447138bba1c4c6adc7390e9507ae0f581ed0b45356620a80d29aaf1d043694d55811e102c1f544f1811e0e1c6aa44ed89e2033c2764d5588060faa6a9c5dd06c61d1c3a486ae9aa31d543a24d4f8b4a172429a87350e231d2438844218842353621480d29a9717242f68d498e66351e3aa87528b9716942db85ca9a8b10ec21e80329a87174c1628329062d35060f7828f045d34fe25685d1099210d42494d3d843608e22e3c5a50b8d) (q (ReplayFast.packedGroup 6 0x7bc1144f719b5e04e27b7c2891ed53db60fa81f70b453dae0f382289ed3384c191809c9ecf0fdc1c083b31cc20f8a7b2c06303b618027b1c3fb070214f41d94f6181fe374267fc0e101c633fa7afc0ed04be027a7aec1b902f53d6e143825b1eb307a412447538ea61cca776ceed075d380e701849485d30fac2a842e185c216041744f5789220f8a7aac1ab01fe05c27a9c28b06a53d4671e841a9e9f1c2c3a54e93808a3a4a7a6c08d0522034a320c4490c8201ca7a5c0fb01fe311a320c64102451816302861c9ba301846e84e2d835605c4716813a9e9301640194f47836e042c0a44dd3834a374c09f4f4583720a441a94f439aea1ac27a0c32706e53cfe29085349e7b10c423c844e8dc310c43704f3b8e161d6a370c4790bde113c37087589e73130428b4f37897e179279ac10502f53cce21c84589e630c8c2f24f2f857a1a5416a4f2d899a3cae256850a9e5312ec21c845a9e4f10e422f4f2589a211f42854f238d4235d43564f2188f6113c78fc6e30e7a171a78ec6e1089d3c6e2d885c69e330a441ac4e5d855a397278bc56b0ad2034c21685189e2b15ac0694f139c1e0d92788c4870a293c3e095845a9e1b11ec7804f0b82b60662784c5dd0af6171a783c2b30af13c161938f038ac617ea18ec2bf06393c0633985c69dff387437d8efd8e6e171a6a6c4071a9937de1488df69df7018c36386c31b4e18dc00682229df3021c1fd86ca9def014c04e4ef580aa083a779c3b11cd201c23a8c06108de1d446b081408c4f00f403080d91de21d246e586269de3062c0484eef80760ec4776ce6900e53bae00e809c9dd3122c28d4eab81223aac0e94ee783620b7c09c4ddd84f6077c6ee409581ba010404a4ee580a6027a342c5290d093b8e24684ee9dc3101c27a4edf8a761ca276ec02f07693b6e26185e48723170c2fc438f87220e3c2d14dbb810a09f46dd4677810a09f418a86769c3f0b7c70f8db304413b6621984929daf076c71a8dad04413b561f986ca9da701a40de80d29da30dbc2f24ecf806a3afa766c0731d971894764c6dd08393b1e2b685f89d8b06f4145836d05e20d4a761c5630a993b061ed81629d7f3a940394ebd83820d4a75dc04f01393ad607680511d693ae6191826c9d6f0a2c0e08e709d6b099c04f4eb383823562758c37d075d3abe2b280d29d5b040c0a44eab8c52197a754c4110769356614c8d589d4f37b40e94ea58c3a18a40494ea3857e0c5a750c6dd083d3a7e28381d29d3b357c3044e9b8322179274cc0ef0326027274bc46f028136de3658db69d2b03a43414e938892048a748c5f706b93a3e09d8e2d02e53a0e2fb83549ccf0e141da4e4f804a0822724c051013908460f582109c8737ac0384e3b8c1e1a2a71cc5f706b138be024809c8d0709cc3414e2980a203bc04e4e1381de027a6eec0911c2609021c5c2731bb90e261c583890b45388e0388df59b5e370a6f8c3f50835377e139824d1bbb0774341c68304810c363a5870b0a110c16182859d0619376e6ef83b09baf018c71c46198b9e18626cdc5b71b3519b6141866c8c1b0fdc306460380ca180a6e4c1a51b9108fe042823e9b63038c20c4d9d87e636c26c3c2771bad35760438e668eab01946f8475187f2376a3a7c0fd1c511d360408e2286af173c1ab4749834a3a0a3a3c1a51c851d0e0d28e2e8e830fc472447398102393a398c27b1bb91cae2e98df48e4b173c6ce47238b9e361a390c0691ab901c602f807080ef017c03b407380be01ca03cc05f00f1124e2e884928a6f169c29b4171810605c2110c063044102560408094848302141204173810605ca0bac08302e90ec603283b08123020404843e1810e0f821d7c065075d0ece03283b2844b018c112422380c6088a0a0c061028104ee030813a827b018409e413f80c204fa09cc0610271024e040809285b316ac16c42d78b560b5a16dc5ab05b511462d48450889f16a422742d58b560b52121c08504850f8e04383e28b9316942e445eb8b9e17aa18bc5d3062d125e2e88496892b174424a431d8ba60c7218dc5d306350c662e983188b9b16942e6444d8b5211322f6c5cf0bd914ce2d385328a6b169c29a471f8e721caa375c7390dd51c363a487468c0f1cc430346f18e621bc2321c7310c851b2e3a08e3a8c031d0430046b58e821b2a359c6b50d651a8e35a86a28d2b1ad434a470b8e1a1c2a376c70d0dd91b8e38686e28e331c9438c47158e4a1c52307c7550c1d1aae35587228e071aac38146f58d561bd236ec6ab0db91af635586bc8e031c0439046ff8e3e1bfa379c71f0de5198e38f86628c0b1d0c30246b98e861ae22eec7510bb91d2e3a785dc8e8f1d1c2ee472f8e9a1772396c74b0bb9163e397858e8e4f1cb42c7460f8e4e163a00bc60f002d182630480168c0f181c00b46058c0a005a300c601002d0cf618a81ad04fa0cf26d2c0631b49370e07f80611b853a2e0d18e8a9bf316ac6fc4e1d8ba238722f7c5cf0bdd35c60468d7087d7023c1f5422f80d608ba115c06b045508b6035822c84930234124445b8b5a116a0a4c0690291026e044809a8143022405044618b5a118222ec5ad08b911662d6845888bf16b422f417d811605f20bdc08b02f505fe045817e9a8301ac6a04e8d8cc20742745c08301fa06140b846858a4e00ca30fc61f0e621a146eb4197863e) (ReplayFast.packedGroup 6 0x3f4e2e48d9305ad3f460ef8dd68ccf09ec3334ed784663b5a7e7c7531c093f366f782229f973de46394f9d895e3e72753cca30d5938d67538e3483c7160416b41e183c607843074fc98b8e3f1e30787329f8b1b143618d5f0c6e002c09d4fc384361e9a7e0c787039a2092308c0830c213efe36686689f7b0a0472a4fbb8d1a0b6a7dcc06700d23eb27dbc5b10bd53ed61978d949ec306ac7b04fb38262057a7d8c73519131a3416a4c11840637e25fccc890b992fde5fb8bf9031230425fbc18b030a2fda7d7c4b30a153bce00a80071de53eb608b815e9f570c7c15983789f5301a4033815e9f4f12b430c4fa39f461e5a777c431089934461be8eee99e701ac0338c2b19e608dc6884c37846208cc61b4fa598ea0b527d1c85904361f8a7d0c06d00d2019c6208c0f08ce30fa7cdc3311a493e6643687e704361e627c9c2251b6605027c4c3310e460d8c7c3c6b30eb93e0612d82b88f6707fc10187b29e9f12f42f24cfb846a08cc67d4e8f80d601a41a483049d0317847c94e5b8c421b1472283ae9c8709d46eb46038c06088a6a8c1db19970a0c1114cc19c861b5a64ec6bb0d9d321614a8e5a98ff0e1c1f54c718b8617ea637c49d0d3531b60d580ff028131a603081b31c01308605c80b7070e015c019488b893e355243ec27b044921ae0d580ff030a3a3a33fc2410cfe1aac2ad486398d2156a428cf130b9920de082869a8fe71fcc3d081ff0fa11fce10382010f1d1fbe03582290056034a3f6c7350e2214ca2bfc57f0b0233023f4c4c10a311f962c085c88dc312cc37047e1895a133424947d7803a3a023e7c33106c91e262438f288efb16ac61047758e5a35d416a40c38186200a3b8c6e708e51d163eb811d0f11030e06188428e4f023c04584bd094d0dbe7a7850a8187030c3f040c59d3a1d22061cf9906de1eac06287270b6e1d143bc80c319e233243e78c850b4a174c2ee870d0d2a1cd435685c7022e095623b8162818716940618089011a00ac04584b102da0b142e98ccb18de327412a85dd0d460c6416f822f19891d1641587ab018a1c9c3b88779096e0b142db85a50ba6023c046808b0a9e167c28f84a90e891dc63d580c5106e12e425582c50b6e174c2d2808f011a153c28f874599e220ac6a8843310651c9e63587750fdd094e39386e3089903163d58089011603141298745064231b23a2c0c50ef1094e3a2877506de1d142db85a50ba60224046877d096611fc3b885c70e6a1a343868df904b2094c63f4775858a16942e9808901160c840cd81950956045c3e282d70d2a33c42ee474589f216942e9808901163e1c3ba83210e8a3e043f284b30e961b8c0cd8195097a045c7cd4745864231c2062c7ab0b4a174c25a87f3018a3e1c3f2874519921bdc3f6816d1c3a1fa2062c7f3096a1eac2d285d310d6154c3868735018a172c23e8850818b1eac2d284b50ba621ac2a9870d0e6a177435182c51992031418c816d0b9611f443140c599920c9c43e816d018921f61938cc91116031643e84f9018a0304277867a91171eac25a85a50ba621ac2a987450dee3874417486b8b6e12d42d285d319e21c3439a85c708fa21aa3f9c4b50f5616942e9808f011a11fc7c485b70b8e1cd4399870d1a8e154c643854d11161fcc7cfc5550bd93e2623f84b50b4a3e1c38687350b8e16d43f44c898e6a1a34356436f86de3222676c11d19a70b5c651c6950e7e171a644cf970f553216258883298f70224046826a98ef14d463ac7150d2131ce15e82d686df0dbc4014c718112022c636c4c302560672635c3211efd31a63808e008fe71fcc19b888a86df023c046836f0ae61532632cc6518d20b7c638436f86de178c633c0c301820dd4643835c9843356c6fc436f9f32210c676836e8f3f1cd43b5c68d1bf10dbe7cf8089011a022c1b78c670ed631ac044808b04a20934636476b86d20dbc3b5816d0f3e30846394c6786d20dbc3b5824b003600ac1048c6702da31dc3cf8c21862a31d23b5c24b003600ac10480c3045e022404687750ed61dc40ff8c6719460c5463d824f19f91e7e125801b005608241b78369018608bc7c4815719921fb43cf8c210f9d31ce0468c8518e6061c0c48c8898e73214044808d189e06146394c778112023463b818719a53e7e047808d0bca3e0e2c9854e99e3154c41c4ced864202240458f7f032a066c08b812b095612f43e286ad0d261b8c7c1882b1f3a20ca610c08d03fe319c651831519e2308411a8cfc994733e465182df19d93e76219844e9f37113c21987ec9993023c04584bb1f35330622782d7197f1a543724c6b98d6095c6644c67811202340458c67197e093c6604f9b887212a27ccc0c1005205227cbc31f1f2b022400d808d00563e4e107826c99771cbc38a8532990b0224046808b18d632ec0c58c8490fb21f419b87ec9f2309b47c7c01b0056083a7c6c2e51eef3e2c2e44cbd8ba61c32643c08f011a3b0a63ac089011631d46434c8b8b6e3e3263acf771916062463a4c87990e32f27bcc6951ef13e3617285c71f17185c39f4f898052006c0984f878aa61fca7c2c2bf1af9388626684948e7300d40398e210e713e0e41b847f10553e063f2847f0fdd3dfe044808b0982066a7bec71f0eb13c7678e872c9ef7158c2bc4f798e7e1722643cc87031631c27bbc185030e31527bac28f1ee7))) (q (q (ReplayFast.packedGroup 6 0x3bfa88cce150831445e074841aa18f169c86351158b6e431a889c735220942fe10390bea1d3080c8745111857a170438f510f82d6066285fd0bf12d936063918d8121693d0e7a182d68a7f086c29f50b7881a13ba81ad0b713050e3e1c783b49dff16d477f4da98b4a40d2360cda90d81443601680310885434625989c2a18702fc27a50a78e1a1d5c2f54d7d857a35f2786d0a7155d3c262da8f0c9e03430c86845819e121a5416a85870b023c02710c4331c411f963f282d4a2170a7c1b151098b860c4a4d4c5b70b6a26a2819c5a52065441e25689c6833b022c044819ca20b171c4ffc5b70b6a27fa6bec5ab1af93c2639f8f089bb3048c6d581d28b1b01846ec445f898604ac2448460885f10bc2c6845ea20707fc16a5101822e334a83fc4d108fa2a1222fd07f08bd43fe0fc8de2a1fb07fc85a50fb9c0a43e66a787350b1632227d2c5811f4943de63a8f3ea1eb154c3f650f3886a124a845c4cd211543c619885ee9207081c1018902a1df03b42bc50ed840e080c48250eb89aa133456d501989864062706c5a51c1943a61038900a1cf1694780505f839a417a872c1ff129d438e46e84b5155d4386244845aa1bf2aac25a88d8a1bb07343e750db939212d445750d9897610e402c805508bd43468688a8c8c27184c2e450d78aaa435614d8578a1a710d455f50d1895a2a3a867c5530e1943362188ad691f3081c10188f8a15711fc85550cb895e2a92862c6952189432625789c6a18f0af47e44ad989aa2b62862c58105a9430e25784b3154541ae0e6906a8eeb16ac3ba50c1884e3ba285fc203120d42f629085b31a9d42ee15e85bf0c1d27ae23f89eaa0fb41f45635049a0923cf2837d06f18e5413e268904e9f633ec42e550b9a14a273285bc207216b0af416a4fd99fb217726c6c29b1b1942ce23f90b1823a15fa857d0af11a212d454750af896612dc46b509f857a427a856c47d151540e614d826894eb29d453c457f8afe40e2855c47b153142a623d89dca14f11e454f506b866241aa852c5b30b91428e2d98fcaa14304742bf908ca13f07e416a50598806416284ec2031e7d426e2e185fca133047481bd03708a1425e23f8aaaa12b16ac780507ba0f62bd21b7c4d106dd424e219843115a54246189815e8e271c4c29a4fb1857a3ec2847c5710bf142366bd85c69adb142c6b685c6a117134456950898652411a843c331208d42162d285ab0fa9420e0b6831ca05716d4815508188fe173283fc11705ad0b6615e82d8a0fb11f455e507b88f22b7a2f6c5bb066217b283cc5b70b9141de72e8578a0eb04746c94d7f9afe3a8a7c2c5d30b563e12839c32f1c0a35e47514d938d5a364c7025045a08a1d62838c1b7021605f281cc5c70e6a1a3436f9038a0df32fc227506d9f621732835c68f18e541062e79040a0d30c9c6c241e38e1a1cb439a8d7503c61722833c11d05b5419634582d49af73eec39a47e188661f842d88d7aa0c70c9c7e75061899a3f3a82fc3671c1e1722790c4311e414176010820e9af735ec2e4505b8b22179282cc40f0af1415e8048166a0ab0ac41375053863a35fc6fc47538ea6171a828c4d10a15413e2f78f3b1f5d413608e8f3c9e430474790504b9c1e3612790c5b51e414126372869518e5411e78985caa08b1cdc70250438b4a16a44ed50418e1a1cd47024dd380c2374a81fc311060940f623f847910dd40ee0748da0a05f40bc27f8507171d40e622790378b1a0b5a81ac5cf0b623c02819c6730b9940c623f847913c540be5c5850317e140b61898bd4a05711f47804eab81b23aaa6ddc1ad1b7519de0d686769b37174c6cd502981c639f272dc0e31cb5409e06f81d28ea306cc3a84e1f8502387a76ec4131db91836071860c9ab302246ac502581ba024a716c0ff1c593bc601e8ef0a0470374767423f84fa08fa6cec0e71b39361e0728d868eab0fdc6ae474d84fe1d521abc0350e990bae2d2835683e307c41754d4980b235221cac3ef072940860dd8ff09fc700f47f14c85837a3212391c3310e453cf62598f3c9ed303bc7b4474980c21d22637c1bb18dd3a660278e98a03f14f4301501d8106021418e501b882a0a4c06950198256117a80bc1e7045d40561a48c70a02708042a98f3ea0230a24116500f805a007410742eb85d608aa806c1e70455402e6d78072a0133ab40b44ef381de0282744c24d1d11180e779860289e710540e085f709e521f60ef887ca00f01540985005895e12dc46a5003897e116a800c11d0dc131be0898c6e9ab3019c0758d589fff076c14082209c5f03ac7174d4984b608360f4820c950b16c46a4439586fe0f8a1c8c35907220d4a181c4c11e610bf6047806906060bf46cc85a3072a00ca53aca7514e611ec5424a7588f211f453a4ffd86420dca7fdc5990b26167c6cc8ff9851208a219fc5cf0ba60cfa432c08301fe06ac6dc47ed8b6614843f685c890ab219442a847d1099219623f847b10c9332e29e8cca9fef186c0384d499a9217aa7fac6130b993fce2898ee29fe3127c0be4fef834a03946e84fed85ba3d127f0c55f06da3f823b4c7970ed204743c74feb80d205927f4c1b31fcf11bc09d4fe58172006404f4e4f8032393a7f1c18b01b2024a7f0c5e706b53f7e32186549fbb019c03481609fb70b7c3a14fd98d2a0b6a7ebc5b50b8d3f5601180190261) (ReplayFast.packedGroup 6 0x12b4418433f867e17fa335c06b00ce30bc6638073030a3892269c83508d711f4416433f8ae60dd2111c7c1106a20fc111833f105a16bc2e1847d0b8e1cd436f868d08d6132426385a509a61fd443b8813234e174c6fc8859222a12cc777852f1109134e2d785c308fa171c39a846b08de13240d984c70b4a19ac26991a70fc6201415e85d30e52148442b44d38b5e134c2e982bf0e52148443a46c7898604ac870466b8dbe11f479e811d0cd61b1a395d01d0ec91b1e2c887eb0ee61a9e25e8d728cd71a7c1af859b00da01ac7dc866b043630a4693466b822e11141af806900ce1da43ce84bd02c212943c98c2902d60b7c23a4101820203ec22744d3900e13244054475857e0c6219fc2230366131c3e0883f110611d4438880f057e12342d7859b00d2019c26985c719a61cd408b80fb21d60cfc34f86470ca605cc0af872b06221f9a269c0c7004611dc42a84bb1e52467c2524475906a13444234223844611d418885c488eb20b441f883508fa3f5c39a86df044613440348cb108d312241a0c83500d2019c42f8fad1e790cfe08e8117109a0b9e2448f2884471f0441f85af0b86088c3f382bd1f323ddc17342238b86179c26387c1106a20fc2d285af08fa134c26484cf067e1fd443b82bd1fae322c39a87330d1a1a5c17382230862469c42c422386be11a414086e700d2019c23a81e10c1e0e0c1d886c50d8e1a9c6d38341044637e48ab823304621ed41598c0a88d30a0403480670ba62c2416a83410466076c7e686a4867f20d4269883f08fa179c3e085a506be16bc034806708d2171c39986970dce11d419f82bd05ce322c29d821b043e44542e98b0919a60d0401b86a51bd601da19fc5af08fa170c2e387330dce11d439a868d0b4a0d7c654866b0b5e01a429e853b067e183c2f98b708cd701ac0348b5d0c1e14843f8433f80d2019c29d860f16c62c2416a833f046619ac7ff4ca98b860afc3ed4469906a13242e184c700da01ac034843108d232a48dc91a71f4546e6036806900d632a42e187eb236f086c3ce51a78b22166c8d351b5858a0b8a8d9c5551509337629e8a848ee31d4c16f87711fad325e03482df196530a6036806700d630a40ad8c9719ba46c608e811f235f037c0e88ded00e546b672d8c2ea35710c4259806d00d6019c6958d3923521d5c3ad86df0e1611342848399082e0f728d4c5af0bd614f44464883906a220c26884cd10c1469e25d919da33a12928d2c4891a3d468e2618d72a3432244268886ea33f04ac0bd519d818e466e01185e523330c840bd5197896611fc6b6519580da01ac68c846f1a41464e2e982bf0c1d10be34685d3057e183c38684ab085d18163028070a32311bc3a3518f858a0ca4171518d83f208f4134518b8e6a462636f8eee9103215442d8479110135660e08d589de30364778513f897a44fa799c4bb1e65182e030860a9c6b037c71a4fc580c23f126edc53d1bb6332a776c1a521d5396e01d80728e8f396c6af8747002600147765187809a362a867c5a7219d3cee2848f3b1b050aae15882ab01a5146625c8518a30b10d40b68494a00704743564f558ca63d5278ac48720053c4e78985c88ad315a478a518389ca3b1a8c0c34d0696034a28cc4e10a313d0e7a190cca2ff073425a850aa0ab025c82a517d81d6027a419c4af10652a26329861c945b28b4544430d89a20c3222dc12b090e145c0ca8c6f08b545ee2b391690af145e62b3854aa19343244e15177890e145a8bac2bf22dd45668ac89baa2e708f47515171952612cc557515d811e45728b7c32f063145b6259850ea2d701540cf513f82f244fa8b2c0d122c945a6143828d0a95459e14382489503086c5404db5819a36d28b2c0bf057140960209024a2c715cc2a5516183721a6a8afcc411a5608d4697515d870e00ca8adc13b00161b2a875c0fb027533ee159826e95d333ec521439387260faa56bd0eb15ae1344574468f8d1e0b52247c69f0e52123c18c50438b56410a869c30702aa0c3a7b0c46f1ec128b652e8329145943361978364958b434c8668ac482ef05dc25251599c0a1cd43468a039bf228ba4fdc9fb140533ee6fc89d0986700dc0394c1f9866307c67d8ceea2af07fc6fc51558616043c2d151538a9e159c1244d2d890e147261cc2cf18713396189814502c130ce8a98c3298730b440194a339a4230e46968cb30e863392501ca33066e280a8a9c2370462309a8a8c1770331220e441887b099221c28a7c32f062d30ce6878cfb186527ee198832f13f5453608381090b45452e25e84a2a29337e41978d7e901f203c2688806a28f1e7c7024d6b843635aa33bc1df0ced451615f847f20d92be64a8821b15f1450e04b819aa28316d4550513f8882129289ec32f05d541168228fb68ceb19d432e513b8982358a89cc019004e019c03683a707b943ee10390faa26f02f405d835a941312bc504513585160d6a899c33106c529de219843114ed44c62458dfca25f309411a8cf4a25b0de40ad851c9bf716e46fd85eaa2571b3436a4e038b72135421a8e030bd544a627285fe9e2f130478b85f8a1a710cc869512789662a42815c5a52055449634a873f20f1448e1938c8a9f4b3e9429a50c78b6e431a6fdcdfb08e5448636e8664a23f039c723511d88fa27123a9c5b10ea5446e2688fce8ee31dc43994eff88fa)) (q (ReplayFast.packedGroup 6 0x20d4033885b05e60c9c1998335060a056c6718c99039e046c30542f38dc2349408b82f302bd1dce44880c9018e01ac3fb835b1f350316065858d018e13d419f831d1122010c41287d50ece421441a85af019201a4033860510b612cc06287f706b60cc47c48d81187a32d48278f3b046a09d4395c3f11b91031621884b30b9e1d9c2d7805d05ba22341d5853d0a7617ac6fd87570eb61b7c394870b1e7a0404160850b023e0312302c043063a0cfc2c684890b8b032c06384f5112220d4412859b00da01ac8d58d391a56216c8d4875b0e1645fc3b487868b1b0c74437433f863a21bc18e88352342170c021888d06260cfa291c5250c09143641a806d09121da47e08ce6867f1fdc06480c700da01ac034833f195e346416f83530b190cfe035806908de3f0c653431d80860c743de850d106a16bc19f881f09a2209c2e187dd0b8e1cd436f82bd1f62334c08b852305ce2072291c4b31dde1fec2e9902b0a62208a19fc8351042132440f431d8a1a20d418e84c910590c7618e850d0f820cfc2d780430f661faa19fc5c311050c763e0850d008620d418e84ab097612f40118019026216bc2e387350d1a01a4033833f2166057c42684d12212217a19fc023003204c4034806702be1dfc26887b706250c7641a850d0f8216bc021859b098e12940b585c50352073c0e6831d057a334c08b82dd0f590c7641a859b0b5e171c39a869f0e561a342d2805d067e133c26887b70fea1dcc3ed87e30f1a174c15f84751bf20cac18e84310236047c31b81dd0e52148c303433f8fce0cfc23a88068b8b143441a87c10b5e171c39f86b306ca171425a879d0fbe1f9c19fc33f065e201a3efc8350a1a1f0426885af0b8e1cd434687df0f6f170c3c587b70f511e7628688350f82171425a84b30b5e171c39f86b306ca0b743ce87c10b5e166c3b945c58b5e20d42e3873f0d660d9c39e870b0a1e03a402e836504ee06d41f987350d3e1cac723458d80da01a4656846f1a61143641a80430196031c41685c50b8613d440d85c305ba16bc2e3873f0d6601ac03480670fe21fcc286836506c60a6c51982f31a4a30f43a18cb48a1b170c2d785c70e7a1c2c8bf878b0a1a0b7439986e70e6a1a343d487b710f610d477f84730356370c2c6864706563d523dbc591097a205c8ab8f310f6d1fce3a9832f0ffd16362e3873d0e161ccc37387350df212b421a8eff1a7e1424239808307de16323f8c7d90ea60cbc3dd47b380d2019c15e84d319a5143639f86b30e7a1c2c0e7850d0f0303a41b3443781f610dc23945c5906a16bc2e3873d0e161e048bf882d0e6a1b7c021859b0f661dbc2e286c70f8d1ece41a85af105a1e042cd80430b8e1cf4385917f0ee61e3408b87ad80d2019c848479d865220123c6c5c70e6a1b7c79e8cd3057a1f8a3b9c06900ce12243b4877302c20af48804781905a20d402185af00d2019c3de87dd057a1e0440e84891b2e334a3c0c5c70e6a1b7c2e2c06900ce3cf4269c11721210d062a5823d06390cfe2e1887084b30ffc0ed8dda84470f7c2a4404389a60cfc0218223107e17143c085af06220964193875310e23c7c1a047818196031c27a859b017201b4035806900ce01740138023003212246958cb9188234e43b483eb013a05f469d8c83199e021c1c083f7006a035c0d580730c3636f46e586cb0762087c6e144d389a620fa3b4c4c31e1d0cfe41a883f08d60cfa2a8c06b00d234ac16f8cb8867f0cfc06384bb0aa216448cd47658d3e11d2335c0c700d2019c011831102f604ac0af433f8aa205ac02182230f8220d441f85af00d2019c19f85c5062209641938d830eae1a7c0af8475022e201c37088048c9710c425987350e661cf436f8d470dce1c2c79e8eef1b2a3edc23885090a1604741be81a707fe192a19fc66b067d192e07381d10c960ec2335c5af064e205c23a8efd0d41154606580c7008613d42cd84a5097612f40118019026203240348067067e0d74188815e867f09642e242e58a12105c783425980d601a481f404384461f0441f88350196031c269804309de17c412c85af0b86171c39e870b05ca142420b87df1f623c1c3f987b30f190b9625a877684b316443534043907e20d43e084d3044616442cd804304b212f48ce42598086166c06380b9004600640bd84a50bc612ec04e85af0b860964654877319da1f8a12cc2bd1f62334c0fc876903fe33ec3d6811d0ed9010e2d785c30b8e1cd437c80b900320cfc18f83210136010c3f387eb0fb61dcc0c4c16d1c39010e2d785c70e7a1c2c12c850b0a12039c06380230d361ccc373835f057a3ec4669804303120c9c0d382e50f021dfc21a847305be19aa172c06b00d206140c58c6484b312b425a878083130af42d785c30b8e1ccc34b8cd31f62031c011869b0e7a1c2c39a835f00ce1e742e884ad0a12439c07382e50be6320461e8ccd031209641ab433f8b5e170c2e3873d0e161ccc34b873506be0cfc19385f30eca142428580e70f3a0b9437c869f0b321f9c3ed8d3f1d460f7c11e855085cb174437386970df21a7c34685a500ba0af417182e50fe221b440984351a7e38743568df91d4611c40f0838107ee010c13d88648fe3086c3da81a50df21a3403c861b0c42372c33181d118e6061470e90ea8f6b01b40338c3f0a7a310a3cec7eb10ee0af48db82e28ecb) (ReplayFast.packedGroup 6 0x11b682c85650a9111ae1f484a288d31a546fc4455863e38ca00bc6c9002d0eb60c7817c8757017c6cf438381d20a9420d86dd0d110d9e01b80fd030a037c0b98a8900e507c60f883b5071e00c417b822a867f0ff4758433587e2119c758433381e6019c0e08e6e863b023414780d2860b0fdc1c083ae844703f40d1817283ef09240fb8548842f14040d49026842b042c81041c7806e190209bc1b31d2d04d61be8449073d047e2b1854a82371ab465f8f3c820320d406580c709ea071c080882d02361f6423b8fd70e66351c2f784d1150a0a143b0873d0e161b9c39a86df0b6a01ac033805d09121f1c25984311e7a3bbc8cb850908e611c421b81a501ce0fc431b860b1bd61dc48d6411b838e040441688350236223c23b8fd70e66351c2f78137065e204a08dc135038e0404416811b08ee032c06384f5106a056c08f84d1236601ac034806709a22a1410a8cab19c630bc0f08c98842b01b4034853d0f6a33a465b8c9b03c3037c3a48037201504d60e38101105a11dc41a8fd70e66351c2da85a50196031c27a806d00d20af409a85cf09a217bc8788a85026e078416f853d196d0786036806b00d234a4655853908da183a09bc4d10b6a11dc325848910b104d60e38101105a047e23b87a9102e3f5c39a868d1bf2080c444411b88ee20d47eb87331a8e1cd436f80cb018e13d408f811b08d1047e23b88351fae1cd436f80cb018e13d42348fd70e66351c036806b00d213442f78d331a420c9c66e83050fe9046e03584d1063a17ba080c86f038e032c06384f5008620d4064806b00d2040408b815b023622443ea811f0fee0c1418583270b4217bc370881506b21d5c42d866b0d3e04ac22a84a508ea1e1c0b68878823f056c08b84770666224425982230dc2085c16f91948237468441a4101838e032c06384f5106a3ea423b80c9018e01b4035806900ce0174842889123421d9c3ea85b90912216c25981e1042e047c0d28825039e046c08082dd066236047c4835b1e7608c413a8d370e5630f2080c8250912216c21884b30b721d9c23b87a7026a17bc79d87570eb21d7436f86eb0d660d8c14e810108e20fc43054135904a0cbc40a411b904a01ac0338773185e326416e803700e6046c7b8411f8966085c3b3806d00d6019c02e835f06221fdc3d38137023e0b7c61791b11931047e09a82bd086212cc80086e1023e085210bc4310b7201b4035806900ce11cc6fd8c0f195632dc37483ff0a7a037c36f8d111ddd085609b91af187e30bc09b85b90b9e0b7c10b82150bde3cec3ab80e707e21ca41c18db883c330646468ce319d2328401b811b03c10cce244885a844712cc28587070dbe3ee479e41e188da16e426885cf0966142c38387050dbe351c0f08eef0bde0df474e8ee6838f3f7402181c70fb2088c12988710666045c41a806b00d204ac3c588910b6a334c7eb82bb057a1cfc3fc86b306220c3c8348826866720d423e88908447071c43887d9022e20d442f8f3d0dca1a543568816838f045c06580c709ea20d403580690046006401281c70262060c11184d11f4222046958cb919d6037c199855105023f6c76b8d2f1a160824125826706ae320a199c4d10ea61b8442d4223838e045c3e482231099094e034806702cd088e41a84b3207a15fc43741c7838e220c11187c904a621ba18ecc971a41094e12987e70b620bce08b8fca84a7094c7e78807065e0c4440f425380d601a483183048447071c44190850196031c27a82f3063a21e406580c709ea0ccc21a88350b72173c08b812b04a61fdc15e8c730d16351c37b860f0bd634fc28f855504450cce0368069066632ca129c0cb018e13d441a83111f82094c67543339a6a119c699431d85e63e842dc8835022e031c036806b00d2008c23e8d391a5632e42368771063a060c0be8ccf1b8619346d38753211a08cc7ff431d8b7220d423e806b1a5601a465c806d1a7211b43b882f3022e031c011812b02fa333c0d580ff1b86191c3298ea702e10bce41a87d508fa0bcc095876e85e71f340638023030605f4667816d0f75071e06580c709ea10e425d84a5018e008c3b4817a818b060c0bd4043906a031423580c50086166c41a82f3038e3f02179c043018a11dc034806702ce4424129c86f106a032c063806d00d2468427a8ca108ce33a20e3c86f08ee1da444040c580860c7419f90850faa163406282f30b3616bc41a8825111a170c3fb82bd0666216c21884b307560eb43b3806b00ce017419a81c7039e0d9c34c86e909a61434239813504a514362e187f70b5e463c40a4253857a087c10e853b1b72163c12980471e5d0d9e34686df216a3bbc1b3870d09a7174c40a43678a62221a19ac43109660af47d787070e121c3c34686df0dd61acc85a82d71dde11cc21b836706ca011c16f8b7d182a1ca411b80e10a450cce41a806b00d212243b490e31f82327c2858ce1171a11b476f870685e70c74021859b0a1a0c7419f87d5018a170c3fb82bd008616342d7806900ce216c21884710dd21a3426982d6818b1634021831d104a0cfc3b388350b5e017444880c50c0a216c259843108e21bb4375875b0e12360c2f5850b0a120ccc19a83f5039e391a062c043063a0cfc2c685c50912163419f831d0086209406580c709ea03143b9888d075a0b7403580691956171444887d50ece)))) (q (q (ReplayFast.packedGroup 6 0x6e42c882b3083e01bc0af831304520c3a057c0af10be107c807802d0b5a0ab40b2814502aa042c1178b810f7a2dd45cb8b0116922ebc0c281a30466228c44e8895113e38d445388970862170425990950a5a431a0b2d00f083e008c0148e5d084605941f68bb517462d1401b8be8976b107c01180291cba108c0b28bb51863107c01c83ed17d33d440394bb5883e00e407c80af055a008c0148e5d084605940168b691862186c6e583c517c63fa45f7840d17d208a404383811eca2ed2618c773083d059607180df171102be42f841f00de403c07c82b3174a00e481682dd028a05945b580af0272357c310807301c615dc5f640af85ba02bc05281b11dae2f6c1778bb690bf11dc20f806f004600a415a82ad0566217c21180d30286058242fc4770bbe147442f4c2f81c63b3242fc06f10bd30765cb8b4917fb224400b485f88ee403c617889119ca2e5a20fd00f004600a401685df055a0acc20f85770ae60f241ed83d50452307472e83ed17fa09640a5810b22622e043de8bd3172e2f545a485071122217a5fed00f01f2177c189815702a20b74898890317da2f945b58bf3176e2e2c29e828301ce069441d860a920730bc4488b5908ce2e7a448c5ad1206224423c847d13b522464818bfd1121240e481889108f62bd41018950920716b423c847d120530be00b8871168a2d445a185070f6d307680785910b2e16540a182590626055c60e830e84b32e5c5e68bd917aa2d845e78baf06fa119c29e825913c2080c56e4c2988ce118c5b64c1d8372045260dcb6717ca2d3c42c80169833104c1da441f883e2ffe2bb8b1e883f2c341598c0f05ba03e45ff8103020a2c1c58581ab0272193c36e841e981f0c4c58b441f81ce107c2838b211817056c58b4bff961a039c2b98b2507ea2ffc36a841a97ff2c142c9824b0c523bc4581825f0a952ff623d89ec97f737ac0394bc59c2a106a5c6cf751ede09b25bfc03100423a025bec0e30ee6396c5ce455d84fe15725b8cdd11f8a2d8e00983ae925b04440bd490d921a23e4496475989321d625afc4c122612d76218847b089d2c262e58d791a852bf62428dfc901b17442e9880c906702240468eb8905720cc41547ad8f5a1c8a563c27d0c152afe15f8f42892b10d424a4a5381ae1ce2128ca5304a22fec1268bfe84a3093c1288c1c957b0cdc30c4abb811e02342a74a99830e074a544c6c30761030606084f494a72ff460d8257186129161018d7b1c0928ce2ed8820918b231452984b51185231625884ad118928567ba8ffb0a9527be2f08c668fcb1cdc3f249dd8e222676644858b0a6d21c62d6887113a525c607180e11789259e71882a8922b2da42bb8b5e920b2e8c2bb8b9492072b34101894291cb16dc7bc90b490e340c44ee484f922a27a410089668e37240c872899c802f005c38d847f153d1ede6e289448e372a642ef84771bf91bd62c582d4802f11dc08b801702c205a42d6871b0f6e28542d6893f157e2af437a8ac1108e29123dbc5ad13a51c6e2d689d30b5a2afc2db85c90e6a1a3443890b48c2f185c38d46f585e2158c6384017802e112437a84770bbe0f541ec8bcd17be14740a8850716ca3bb40d289dd0c920474330864a8deb0f545c2401790e2239400b87b7172e05445ac8eed0c9e1bd41ec84810a0e2e8a3dbc04d041e07641ec83c907aa1edc0a88bcd17a62f3c28383f109023ac4425cdbd0ddd1ede2d6884b109e2aec2838bdf17c62da4022837d01f63a743db401797022dec0a883d9009a2d5c5c4820f00c203ec0ec81e916fe02141e48b8707aa2e14022833506fa005a472c4770bbe0f6428e48718b5a24c44388203157922462d68ac71282080c4ea488f80b239dc10748899cd20c12339c673214915962a98564910739a403b487b88ee40bc5c485010a0e2fba43cc0e31cb521de2c9917890eb177c0e0851690e316b44e1485d8b6e3c4a3a2c85510dd067608b85df0bc216b40ce874510b921962ef84298852147209ac0450269217e2d688e513ba047455d485988ce11945f348478406451a29fc5bf0a7d20b60829020904f0ca46a18363047a40e2412c09704dd208e2d683231db5159610385649043080c2b2481f866e16dc40e8f8b1c09207610d91b4902f079c77a47058dee08dc382480f8b62154c87d47fb8b5a12ec2f247f9890e11823fac0fb034a37623f9c5e304d50e861bf83e1193a0e823f8c04922f91f7e4bc895b040623da3eec337058a0c5a3ecc04f1c251ef62f085df03311eee1ff901e8f6f119c77647b58b7e086c8c747b3a30217f23d6cf870f9d1ea62d484b70e191e764a98917040e24123c6c1ff040227ba3c5c78b135a07fc4b8478b840608044ac46f780721bda3b9c03900e50bde116822905ee3662048c03501211dc607f813a8edf03fc0b947678642066a3adcf6d04911d662068c7e8e5706948d7470f9eda35c2382ce3105451bde11b80708dd7119c24046e9806a01ca370c4bf1a591a6616283188d13069470b81388cd71af4318464b81ce3a7a320d00f029118565798acb08fe2bf2302c40b0bd70e341da45c59df60ec42c7c00f002a375a2b0c4010ac1163625c84e1094915fe14b822c8acb15942be8fa48acb43e42e44551823a12dc2bf453b89923caa29cc6151fad148e2d591148a1b0fbc20d450b9efa360a269c40d07d5) (q (ReplayFast.packedGroup 6 0xbbc31380fb0e922c64581864704be099c6e68b13161e07742ae823f07da0fcc585813d03762c8a03ec2b300b20c2c0b28b070aee2c7c607807d000201ac05785910b2e178415a82ad02b60c243db8b8d0452217c01883ed07691ede2c8859702ca0acc02c830b181e01f40ad8309160e15dc58f800100d602bc15a8b1d07e2217c3db800090bf069407385ad0112097c3eb818f1626060c585808501fe370c305864904fe198459281d31d66140c591430b87b601f2109c04d1ce9059603e805902a6096203ec5770bbe14741858213000205940a58bd500fa39d460e41658bbe14741858213000202bc2c885970b5a0ad415682b302c6012c0988e7510661edc12f818f02ca0c248168bd317762dd45e58507062a27da0b2c163031e15cc1e4885f0382059242fcb6117a62f3c5dd8b7517ae2f6407383fd010a09fc7b047b78bc22e32109c21302cd0c2e00080590bbe0acc18982f506162c840b08817161e15dc28e8b1f1122141c3db8870861715dc0ab800105660c4c17a885f06162d4a42fc1570566000418982ef05ea092c39c8b6b10be2f6c3a4825f04ce191c5de8ba51b9a077413e82408e73055c159831305ea15dc185c5df0a3a01f473a83c91205050e2098e7900620ed2000c05900022c440a18bb7175e055c0a88b4716b6005c23383c91765050e0ae8bae800301640008143042609660aa8b16842701a41598059181e051c09e83ed04962c841098423163e039c283841d162e1b540a68629160a3bc45fe8b0304ce2c3a0a1c001029605445a480010566054c1098151055a050c5ea421380d2177c28e8517084a06fc09e414384962ff45cb8e1104b62cc45dd80d9031600f46ee40018496084c44f8001028605745b0862702b205745a4414382ba2cc2000c89f04b2084c05782b304960c2c2bb80010e72050c59a8b670c4e2d3a0a1c0e7113a1b5c36a86490c52050c505c1a508ce04fa000c5ad02ae012c098818316622d845e78bd3034a141c0008eaa861716442cb902d10be055c185489f84b2084c02c85910b2e0acc1258c0f160e2c74581830b034a03643138b0502b62c84233813f0c9e1b745ff889d87e239f212cc21300c60164125825907922c1c58181a5010203643138b0502b62c842bb8b1f0a0e15cc592828307ea355a42fcb3b16d6189c5a9473996722d443138b6884b301642ef85910b2e0acc125830b181e2cc45b08627169205645ea913107862f4c2838a0a8427099c12f80590aee15cc42f82590e72084c58742598ae6099c02c85910b2e0acc1858c0f07b60f541e482588e73217c12f85730e7215dc1338059113a084e1ea83c9042522762ef8b0716262c7c563808501ce0fd40ad8dd3113e2c82109c7390bbe44c444e8ac707b6240c1094ac7960e2c4c58f8b05034a021407383f5122b03ec305421380c62ef45f28bed16d602143a683f101ce0694109489d82ae056c1ee485f8ae615dc13380590bbe2c941e483db07aa44c45f9825902ae240a39cc27b05062efa2aec085158d05965b08b75177616442cb835306b20b7418585e71b8601ac72c864d0ad20fb4380855d17b101660b2805900720acc42f841701c601cc30d8dcb0e722cc4189889d05ba2c9c48a8155165a1d245944915913a2c9c2ef8b3b002e227e28e8890913b0c4c16e85df02b6053459d8b290a3a2274596473990be038c39c489d9122069409f489788021b2a44ac467002d1ce6125873890bf217c2bb8b3890bf092c52947d7809e04c22e0c0530b5a170220fc50d012b1b5436683e080b30ab4159805901be035c5bd8e111659016604a85770b5a0ab4159841f17462f7c708825b00b22dfc1d3441f812a02bc2d6824b083e1f5c42f8b8516660d5c0c1818b200e2d3242fc25b16fe16b402c83a68faf16b45bd8b9d165e0d5c0c1818b168a196e02b8130883f02542d68267173a014c20f85c1870e0e9a20fc09504ce2e74029825f172602145bd805f015e177c2d6859517420fbc2e08073000a00dc5a28131031e060c5b984a91b76068c5cd9131083e196c31e817304fe12445d484f3174d107e1f7841e8b830fbc312841f8dba40a41e88ba4812b02540b2c25f0b26458a04ac24b05660ab42bb841f007602bc2ef85e10b5a025459c8b2f04b62dfc03986250dba367459e8165082a143459b83eb091a127c595819b03460d9c8038b2682cb37c459f4095815e092c01d809502ca2e8a04ac03b0b5a01cc1ab861d0306062c3149007012a2d4220fc03b16f62e247088b2d02cb02545fd862a82872d047788b28827b178415a8e5d1cbe02247c840af85660a6c807841f015e040c082814306260b7409e8b5916e6370c6af8621120a16b43eb8b7c827b107c0578125003a0ad409e80df01ae0274596413d8566050c18982dd015e056c081841f01f2177c0b287730c3618946e586dd1bfa224409e8b57053615cc48a8b6f07ea40a20b2c2b302860c4c16e80af02b60414081841f16f22dac6fa87728287107c0a180df1701050e8078b970286008c0148e5d084630c45e94143819e02bc081810516ea403c5cb841f005a0ab40a181c117ae17040b28bcc8b8316b43eb4165883e02bc0818b8101be2d8407c802f1cb6186c6e58fe9076a2f3a0a1cb610b22165c1848bcb045e2ebc11981db1c3d02be156802d015e165c2ca8143022a) (ReplayFast.packedGroup 6 0x311c0db81b916252cce30d80789627227c62a492185be31522bac0e51891146e0d081bd037207046228f4b1fce31820f8c1bd03722c4c62240cd8a3603345fa8b2916dd0336599851b1892037c02f81bf18c206f462a81f10342033403886231bd61a1c490822f1a82079c6278c4b1d1209f4628840107e6318c2ba8c5c92432ca428dc92113ee146a490cc49188a05845fa81f101be24846318ca903ce07bc6258c4f007201c430d86231b961a1c6398c551d1230fa639c1a1037231cc7a5813a92432fd46508921166700e464b8c4a924307c464f80df03422484038800b1ee1248602f81f10342037c64f8e231b3e311c14281b918a9146e1e4816318be31145b782dd189207c462c84671416193c364892118c20ff42808b330a362512490cb6f05de07c47ba81bb188e31544908c4e96df07c46a083c9189e31645b78c4518a6057462f8467195a07040dd8c55188e248618a8920995b07c46a083c918b22dbc6228c5302ba317c2338c4918c214044a284270a352dbe62781bd036e06fc0a98c55188e318462f831508c624820f8cb6f188a1d240f84b6f96de07c2655c0e517752dbe066822d05ba31241ed83d507920f6462f8c5718b231745058d61066907c60668bf51ed608b46258b6f188a314c17781f1189132a6066822899430ffc1fa8c59077e317264fc2dd019a08b20f8c0cd03e20b741164c9b8aee31720f8cbf501be31540678b27192e312c11b8c5118a615cc6318c9b03e2316264dc1a1050a0ffc64d846f18c206ec6238f4b193b020c3054c9b9ba63266042885e992f03347b546f78dee312a646cd41010a313a644c57518a1320e36580071fed0ba624d82e8990327dc5fa4c7383de313c0f38c4b006200ac0128c1918b211bc2338c6118be3acc0e08b7516fe03da636c1bd0291319e13b828518a2318c07a84091cb1319644e86dd0c9d310e1448f6f045a2dbc625460787de0dfc1f042ff808e0df407383f100ca1b5c36e86c3066a3ac4622846318c23dd40df8c4f010a077413f86070c7a03e417f8148988309d461fc57318a130f60d8806105be30c431b8de91bde00441124c31801600347c94c1d852a28b46264bff84e20a241458c4d18aa077c16f8bfb844a36cc63642ff834a069c62282ff18a92fa6139824d05492f7e27c81d696eb03d462e8b7501aa03c45fa80f518ba31245ef8c4d017a2fec62c8be904512fee62480f117ea0694042805f01ea317406a80bf01761d1c237877318c2186c3128deb0d961b7413e827f18aa318c2fb8e3709e92fa601880bf07692f7e04281a504f608cc76b8dc91f7a0b741f983f518a631546308c6317a30db47414b3788de2cda5dfc1a918912ef61f98e3e977715dc6284bb58dae1b4c324915a9743023c62d83d918ba0f245a38c589713019c07880d28843069c13b86ca84fb021413e8636828f051c2108b8782aa314a0a3c153028d2e1613a827b18a239946274b7f881217dc28984f4828f2dd462e814718aa0f0c62c83ff06660a646314b7587e224be1f7892b98b224a63028c5a88430fb4593816905f20bb41788c55028e31741f8838f18b1051e624814700d2317c5ba80b7017a03d40798c5117ea05a41b082f50622313411a892f125211f4210892a96eb051c03482dd0e922fd40b482f5189a2dd45bcc3c118b12dd605480b307da0fdc1ff8c5b18c6023c0698293051a313c62881df046a2dce1108dad00f12dbe1198b5b98a60bd46264b4f87123d225a3c9fb01ce0e041f780951cf92d062b98c62967f1b4c6ce4b3d84e209cc13a8c4f1ee6313259dcc51046e03a413c8f75054a2ce61268c4e966f05246224b3587ea318a199c3fd06663182599ceb1079e315a598c0e300e12cb6074841c965709347434b2985ea314a33fc27f0cfd2c961778c529627370c6234b0b810a3f42581c2dd1603313c7a28c46958f08d45fa8a87945a0f6462e4a2d850614f41ff80e912062fd4629815d18be312444e86db0e02156a4fdcc5f13ef0574629490381d20a0c11a87ba86670fdc1f88c5b18ba023c199489f9caa311244acc4710e3068c624485f9eea313a3dbcc4903463d1c623474982a2314a39cc53d06fa0ffc1d946419e4611d231cc3231ae1189e1918097033d157606985690c723b1a20dc55313210c2e5158a870652296a15ac2b514020cdc51842b586620cbc4fc42ad93f628b2133c5cb1455074606f81d084bf2c541b08b1882ef12f40bb413d827a33dc13b8cf8827b09cc13e8cfc80fb038c660850c80b303946ef400180b200045868001056601f41898b8080fb01f403380010b22165c12f815d02a22d0c5c58b570e72005c2338465061e2e1c5c781c10279097e0008b80827b104409e40af974a2d645cf8895168901f600081571701000602c80af0b5a0acc00082dd0626303c03e804b029604c40ac8b61030640b40d2857717a6039c283864b0cca1b7444e841d179e0fb41f785eb17a101f62bb82b300020b741898b49049601f45988ef10c5a198c0c58059181e177c5e9825f16c2054c816851d183a192c0d0864084bf3bc431886dd0c5a198c0c580d906260694325902d078e2f3c0b2c3f1083501f6159800105ba0c4c5a48059181e177c1338b9722622ff41ed902c80030164159824b000201ac2bb81650616303c58f8b0701ce069403e815f160a))) (q (q (ReplayFast.packedGroup 6 0x72c0148023015a034c5938689189a10b406a81ad18aa018c6238083014e282c2d18b850bee31840d7863d0da21c742a18c5a970b02b41ae8b1385e2314a505c5f306020d7233bcac718a63b1462841cb8396086462e8cab1891072e0d68c550396314c17887b683970fb43448c4d00c6042c6238083014e380431e87010da2072c63186770816282a33bc10b188e020c05383ed0d123134031863d0da2072c62d8c6307da020c05380630c7a1b4470087010cee124463084111417316429e855a8cef0fb41f1838106fe2c4c62c41cb87da104c20a840f18b2318438e8c5a835b1a2462680630216311c04180a7035a072c26c867707da104c20a840f0c7a31646308c5b0da21c762488d5c8cef00a401180ad01a6072c26c810b188e1a24626802f085a19dc38e8c5a8cef00bc0e58a0b1832316426c810b188e020c05381ad0d123134031810d021e00a401180ad01a610b431e86d10702018c0568b2707c612345c285a30a8a19da5c2c5f109ed282e0e584d90216311c04180a7035a1a246268063005e00a401180ad01a610b431e86d118c2282c62d84910ac30f8c1c085609417311c38ec0630a8e19de33b8c4e885b10b463083fd0ac3306462c442d815a306462c83f118ba10b42b184f489b3008c01480ad01aa0864069840918b9072e0858c47035a1a2462680a701f2008c01480ad18c6282c06a821901a63174202840718b2318429e85e903961c742b041cb843231742038c610806316c24880a91b8e1bfc0b984d903963122505cc630216311c04180a7035a1a246268063125618f43688e010e02282c6308b850a7a316430283c118b60eec62e8491072a315a5c2c5e9014e1582505c92b005e3aa462c8c530d12313429e80630216311c04180a7035a18dc6f586c302a2282c5fa492b87fe0fec4954689965200b411740a7814e09c41acc02d0451029e626827518a202b4014827106b22e245fa828118aa008c62480d3170a317413d8c4f0506318c05980a7005e00b45938d7105620d4c78c82d10bee2fec630810f183231148c88c5886b3008c6268b8518ba09ec627827518a20a0462a828318c6029c13880f9015a2c9c20a8c6118820d741ac82dd05a231241af836d0a8a140c8aa83010d123112620c2830ada318a5c2c28318c602b42048b8497f717cc2a285a296eb17e42cc854896df06d43db82f118a92a2602f83f3043218dc497cdeb1cb5025601883b50c0a0fb42088c5b012a31822afc1a9177902561e283c90776317c5fa8c5709fe0dfc04a8db086b70d6c2f3855e92430a0c237853d17f51a962f38c49034a0b7406a80b718a20a5c056806f01ee314c1778c5518ce0d841a186a51bd61bde7b586f6912f06c40308219112e248430d8deb1b9604e400582ff18c6050c62c83f110bf09f442f4921843201ca44bc0391ede312a17fc3f5050a18da17ecc55034e3122174cc5905d214f462683db1ede317c62582ff1b390ba662c837d07e20ec436186d71b39016e62b8c5906fa0fc4032808f043202b4206857318c6312402d806701e22e2472c8e5f051631346278c550a7a069c544827c80b7023c206857318c6316462b80ad164e2fd444b853d189a3dbc1448e591ff6312c02d8f75202208a4627802d00622dd417482fd1889225e1f882191a2118ce1f784188a37037c03940778ce23704364861b0762002403b424d977e08641ff806504fe021405a86cb0c7a357c30d86c9049a14f46268f6f2022312c16e803900e2310c622846f16c604da126c08504fe0ffc03282190c7a1b24365861b1c8a1d02112cf75189907c6042824d1b4106f67e283ae819b369c43e40ad912e3174056851b125d02b644b8c5d034231240568c55037a06e40e08c451e9631840668c5f08ca04ec5b7864e819b18cc64040ad912e317410c81f10c662fd40568c49019a313403181a1050208944908c44844b03346268063112e317410c80ad03420a0431b8def05be0894008860a815b225c62e82190a3631640668c4d010602b462381b7037206ec6228c5518c230f423283c718bd18ce44b8c5d0432033462686330106000c0058c47036e06e46228c5520163b9a61fc62516df1b746ce4633819a31345b78c6318822dbc631889718ba08640f880cd189a06843198235187d2dbe44b8c5d0432146c62c80cd189a018c0d082830c6e37ac72d8b138776315a10fcb4118a108660738c4883e3146c62c81f107922fd20f8cb13019a3134140821f043231545b781f09627146c62c80cf1626399c62b4b13819a313403181a10076396c589861b0436372c36580830016311c09c81b71889282e03980090761146e44b8c5d0a3631140db8c47010606840668c4d00c6312407381bd18aa0a04490c1bf177a318228dc89718ba0fc40668c4d03423124073851b08de31840e081bb18aa311c7a5828105be327228dc89718ba31241f880e70e8e2fd44fd8c49112e31740738c65019a3134505851b124131ce3a48bf4912f225c1ec8bf4912f225c62a81bd037207046248c451e96318406f83cd0782315c62c803b20163fa244bcbbb18e6311462480df036e311c04181bf18c203346268235019a31341408063034215c46c38c63112e1a02639c0cd189a31cc11a8bba98e7033462681a11f7a03845dd4b6f9b5e01e2589c0cd189a018c0d08d9f0106) (ReplayFast.packedGroup 6 0x28c6308359051e313c04280a7051231442ba810f188a018414a8c55036218f4368823f0d96197406880ad18920d840d88bdf09dd08fe0b58c470b8a3164246849f0eaa316a0e5c40d026f127c1f54113804600a405680d50432034c2038c5c8147028c6268113052a0d62089c0a3189a00b411f8c550226171462c80f9021e31140e581370c92028c62681b308de05ac623811100c2029c0168de904fa313c14783b3045e318c18485c30bd221ca089c5c518b203e40878c45039604dc32480a3189a06cc030885f02d6311c0898b270aea314414482f68397028c62682dd005a08aa051c49118a2171462c84d918c614f4199810f188a06cc23780a7015a072c0518c31187a0b7433e43338b8a31640878c4501f20a1c1458c4f18aa0b7c19e81368397124462881cb066513662488c51021e31140d985c518b211bc05380f9051a136426e4491821e31140d985c518b211bc05380f90aea124463184dd87663742248c575021e31140d985c518b211bc053853d158e0b421d9c085010e313c2a38c5a8667043c62280a70366171462c846f01f23742168cefb0b1e0eca0bac57118b905ae0b58174835b05745fa416b85a2318c0b58c4d021e31140d580830b8a316405380f9004600a4056828d09b206b406980f518ba0fc46298f610c16318416e82df17a231520d6c2d118c6043c62281ab0106171462c8061014e0fb420784150c7a316c63086c9035905d61688c63021e31140d580830b8a316403080a718a215d4199863d0d9205d4207841518b631840d6c38108de0eba0bacc510aea043c62281ab014e020c03083330c7a1c0c0b58c4d035a0b7c62a82dd02ea0b4463180ad1d2231841ae85c518b2043c622846f035600bc2f384dd091a12441f58c5a8667043c622816b189a06b416f8c5505ba31440ba82d118c6171462c80ad07fa3a4463041ad98a205d40b58c4d0b8a31640878c45035a31542b7833317ea1d0c624456f98a206b462a857505a2318c0878c450356020c2e28c59014e03e40118029015a37a4237846718c2317c7598b7f13ee03da0d6c1750aea05ac62686890b8a31640878c45004600a405683ed07e2034c62e80f317ea3f6c62441758aea0b44631816b189a043c62281ab0b8a316405380f9015a034414c829318aa313c16f8315035a1a240ba83fd091a31842b784f685a305ac626810f188a06ac2e28c59014e14f41ff82d10cd231442ba8a870d522fd416f867718a919a616880d10b8a31640b58c4d0a7a043c62281ab01f202b4143828b189e31540ef8bff062a0b7c49084670e9a1aa46308c5f0cd208643298c5d1fe605d2168c5c518b205ac626853d021e3114056875110e215d41688c5105be19f662a867d18a521c62e28c5907fe05ac626810f188a06ac0418061014e38046d3887118a22b1c5438ccb19062fd2438c10f188a05ac62686a918a60b7c62a85c518b20ffc0d580a70106018470087010ea214f40568fe08d5317143548c588ea3171462c83ff02d6313429e810f188a06ac04180a701f20b7430582d18b8a31640878c4501f2008c01480ad01aa08640698c5d080e100c630875118b505ae016816b047f15d47fc8c5082d705ac168802d047e1a22168c5c518b2043c6228023005200b405683ed07fe0ff41f88c6318c2317414b8e71045e034c16880f3022a2fd422086a51b1d1c762fb8d8e8d530ffc344c10f188a020c0d580f9014e182a202c40518b919f61b683528cef0a2c1488c51189e15d411a8b0a8c3f043c6228023005202b430f45c5805e17141da461f9d6e03d462a8e5905be31322e2c10f188a029c07c83ed0822102c2028c6118b631740d98087043237442028c5d0432043c622806107da104463081b3014e102c62d80870d96186c2328c5f07720f1c62b8e5b17e915860388007044115160d28c48867b36cc43e423f85ba08aa0d6c6590d5219f432a8def03be0b7c11f8221053e0cf2087c10f035a318c1468c51052e31342a2829918aa15d40538c5302a22fd403c861f1891151611a8c728397086464d41ad8a8a043c0d68c5105123134031810b188e072c04180a7125618d43a48bf501be31222a2c10b188e043c0d68c51051631541438c4f062a0a2462681df014e373412141ad835a31340168c5305ea08aa0d6c1ad046a2b1c5fa842d879231620d6c92b00c615d40e5810f0216311c04180a7005e38043438da7035a31546c38c48835b03441488c4f03be332c0d641cb82162252087c02f0396043c0d6c3b518b1043e0878c630cee00a401180ad0396034c06a8689189a042c62380a70a7a0ffc2e2410f8cee00a401180ad0396034c06a81ad18aa1a2462680630216311c041810f021a029c0178b270e3a21c462d8a0b085a168c2a2835d189e0b740ef8da50cd237bc6e686cd0c6e090c0b78560941702b40d68a0b18a921c62a18a0b0b45171643885c48e3b00a401180ad0396034c06a81ad18aa1a2462680630216311c041810f021a029c0178b270be617dc2d18c61035e150c62d83f9092218f436885608cef00a401180ad0396034c06a81ad18aa1a2462680630216311c04180a70cee31641dd83c10792315c62e8bf5007608d46298c5105e20db489b8c490346146c544861b18c21b2c2fb8b348cef06b462a8689189a1c7433b8c628e3b00bc085810d021e)) (q (ReplayFast.packedGroup 6 0x2520e8cbbb18ba3144066806d015a089c0e883f507de318c62d828d011e034a0e8cc51168231440e881db189e09ec5dd8c5d0432016c5fa805f03de076c62781df18a631440e880b105fa0a2c1b685730572318c125867e844f076c627827b00b62fd46298bbb18ba086462880cd03a2017c1f684110826318463181ef16de06cc62241ef810a218a0edc05b17ea076c629823318962eec62e821918a20334036805f015a397c0f784110816104c1b68c6118b6318c6248c55010e0a0c0d38bbc83b72eec62e821918a2033403681d1015a314c11f8e5f044e0fb4208840b0826312c6308c5b18c6076c0438d510506369c1268dd6847f314c5dd8c5d04323144066806d03a2016c5fa805f015a313c042827b0cce37bc6d3823f0f4a034c1f684111c023184126cb6f18d2311211fcc4f010a086402d8bf500be0a341458c6318aa0bf417f42279776317462880cd00da016c5fa80ad1cbe35242058c5718b600ec03e40cd8aee31640e8805b17ea317410c83f1019a316c35f8e4a844b0b743db8c4483e309f46f7887c819b0334056808f1cb2313462e8c5900b62fd42b98c63050607c41198c4b044a0acc72782ae844b016c5fa857318c6317414181f10466312c59382250bca0994105422580b62fd414181f10466312c0f78c4f049a31841f8821903a21d646888c5683df0a1c7c040cd98b207440f785e3019a15cc2bb8c6318ba08945c68c4c844b092c1f6805b17ea0a0c0f882331896096c62781df0cfd07c602d8bf504321eea066c1d10ae6318c02d8bf50aee317410c916507da017c0f88c4d1ede312c629836d1892315406681a71a82313c3b98deb04f907c602d8bf507da0a0c629836d189231540d3860d18b610346308d9d0bd2393436d41ef964e07c40f7916483e3092c0e883ed164e15cc63185e504ba09946278c4b03ba19fa0f7ced118a507462b98c6303a2313429e8c590ae6318c1e083bb18ae181462e83f50432016c5fa8c5b06fe0f8449786ce83a3326c7ba8c4f015a15cc63182890fde074462c805b17ea3fec1268c61081a153a0e8c289012a10120d6c2790c6d016e216805b18a22cf43a48c4507b23174624821913f605ae1f881a508ce05ac0078b7080b731245d081ad00b6318a0d6c3d918ba312405683c9035a31645a38c5a80b70f5462b83d918ba31241e48c5905d22d1c630805b18b506b6207828d171105ae0d284670379050662c8c4d04ea019410c83ed005202b45168c63081e105462d8c61010e0e045df8e010d9618dc6d3861b0d860ebc59b846305ba317c2b08c80826f318c20a8c6100ca08641f681e703de312c6278273177e07c204ac0950451044e1f7841e818b07440628c46821f404407a8c5d01f3314c066c2dd05ea0bbc622889718a902ce11a85751bd601e2053cc450362227a052c3ff04f215d40528c4f010a029c6268ac70f75029e62f8227201a315417a8c4508ce06c45b840a584f215d40528f75158e3132052c7bb0449028e6248bf50146029464440a3814e02b4051828d1ce1029e0478c5b07ee2de2052c0a9016202b40358c4d0e863f6c11a82dd18aa01e4741862106be198c0eb84f90149028e6248bf518a2028c1f680ad01a6029c62680cd01661a946a683ed015a13d2059cc5506c22fd405180a90166405c62587051a822ce2066cc4917ea0fb405680a30bee13d40568d4c814f028c0568fdb18aa3534052c5f707da13d2051c297053231347ed8c54805300bc2e28c5902d6311c01483ed07fa0fdc0518c60805300a462440a3826e316a014c0a50052318c1d980a318c2044c0d6810f188a029c07c81a51ba100a60518c61014a044c0d6816b188e171462c810f188a029c07c8023005202b40668c511cfe317462481a50e8e2fd45c4840d18b6021c6e840cd8b8a316417b8c4d0a7a028c63080a5022606b40878c45014e2b1c2a282d0814b06b417b8c4d0b8a31640878c45014e08fc052830918c614f461e8c5505160a446288c4f158e30743338c5d0ce21b247b1873918b613c462b40a581a206b417b8c4d014631842e28c59021e311407c80a5043215d462e8c510c3e0a34143814118c6313c326853d01990c260d682f7189a043c62280a701f20a641498c55189e06c416f8e6a847f06b417b8c4d014631840b58c47021e311405380f9093e316c043823f0612318c14c8c5503623942184c16b188e028c630849f18b612340d682f7189a171462c853d1ecd08fe06881ad014631840878c4501f2029410c857518ba314430f81410c8e1b3411f41ad85ee31340518c610b8a31640878c45015a119c62f81ad043215d40898c5d18a20344289861f051a0a1c2778c63189e14f443e8fbf047d06b60878c450a8a0bdc62685c518b20cf462a81ad05160a4414c8c51189e318c04281df0a7a2b1c72141ad835a0ecc1848c62835b043c62282f7189a0ccc62982dd067a31542e28c5908ce317c0518c6100c2029c05686370c7a37ac3558359092206b46288bd106da0d6c63141ad846a06b2248c2f7189a05ac623810f188a0184053802d1616375c62781db1ae23d146258f5b04960d7c6d18c5086b3086c03c8c808667043c62280a701f20cca19ec10f188a0bdc62680a701f20b7c199c33318c60ecc3054333821e311405380f90c160c262e28c5905ee313429e883a85ef) (ReplayFast.packedGroup 6 0x9362d98de28163158c80a40a989021bbc3788dbd0cc20ebc05880a903a5090e1fe850108c60ebc4258480847f100c1f5422f842e37b428d42298c9636ac74941c781fa071a113c3f91ead089639685830a65088640e86170a7d087e18f87fa843304140be41f18a9e103c63f41ef95ae2bea0edc4e302ed04de101813705b507460e881db182e08cc66c41db846e08c460a41d199aa304c11a8cd0835b080c15f8de282eb16ac6a9416f8ace3aba0a3c5831a9d050611e831682730c8c0cc413798ea14da087c4bf0a3903e62da85b315a903360dd90b6818b0acc1b840b3a30610a406940ad8c86048a055cd5b21f9029e0e084f4814704141d6407d81ca06b203ac32106e9016e0dc81948053039c76a400d80a64572005c00b001a313413a8283043d003600580a718aa09dc014400b8016016c03e807501ee00345bc407d8016003462c8075017e03d462e83ef0bd6316a006c07d188a016c1f883ff07fa317463180a318c1002e006800b189a029e5928075017a08b2005c00b00ea03540568c5101560d7c4b3800b00ea035402d8bf500e202cc00180a68157002c006807d188a02ac2a280a6816701f42a28c44814f002c0538074815701f4622807501aa016c5fa8085010602ac6278c471fda19ba056c00b001a01f4622807501aa016c5fa8c49034a19bc62982dd06da02b40428083160102b603e8c4500ea31240d280a781aa016c09b8bf48017003403e8c4500ea035402d8bf500be08d41198c511896314c07a836d18ba31240d2800b0d9618dc30d86c31cb6029c62b8009000a182c10d874107763162005c07d188a31240d2808501062c0c00540a780ea035402d807317e9003603e8c4500ea035402d8bf500be31540d8800d18a202b462682df1dae029c62540ad801a00a6628805b17ea043c03a400d8052016c5fa800d046e08d40628c4b03ce3132006c07501aa016c5fa807d188a31540d8800d1f7a3132006c02900b62fd400680391896079c03a80bd045d003603e8c4518aa06c402d8bf500be01d406a8d9f0052315403e8c4500ea02f40428003001a313c0568c4b03d20314059861b1b82033480b8c4c819b0b7c11040c580ea02f402d8bf5046a08bc62640b380ea035402d807117e902b6014807d188a315402d8bf5046e02b462682df0f2102b6646802998aa02cc6268c9905ba01f462281b100ea035402d8bf500be1b2c31b865d0c92033403e8c45036201d402d8bf5005202b462e80f5189231446e183610189033602d8075082e03dc02d80f917e902ce16e807d188a31540d8807501aa016c5fa805f1f7a3b5c11a8c4b18a2029e00586cb0c16186c0028072801701d403e8c4501aa016c5fa80850016313c09c8d491abe315c3108e5a814b140c26d407d805202b40a48b5b014a01f462c807500b6029c0a080f6814f0294628827500b62fd411a807d18b200a40568149028e01d406a8602814b00a40568149014a2c4c62a40a580fa316401480ad0292051c16e80a5189a029c29e8b40814f01d406a805b17ea0a0476b8c4b1892069c02f8d1118ae35240f88c4e814b00a40568b29029101f65c3807c812b11f423f8a6e80fb016c01480ad029201d405f8b2702d20be4176838e80eb01d462c80a500fa10445df8c6080fb01d462c805b17ea033404a8c4d046a029403e8c4503623154056806d1e9a313c13a8575014e188c34382a51656092c6258d4b076901f60ba8c5d00ea31640668095189a09d402d8bf5046a00a4056814905ba029c30d8dc10442001c302807d18b5029e02d8bf5019a025462682350aea01e2052c0a500ea31640668095189a09d402d8bf5046a15d40538c5700760eac0438928814f02940668095189a09d402d8bf50aea017c053863700ea31640438c5b0816399a053c05b17ea033404a80b318990296052817518b902960b78c61019a025462682750aea016c5fa8235014a029c62a807518b201b41fa83ef18c6316c0478eb282eb01d45bc416f819a025462682750aea016c5fa8235014a029c62a807518b201b405683f308020fe462e8c6318b60a646ea40a5805202b40b74075814a02c403a416f828e0522052c095189a029462e814100b62fd4066823504ea15d430141418a7a15c46314075819a0254626827500b62fd411a857500be0504631853d07fe20ec03a414182ea02961d480cd012a313413a805b17ea08d42ba80ad120605041f88c63014a313c046829301a601a462285450ebe04da052c095189a016c5fa80cd046a09d41f8890318c60ea40a081df014a315414c81d10a8a3114769808b011e311c62d8381016619e4367824302de0f8a0e8c095189a02141f8805b17ea033413a82350aea04de02f8136814b025462681df010a0fc402d8bf5019a09d411a857500be029409bc6cb1665029602d8bf5019a02546268275046a15d45b981b1044902560668095052e435404a828f189e0a5c63180cd0aea016c5fa81371896314c1e083d7014a316209bc039046e01c4311868717d1025603580ad012a31746ea8c5b012a317403580ad07be04dc6308407063a15c42a64137812a3174066857118c62efc13c857500b62fd402f8ef90c361bda04ac09518b2033414d805b17ea02b47b58c4b007208dc59886230d0e2cec11481370fdd033662880cd177631740e88c4d0512))))) (q (q (q (ReplayFast.packedGroup 6 0x131c2fe817b06da1e640e880370a0606a41eb91af19e606141198cc280331e843d387a302821f4c188815b0ffe0d0c073806b00ce09443cc80190bca2c3c58a809b84622c4200cc1410192031c05c806700460064012831f2332026a128c14100da01ac03480671da20db458c8b0516222c1c58e81b105020b7c07d83f10ec6182a04dc09b04922fdc128876c8fff05040358067161a3b440e847d38f461f460348067004600647d947a78f461e9a3a2c8810e890d0e3d188730196031c3e884f5004600643d3813100d601a4033815f0f420d0c1eb8c2a8687179c1eb814106be01a40338c09181a308c0d280fb046230d41b68c3b05020b7c7738e8506851f463d18873028201ac03480670f4e1f440af8043020217f43d0836d07ae30ac611823118691f463d18fd48f4f01a403380230032240a3d1c83f10e604043d188550f4e056c3e883d70f2d1f460a083211fca067a3d3c141064217940358067003200941078b21176e08cc5d247a382820c840358067003200942f2820f172e2c5c1198bae8f3301ac03387990f46300c1188c048f4708cc11b8c928f430064012820e8f3301ac0338c8f180208d4648409f8606027a3cbc1410ac63c1a3c9cf9d10611e3e25d8f268d7f12341f54533891a05ca0ccc1991ed206520a0c7ff091214cc0a086bf10d905062448533210a05043ea888710de216c40a8521086216f42e98c11057e38ea0a0c489091604040219085214a16cc39a87330d3e1e3c3e8886710ae204421885d3057e183c28f811f02823c0a3c7c7c10b6612243e98533a10a1e9c3c787a10f461e5c3cc8793214a16cc29084310ba614ca3ffc795102621bc4098867103616cc40987ff0f91206e43688138d7e21cc41a80250032083c0358067110a1f54152847d0e7e1acc40d8813225d206e40d810100863c141b1481380d6019c40948858b7a21cc41a806900ce1ffc443881108fa365c7534813846e08c461647ff907e1f4e0d687fe8d7f22143e9888d0b6a172439a86bf102521ce4358872925f0c8c134492b847a047a494c47d09b10b5e15e82d69243148409b49199b5e1512481c13102c121ce2458427227114e623d8539096e21ca450c7c71d4e201244fc48902cd22761938850912f21948cb489588623f2243ec06b00ce457a439c47b1ddd21c611b8c2c90d712fc57e48658b6a16dc3f3486380ce3faa42fc3df1a7d213e2618460909716b48a684530add2076194881d1f16429238dc71b109d20ee2f08378837b17e41ae400f96e2003c0de449b893610341c947f3824e1172220c43514e110fe220843f00651fbe2fd84f68f770d846e747b788f611fc4a247ad87ea10723d2c051041d09ee2e785d314b9077e0ef827b04811e7e29482470a95045622081148f23023480d477188ca15123b4c1b912591d7e56c8af68ea71e7c2e34751a17e2464100820312d91d3620a85788e93119c1824747832a067c25e91608e87021413986368e831d5473083048477382c11d47399566154c4c7472f840643dc608472986462372382c5c309c217f2381c5630bf11bde2e885d313691bd60b6868883c716940f146f188fe3e72368c32f0da11ba6266830a8d33080c45041638626058a265c329058a172c8238c8b0e6a1cfc0d480fb1dda1a7c35986491a861a641b18661010a09cc0c2886b01ca3fbc26581d2881f103c1f546db858a0b5e89282d68da30d947078e048d7f080c3b546a98cc219242a246a5947612d4460468986521a6233fc1cd219919f651a847f147515462a888c08cf32ac446f8575152919de4f488b5039a26fa338c18521990c2e1978752856b0ad4185466f87b215e2335c10d18d904b656b8af0824f049c09680328ac3068c2b0436783460d9a334c03b045d05ae073816a8ccf039c44e464d87ea445a323c32120a918ee1f88eb08c3f098c6c4461781ae1ba20cbc2b3032d0cfe24588648447118c19f41b7830a088a0c0c1b7030118360778ef6891f174c247460380ce461a2f7c5a91e1116062d585808bd712dc850445b8982116a2f4c5ab2221171618f8cfa8b1f12f48a84583895e38822bac4b7216507a6105820f03d21fca066c49f019915be02a8d8a8ac3036454c454583561dc2048c24f012114d619191668a670afc7e3451383723d3227ec36b0bc913ce0da85e90c750a5614a822c89bb16fc40e44db89a22af226cce071fad10de159828919f5048621885b508fe12cc2e391970e6a1ccc39e86df0dce1c2c5ae8eef08e610dc2848045034a048407386431d19124621c86c688970c846ff442f839a1eb2216c4870ed110a608b910e883f169482044058a4214fa1fcc32721350f8625f9176876716b479b4211a1b20842062c31f01890eb628e83cf02c10dc61b887ec871f112c3f643718732429439a842f0e650d6e0d481a70ea50d662748ec6867b02146f943159a1a0c5468a43338b523c7218ec5b71c19050619381408613174c162872885fb01041cf866b01250bde2d5872f0bba1c5434a82f685f3154c10387110d1a0bde37a853485db147c2be8f9f0a950ba61978da91e361d4c39f84fd0d664332168c79f1e350a9623e8fd6851f0cbc2f74289841638ac10742878d0a153a12dc1c10bee105427a825b050e0c840cf85710ae644b2143c299038238e213ec1a503a5096e25e84c109e5) (q (ReplayFast.packedGroup 6 0x10d43fb44098812274c23e89d490370ca4344818510b9168e1cc878e8b1b16342d1444194ee110240ac203216915fe808857f0af1204e47c890d04022572408c2bf13e9201606b8804901716ac8c947ad863e450a339c0e90f5919ae2d9881c8123035c04841478af6051a052c3f3014916362ce858c85f70bec33545bf8b5619ca0f8c1f10a9508962d38224844316fc110450b8b9e142a403c061176920160208ebe828f17540a3442181ca1082014c1a9005102960d480a48fff09cc59547f78b5642ea3bec5d30ef917f645784b1138d16362d085fd0b1911062208a6e8fe704ac26181388b073e747968e8b0b051fae7ce8ad28eef1ddc49847db82ce1f6c63647a38f4623623f3c8af096e270a3f1c11d16b9102623f90a8837b101c20481bc8fb705a4081816688c30e9402a84608ebf422c3af47d98b6e16cc51447d59bf242d44fc47d38506157a3c9d0ab0f251f468658a908f631ec454847cda12e41f23d2c5b30f491f268938aaa8f8f27ac4ec47c1a1a227223dcc8df096e2a523dbca5f096e23323d9c937096a226a3d8c4b711b113ce20084f28f4f24c425b889a8f4b16d42db8a1c8f231e44134476982da414a2fec4e10ed217f23d1c4b115491e860ff8fb08f330d741ba4253a00604741298692816704942e184bf085a121c05947978b6a16cc4f0434f80a245aa0a2c1bf061d04961a7856b18e104560a2812502291d163db87448f2b12fc20a8f108f272b2423e8ac0812b025453c847b14e51e46724826a885b170c1a8842c8f0f3dd47b582688eff2b745798f3d15951d7e3af8ae68ef707dc2a64777896624da3b6d0e912251d9e05d90c2886f0c7c21b476386a20d3c211476182c20bc40b44423884610ac0694745927e11f44a0472b869e034a38bc4f5037612a2387c2690f4a09aa384c0011b691c1e2d884ad099a35ba108c439042105fe082817e85a712b416944df8ba6433a021c4b90085128e25b8f2082f3137c1f384a2822b05e408a46f1869237fa108c5ad04211b9e1a380d28d0b1344494460b8bda435c89945e3857a43fa2e5c4011b4115be2668fa68ad308f4176402380463f3a080c56302023c0a2aec3992031116e2d691a285a711f416943718a4216cc2d283708203040402e418d97f20634428442d89ce17f20ccc4c308b610b40958487109e147428b805318de06622a1c2b7055e11ac89440a181da028200cc019109514fe00c8790887f006421f453980321fca291c0190add049e00c81268a270064289428780320a1a059c019016505be00c816e89b300646ea400d80320032255c019169d126e00c855c891f00643d942ab80320aaa238c019230111ae00c856888d3006478b4457803230e2225c0191cbd110e00c8f4c86d3006472e43438032353217fc0191d650bce00c8eb6855f006415740d38032034a019c01900650b8e00c8d4485a7132426c42c788d21c5a129c6e316b909461488f0284633bcc87780a083a3006419084bd0ac6321c2f285910b260d6478185f90a92460424f82b70f7a450c3b387d90af101a62b184e100d2031c33d859b0b86047c7a2858c838b080c29082bd217641920a0c34908950486298906c823300648c18d4d20ed040614881f701961c3a02ecec300ba047a065c59b0726126c76340c9803210fc2358032818f12e4270859f0b32128c2a18068817336148bf806d864e131c33d406b80321a12034c4e10bf1019e066854880bb149c269404389c2145a013c4310665006600c8794804b0c841bc4023898e3ce200cc8730032008c25d8745095601a40a08311097a00943fb87d510b61e1c035886e804b20a43e090b10eed008e439810100d205041888043003220d41af802500461f543e387b90f9a11fc2e587350e7a1b7c38586f10f923bfc264853b030a0482012c0cb018e01b403384891fba13bc22b805c804720fc43980190bbe42140348141062203240808043004e008c01284c710aa17f42218865064e0b4c2e385a30e6a147c08c85d101720afc24741198fd6214c430880b08620c22064c141003221cc0808069062212ac41a80c90fd6214c2db847f0b8e35bc39a84170d1a43f43cb87b08193050400c8873098a040403483110086177c2f180cb018e009c01180250ba213bc221874510ca17f42e3832706da0b4c39a887d0b461a7c0ad851f0e8e3f9405c82bf062e46343a940b9900a1f6c40384310a4501a600c887300d220fa035c431023a41ba034c06b04a612240a081011d1e21942e387350dbe01a403387d102be12f408b8793114101ae0a081011d1e219441a847708fa218c3e482f30fcd006603480670032227c00c85ad10e6050402181011e060da42f2405da11e0f7200cc873106a1e8c00c87d30f4e056c0a0804302021e8403583110e8a02e406484b500ba21bc42690b10f91017602e885b0fee1f5408e904880bb01743f187c71f62080c42b405d8b9a1ccc37386970e761c6439a86df096a16d46b681c501c6017421890b10a723cf423887610f7200ec1be887902320fc430d8deb1a22180410d8525058e0b8c17f853e819305041af87870ef61dfc2da85cd0862225c39a87330dbe1b9c79e8473006e1caa05cc0b90f0e1dec3bf85b5096635ba05cc4b50a121c1c38486df0e6e173442d886f209a1f52035c14106be031c03580670046) (ReplayFast.packedGroup 6 0x321c15781d106422dd42fc83e50b221664432811f005a007c7af874686931f343f5877f142e1374523423183a201d42fd867b0b32134c42b805c804b008c0508c6b09820c842f285430b220d341a591830049076e10188e4832f0d2422a40a180460284061c5631f2e250422a40a1804602c405081970462076c43087b30185076e0ed88208463028486d823110c2242c2c489088463028486d819703b608c41008712846325642db85ea8187159447b858911e90286061802309ca0d2c3b480a106d6065c01187a70f42081c11847a191ee23fc449825311f9139606187a086d7243c050c023014216dc3c582308143065c1b5820301861e840118427014217dc77440a1884e0a541a680c313aa02841b682af19de335c63c8d091a0a13940318283010203742af8d068f43150c011476987c21b8427383428463030c2b1854304620d341a5822d13a60db41578cef19ae31e468484e5084a018c14180d90102341c2af8d0486d7008c0cb81db06d617aa2a1c67b09ce150c3a6c4271ef513864ac895b12d2258c4b082c50a421da21b5c563141617f41d984e113aa0dac33d45eb9c1a1c4c2e982010fbd076e4fd912513b1065e01180b1032e437c0ed88611246162448e41db8fb2272c51e85c9057e1cd434691031315065e01180b1139624e443587b1032e1d340ed85eb132e094c4c947698b4a11ec44a474d9176285c1298a1a8bd720d43d041db91562384473847b0f41065e4638a471e422932012c2af13a5008e011887511020c7c0ed8025032e0d1c2d68eda868f24f45588a43152a080c8a24197804a008c0ed88751102065c11e8679043e24f446f8a431552080c3b44025910217ac89d8593063e0acc0cb8455004a11b41228347104917ae43a80231102214c16cc7b911be290c54a82531541076e0118ab482f331ac260817903b5008e01185eb1102191c43a8197047a3e5c1598e050e6a1a7c346874d08aa0c9c148883f1da60bac7518555123e27d42bc820307ae0f646cb82d88f332c845e382371749008e4408197047a21d42f580230566381439a869f0e9a11541938df71d461fcc52b8923148e11fc42645eb8f3222040cb823d143a381439a869f0d1a21d42f5821f10b6247c44d90831269216e43a8881108e3eac40a831113e917ae70287350d1a28b42f5891f2006226a2f5c847040619f42f588c08f33287470287350df21a7c43a88810b8a065c11e82451f560c4442d88fb0f3222e43c788730fba28f245cc8fb146615d446387dd117128ce52387dd142d287650e8880945b28d44238930943b11541938fcf142b131c860485b9d76216c22a4875942a2742429c5ad10a5009689d84c1063e009403a8269052237dc1ae8f0b10e9285650a88808047065c159831f004601d41938291068e3f3c41284c7084a1fa250ac2b3063e36fc0cb823d1c0a1cd434f89a70fba26c2504c2b30e99241e18f82b31b7d23ee51287dd14ad008e260831f032e11547d583271bee3c2c0114881942a23ec50488810aca20844834a0991f62742389c1470e26383247dca151412203c47d880f108e25ca504c95f1412381439a87112026273250acab5131624e470287350d1a272c8ab8a3c941728cc3f34a09927223ec407890e8f9344846ce47c18f9228cc3e0484d80ea0c9c39285550af20f5c1ec8295109927ee2a989d9102a257a430c8611271129e045808f094d21be4378aaa93ef2a7423e8aac905342ac414480b8862202a065c0cb0a911d361908dbe8987130c097819e89eb13d4770874c8f330c7c15985c5032e091477b860d01763dec3cc49eb864e115229cc4890a7127a639a90db0b4a32f44d849e18ae628524ecc55312dd21862a988fa805b00bc01688610a9608fc8bd8248875b145c0df83ac83e3091c0f8472b86a21caa4eac4270af10e46293856307223b0a4e9c563084615e22fac5f50bee04624daca59149211e452849998b6e0b147c64967932a266423c899e92bb41ec566494588aa158c4a0c34b069a24fe2118f0690e722e443989f88457154c54d41f3845635040f9811e92071d144a8894908f2250a47cc5d10ba625da128c251110f158c4438f02872f0e5c01948a18ba2174c51c489fa2c21a6c0dd85fe8a9b152c2a6852707d5225e2758176911b0f942b68548910f3af42fc488580722cc2269c5f109a6152221fc16f0a950e5e21f83969103106c55a48658ac6219408085790b32459c08f4865820208fc43247eb96ba1faa1c8c4d307d617fc067839090fb16d42d98adc8e2715f438948739442062450d4871806208fa080c563020217e2437c553131121b62a9897c83b7076c06948678b9e429a1f4ca910aa6260a1cbc3e9072d21962cc88608f5733c43d5484f82de213a431caa1140e0cc453047138b4e1c4a430d1530a9113262e885d314a907be70d8aee825b2b5c0f7812d09922b9242dc0bb06b9215e018916690ab1d1c1ba4853897e358a427c54b0a9a023c035484d909a30dc61282351a012136689887119e90aa613a80e1046a0aa471880709097037c0eb483f81a2379241aca9b08f62a42419ca3909622302418c5b30b6a29f2338d1750ce21ab22d1ca09140908962e487350e6e1c4411245898ba60c72228c58908a109b608b85a2811b0234044826c904b20cc1b4882501a520a68568a8e903b))) (q (q (ReplayFast.packedGroup 6 0x47a126c3990a6d078e29087f683b7081c47c40c78d6a398a059c5b70bc6010a036c06d008607e44728a0f008607e4408824c80db02cc0368294816701b44dd89a70b6e172439f86b30e66351c39d8e09008607e44e684270c16243c4e88d3d05363dea036c06d21b6010c0fc8147134e16dc2e48735219e257c18f869f056602cc4e88f7b1c5209ac4d8823d058a27ac18b40b3939a269c487881f136101b603689a7139a4294118873b0e32109c4878f070aaa1012036c04303f242f44e640438046010c53388d901662aac0e690df139601b40ed8ab5153611f44948851098e0fe2036c0430046299c46c80b3155628340638ab5039a437c54d847d125201b482340c78aea2a440e6906b085e421c08b84cd08ee3ca455240b3808602cc3d887a304a6031c0edc0430046299c0ed89ca8167010c4e582530086078c55a88d9107202cc54888352161094e02189cb03c6010c46c89cb141a2ad454d84a315220b5c08b8f150f12158c06541e38046010c53381db91b238140348a3c818f2ad42e180c68197167c065418d91ce0a3c46340c988fa422205cc47d017101a639a873f0d1a1a7c3598670808703240218069031a20840ed85d306e21ecc4fb903283b71a94129822504da078a0c6c9b121b627242e9902b138901a60c680230192010c03482a103b60b6419584bb05a6170c1aa83650b8604947818349064e08f475186a10d3e1cdc35790a51b0a2ab21b2ca3b1e0628fc193904b21490d565178a631e0605b4534832708ea35e485242d394da2ac455481cd05a50cae02185ad00d2008c19583550b86049464385630bca3c0c1a485f906a209746b4849a86ab01a40218cc90b86158c781832d86b20d441b487630af10cae01180690bb60d542a98ab1039a0cac55482d385a62a82195ca43008645040e682bf109221142e48fd320be1cd439e873f022e1a3438586b31e5230441b28aa108ee0cb419589290a1e133c81d435594ca29b451785c3057e158c78185f9064e131c53085b5054a24a47e98735030a1d9216cc023119a235c46f85c30ac63c0c2fc8327098e234c2ed85b508fa184c6c68d6e83b70c9420d85c303b50a8601180c900d226ec45789d11392158c0e68c71064e0d943588737217106362a980c90086008c702838b0e7e1acc0c68e050e7e1acc39a86f90d3e1a3416c82a10ce22994531818914c10b661508d93022e0b9a150c5db145e28ec0e68685146d06360c689ba84a720cc1aa85d1147103264358043808642bc150822504a603244e189c913d24202150c2a1008642bc034802305b20e4433c85c30ac617e426383e514be2a3c0e6892915150f9685590b0872326ec4e889c31392170c23f838f839a227478142d98aa642bc46688d711be230445788d108fe170c15f85631e06173483685f9064e1cd439e820303fa131c7fa869f0e16142474a8ea28543010c8578023083e154c702873f0d661cd434f868d07160e440c68671146a15d451d418d939219fc4d840c99042078c08e8930808701a401180c90fce1edc15087b905b212c425b8a8d146a1c14021832708ee063216cc5db11822344802804308ee236c1c78bf88543381439f86b30e6a1a7c34682a1096e19c451a42a19c0a1ccc6a385b10bae169446088d1057e364c15084470c1d032603483e50192089412982d903c6047451a85d31c1a16d454542d9938626c42e985ef1389094e46088af11a2174c0f18449206503262a984a70192094c16c81198b8610b42b18c870231094e3e2825313a103264af897307d203244c244a78ef2237c45482538b8610b4129445b823a0b6c298903687cb38143998d470e6a107c2a9802307160e441f2845b0dbe1a344d8909914690f9670287331a8e1cd4346853107ca116e50a8fb487cb26c48338a348723297c4dd9075145d0e2e702873f0d661cd434688cd118222bc70c90cd20e6211c6fc80e50715031e2d68439018e16321aace0d0b7e16d452742a1a0e60cbc2b442538ac6046609281190bf1076e2d687fb020101a61c881db054216dc2e487350d1a205434f802304a601a414a42a1934e080c4d389f5057e093450741db87220a8450981db13a10a86011839106260f942d88e050e6a1ccc39f868d0d3e351c34b86b308b60cc440a87230bda44cc1b288af0f861efc20082a1053a070c36589b106aa1a046a1918f0ffe340a22dc391134e211c4fa43e58722008c4fe85b713763de440a4391923616dc01189270b921cd434f889b121e3f2c40d891e86d7209c48f43498722047a14ac9bb134e272445785b7039a172442e873d0e7e0cc438586b313a2447405c42258b4a08942be857b1975094e4dd89a7115e26c437a89c6843b087434142318aa6257a0f1c1e30af6161c7e941f78a4e22320e8c5b909b5071625c851c83270a14279414181ce157a089c37f0225032625b8252814316ac0e2402d894e0322012c59b2295008e01180a10282008c050802505663e5c3238075069a11ac4a040258046158c01280230142321c0e8845b1e0208c4193834d06960a544e9836d0aee0abc3d281f70bf200b42c881171d5a13f4450819306d60d244308e0c86931e941a48203040213821b5cd0919ae31e46528cef1a0a341c073808100c21f4a1a4c7a50f9a171c39a87330dbe1a5c1a441f780ba10340fb402d869a) (ReplayFast.packedGroup 6 0x2ebc1fd8d1907e2071469182790ce605ac61786d3194e000c01b803908421b2c8048c9519de34540d18103060233141c48523093a028a0e2c0191a3a0fec68c83f101ea31f41138d1f0012309c66d80ed1a1e014c05f84ab0a36000c26e8d150bee1c740e280a689bb017c21084dc8957006468e83fb1a320fc41138d1f0012309c66d86250dba40a21fdc2190776345a10cc2271a3e002461380f518fa336c00c8d1d0a0e014c0b283e50c4a1b742028d1b071a3aa207accdb0012309c01a82271a3e014c00c8d1d0a0e146c30e86250c521b7400c8d1d01aa02ec7f18093083232541f780f4821703bc64a4009844e347c02980191a3a035405d80eb18fa336c28380091a2e042c0c1818b030e325466280ef0432031e68d848d07de031c1ca410b81d631f400c8d1d0012345c1138d1f19b6141c06a90251d4218c2004c009077a3462004c0191a3a0fc466d80eb18fa089c68f80530cce1b5c36a86c30d9a18a47f18c95021600241d7838188ce0a8e0a58ca6821703ac63e8cdb1fc6325406a80bb0126042c0c18273830e123410c8cc4844f0f6c0f58c7d078a346461380191a3a0fc406a8f510c2d07b663e8c27006a006468e83f101aa083431586cf0dae106427c8d69091a042e06a80bb1fc6024c3aa810a83d7014c1e2816507a2345a0b2c0eb184e346406a803b00e618946f586dd0032347466d80ed1a1e0fc403280d50a1a107468d84f9019a331404181a300fa1d0c255415382ca1892029c0531a42006468e850319b5014e69081531a32014c63e8cdb0102019400c8d1d028207ac00c8d1d07e60fec61380f11a1e09cc68681ed0dae1b5436186cd0a8e346c1c08305044e0f8c2378cc5091a060465341eb9a4607ac68780f1184e336c00c8d1d1b3a1b5c106cdeb0c2d07ae04080650032347413c814119b5014e0a98d191a420a8c68d80eb184e006468e8d2103d6014c68b41eb880a1b54366860680a7346c0438cdb01da343c03280191a3a014c25d8d0c80a7014c07680eb003234740f584e104c60832270cc27183e221467741eb8c4a1b740f542a3803234741f980d5054610720f5c0191a3a0fcc0f542a399b603ac61380191a3a0354270802882a734840a982a31a36139463e84e181da1382272cd2102a60a8c68d83fb184e03c4270cd0f04f209cc255cd230a8e34321fdc0191a3a0fcc06a8ecb0c2d0a8e00c8d1d07e607b436a86cd003234741dd86071a2d07b600c8d1d03d7035420c41538032347469083f302a631f407580ed1a1e07ac6138cdb0032347406a802980be1b5c3698deb0052000c03941eb80322cb468e415399b6020400c8d1d1a420fcc0a9802900be01fc61341538032347406a8e628217325407ac0ef1a3503ce0a98ca6803300642b88d2281df060c0c38cc5020a3fc206dd0211989006607a8d0f04f203cc613805f01de31f401a808119b6035428d861b0032348420081a90d95006607980ef18fa336c00c8d17184e00d428d80db198a061c40240db8c3a18a430d80f51a1e09e40798c2700be03bc63e80350102336c06a80db08421b2c68a81a5194e042c04981831eb9036e1ff83fb1a32222c68d401981ea343c13c80f3184e017c0778c7d006a020466d80d5175e0edc68c83ff0796146c30d861d0c46108436586290d0e34540d481a3034a34846628ca7003233bc06d82570386307c151401981e605a408580f3017602dc80482fb060212ac1c481ed03d6006424e910c89bb1b4c81442c7840e0b1c79f42a1854245c218bc29b0d3a0c5a16bc32304de09a404c82d689b7110c29f87ee899f12fc3fc44c38b760cdc2b744518dc6114225dc273028112e62d58cbc896f037c6db43b1917a047450c4077806e30ba00ac6bf02e5001e1ff853d00ee332c00a800711060ec212dcd5904b50dc61b8896a89631e74258878d21da25aa258c9530f1a2682253c5dd218a383222dcd7f0d59111e36f868d0f5212dc22d40c5888e0312251c73503f21daa24dc32f035a1b44839856505d63f3c30980e5035209fc2e544758d661a543518670888f1154189442f9e1a2a4a214c0df00f1059636e8164884b204c48689bf03fe26020f7c1ef0ebe2b8220fc5ab1fb1106e202912b07290d4e05e80bb06a510161f78db087f3372c6de846f07fa2d8c7f443e5807601cc43c80df19bd0e9688681ea83df1d7c0f743979a320ff4690415f9d82057a1c8c4b70fc50d0647889f1023a2b3a0c4c2bf0b7212d42e7816d086a380c0c485550df61bf438f86a30a3e0d021c5c11d12850dc64ca811d11590d962e785d312f504be26885b91e821862094c76d21d208044b2406b8f1e04bc094806b072d0c362e7830c86ab27b481889da868f10943ca85788657170c08042e3830a387216cc4d523090b5e123802c83e3117c24886c7074a167c0f882e285a7026426142c582de24fa150c7c10eed09462cd859f04a100b625e913f00590a56018905c850f1ab4214847482f301b40bc802304a63e3c159807506960d344e9417980da05e40118253201e0acc10f807522c21fca0bcc06d04a60acc0118075064e05e4143855505d60d1c4e84287a01e0c84159879f041e026402a885482f3403c1908f9505661304181834f0b2a164c107843708da00c43cf8247012e159c143817907d509b62b2897484a7082c011425184a2)) (q (ReplayFast.packedGroup 6 0xfdc0068d17000603bc0a58c270076017c043808900a6060c0c78cdb198a037c28d86690346186c69086cb080e06fc13880d280a7013c0298e4101df346c0028003194e0f5c1e083d91a3e3464613846701de028c08540ef801a345c01d8183100a31f40c78cdb198a246428d400d879a001668e81531a3e03d40068d1702a6347c68e8cdb000a0ef40a58d19194e119c1f881a5014a1b4c33340a59b7a372c1d780130275001668e8cdb01ce02946908153184e00140b88c7d0c2e031c0b38625037e1b7407786331a3500166138d1d19b6039c0a98d1f0306031c63e818f198a068c32586630c421dcc677800502cd031e0738ece800b040c0c18c27014a34840a98d1f1a3a014c5d7818f032233140d1864b0cc2197c6f586530a3600140b9848d0e42187c10583a51d6a1c3a052c1531a3e34740528183018e329c0a58c2719b61f2410b40c7814a060c68e81531a3e06cc23280ff184e031c6e5813b19b6001411740ff814a060c68e800d1a2e0ef468c811119b502960528cda818f038c1f984ff1cc5029668e8153001a345c0528ca702ce0ef468c83f9167d029668e81531a3e13fc0a58029984e36740d480e70dae1b640148deb0cc6185c03c8773109631f414e8cef1bc2343a006c1531a3e34740638d2109fe0fcc66d800d194e052c613803f90f2189436e8db0801b06a407383f309fe119401f80a509ae12340068cc50c8a1dc2006c105001a05f420c81b90dae201c68a8649067204fa006c183031e003463e403f81ce00fa063ccdb0732054c68f8d1d0a0e031c653814b184e0f746b3848d0836181468d40c79a3a054c68f850701ce03fc0b28cc5020a06ec81080c702f9059607f81651a3a054c68f85070ac231f40b8c0031d75059668e81531a3e141c0738ea10cc903fe0d28d1d02a6347c28380530306192c330865f0d8619243298629066a409468c8c7d0822063c66280ff1b8605c43b7848d09de070468a8ffd065229d20a9c153078a34620a9c3d119b634740ac8c2701ce345c095c15310f10446073850307f2197413e410b9d7631f2083c14b184d014e2448d1f00a634740888d171e66042c68c83dd0702041a085c3c9184e21e431286dd01ea10146aa8d1a820f12240888d171a3e014c68e8445020e34641e48c27021621e2083c1111a2e122468f80531a3a111431d81070d8904462448d1f00a63474001845307aa0eec6138d19022231f43638eba8223185c31286dd021b199c66d410b8c42041e379848101eb141c66d4053879a345c0298d1b06fe111400184891a3e04ac75d8c7d00820e7c35b86bd1b7a189430b8c270786052c68c8749194d014e8d28403079a111423b8f3307d60e4c6aa837b08b2346407a846700a6329a07ace9918fa346468b83d90ae2309c691861707fe186c6de8eb08147222430b405399b6090c6b28d208033092c12b820b19dd002606e8bc50125000e07a8c7d01d6309c0768d0f0012348466d80191a3a014c686800304c6307c61f842880a7017c04284ba8007000c05e81f5049100fe37f86d90839003688c90248013000c00c8d1d01aa336c086800d1a2e01fc61383e50076186c30e86210ca218a43318053198a002481291af03a631f427c80ed1ad2343c246836102e6345407f810a8013003468b801900fe309c1f286250dba1884331800319b6043468e80d5007e31f40768d0f001235a427c867303ae348c1b0871d1a29002601f8c7d19b6014c6628185192a000c083800d00121f5c2448f3280a7003468b801900fe309c1f2861b0d6a00240018d1d017604440be902100a500fe0068d17003201fc61383e50c361ad40048cdb0006347405d81870146331468d811102fa12341ca4009801a345c0018cdb021a006468e80d503060024662803f01e203ac6878c7d0082409431686310cc61b743268d2304b634541bb836104ee20640ea86110a0e0fc468f8149878e346201fc009198a060c0068d170006336c08680191a3a035461383e50076408c30d8621235e31f4328866301da074c68784f906c235a468a848d05f605cc07f8ca68013060c0068d170006336c086859d0b42006468e80d5017a2ebc0048c2700be0f948118deb18fa03b40b280971a1e1d6c4458d0d1a360fbc3a140098306003468b8cdb0032347406a80f101d6343c63e9025001218bc31886870dba1934691825b1a2a0d84153400d801a309c01f83d31a3d00fe0068c2701d631f40018cdb017600fc0c18187125a331201fc00d184e000c66d810d0032347432586650dba052401f83850cce34620a4c0191a3a336c001810d0c96197c314800d184e03ac63e80d5012504360d381a51a2a042e17d8ca6807f03ac63e80030b3a168405b8baf007e00f46778c95020e180a006c06f001a0f440b340a38316042a006c06f00be336c00180191a3a035405d82fb021a052468a82cf014632540b48037077201cc68c861b07e207b4076800d1a1e346c04384208147000c05d810d02920b3c17d8d1519b6006468e80b700ae053c61084571a3e346c04383ef0146060c1d1865a8147069c00c8d1d0c9613743308d0f041a03b463e4053891a014a004c0030b3a168405e8baf0496093c0044053872a346a004c75b1a19000e10c8d17044e347c0048c2701ea31f466d80191a3a141c0768d0f00be014c06a80bb016e) (ReplayFast.packedGroup 6 0x309c3618d21007e18ea01ec3f11fd211bc32786c91d6100561eb800c80270f44006c00d0026005400ec3bd1a2d005601e818300260e34205801d198a013c69081af000a325407e8d1f1d2618fc32880148027004c63e800d0092000c04e804f1a42347c68c800d000a325400e8cc501fa060c02083d51a2d013e0028c95081a0074662801318fa013c010804907d6309c246836719b5013e0298d17002631f4001809d0306336c0028c951a3e007466280fd1d26190c0d182291a3a01cc0df804e80a7004c63e8003175e3b943ac8f311ded00760098c7d0006014c690801d03063bac810401d803a347468f80531a42103424f8c7f1a2e001464a8057194e03ec749863f1b7a0cd404540878d761b5c333405780a6021c6904053803a347468f84ff00a6336c0d480e70f92074a01ec013007a31f2029c01300a631f200ec01318fa0074029c183007b38bc006401d80a612840098c7d007a348468f801d02ee38bc3068cdb184e19a468b401d8006004c63e84d900ae027400e817a80af014c0098c7d007a348468f808f227e336c0d48089001a09c402487f10066092c12281d90f3e3434120867500ad02262808005192a0dec1c3838d1a2e346422484630151014e01e8d210806347c0028c9518fe35541f58d171a320dec66d8449048500f624f81bb039600bc34d40139a3e001464a803d19b603640c58013001234840298cc5093e13c468b8449010e329c3fa84f90199021e24f818080a7336c0098d21000a32540c580091a3e03f40d1804f037e01cc3218e9300a6345c32f84f10ca614ca039c661010d004e0068005192a347c06c81a90316140400481d3079e198468b86c3044601ca006c00502d1002668e80dd000a325401e800d1a3e002468b8449204a0bf43158013015900260048d1d19b6031c04440099a3a001464a803d00123462006c00d029234740028c95007a00261f88008801b001464a803d001a309a029c005192a061407e8d1f00a63a4c0498c26810f000c26c8403000a325432a8e8b010e343c225828b0629021e0028c9501fa068c32a8173091a000c26c80571a46021c045cd551a31021e0d1808300ca0ffc03e4057851a0a64687804b1a29014e0028c950346192c68e80df038e345c278848d06cd013e002825480970394736404184461b04749403f88c611bc0798d1e8033001464a81bf0376329c66d8cc5030a09f2002c0050032013c01f8ca70206010468e810f0296309c04380568083109c002403f80a6346401f83c11a3900fe0458c270096014c68c80411a2e00fc1fa8edd1a45022e02983c91a3101ce1e18d18809704cc0298d19003200140398c27009604c41e186e080e7013c037816680af1f5c63e40538082013c68f8019000a13e40298445097e11640848057194e119c37586ef1b7a372c1fc83050a8a348406d8d1a80af00140298041009e3ccc68b801909f2000c8388cdb198a052c613803b01be01cc31086630ac2042a029c04f1a3e010468b801900063aec63e80531a36015c653814b184e201430b80a30c36118c35a8d210eaa336c0df827280af014c68d83f70032010468b804f1a3e119c75887410d8a12346af854502fe3312029c00300323aec63e83a9009e347c00284f900a6329c2338057072e336c045882d1989022e354856080a7013c68f80411a2e00640a58c270c2e186c6de82231a42085402940578032013c68f80411a2e001427c84671d621b146af86f30a8a120c6628043020a401a020c04f1a3e006400284f9077634640458d1d0c1a31f40208d1b00ae309c30b80a30c42118c23386631a42329c0df8cdb0ac23cd4662405781160f3c68e4041809e022c68e83cf184e00643068c7d0776346402b8d1f0c2e186c3108dcb0cc61bcc02084450262040c0828ca7198a119c2a24041809e347c00c800509f21bac2408ca708c6040c0208d2081170eec68c804f1a3e006400183f101161b5c3698deb1d7631f430b8c270296329c66d8467034a0292045c3bb1a32013c0868d1e81130ef461340878c2e189436e86210cc6035c00c800509f210641f983ef1a42346c020d02100823312027c48b000900fe00284f9007d00665d78005003231f4001804f013d00660c18089184e336c00c80c71a3900660438cc519b6022461380191a2e001404583cb1a3d022e04580d7030613e400186170c3a1884314866303a6085c0d38d211a2a101c28982f31a1a0244687408799b60224613800509f2021c2b0408999b603bc68e80050032345c04481591a3e060c27c83bd1a320fc415181a504fa119c052865c81df0064049c3cf1a2d006600c808981b2336a043c20d0cc1014e662800509f2185c31086630083158466d40198032329c0c18041001a041a00cc0050082060c27c80930c5a198c13e8cda801b185c06b8ea4800b00340c1800500a631f41ec8577184e343c00c8356810310241aa4053801a021c002400d80063aec002800d07b2309a006cc7d01020014029800d1a2e000c037805f0c2e035c30d8deb1b7a0f5c1e08d1f1a32088c69085770ae2343c691827907fe18dc0d084d909ea049482b405381de014c0a78d1e810f3a645d78e9a80a703bc0a58c27001a345c68d837f000a0f0468c83f700a631f430b80a30c36118c35a8d2107c6101c0df8ee280a7346c00283c11a32)))) (q (q (q (ReplayFast.packedGroup 6 0x69c13b804b0cc602d20a2c351028a426a084c5511469035e06b85c90b6616d470280b115c5035e0e385c90b5e3c0c1938c870b6616d43b1894710fa20c43cb8f7b0406042406b41c78b9216cc2da8e0515c506f60de8a46838b082c02141bd84da26ca0dcc9251246005447b41099aea1f9206cc0d90af6161c6f14083810604220dbc0831229010604180408357020c24d41938106064a03ec08300f9050604181408347020c1d541a1810631a20c8c0830c11063e041863c816b020c05a418b810618d20c3c0830cd906160418da0830310542fb80a680cf0c8c25e8f4f20b6164c03385f882ff154c17b417d95522a9c07c8aa5016205e2094c023032e082a07ccaa514c628e44e382bf01f200342e18125190e3c0c1a483270ec608f418b8f7a81f3271c07c85c90e6a1a346fc81f90086109c7bd812900020c0a0bdc5c90e6a1a346fc8a3882ef1cfc8524121823a0b6c07c8f78820f13a427582ae815b02b44e440fd8716245a042c5c31421020e42080fd0e6a17242da8083010a20243cd88690f96080c82940fd8d3e1f0c80e8800812b154c4c64033887a10e421d8167020e00ca006c17901fa05dc04a82a1024227fc882873502f605e42d28a5f13fa10c40068a2f061214bc295877d137505ee07e817914c905de0bc80fd00da0054411897c824305e453080fd80da048400a817702f603f440181f112e503f685287330d2e1cd429085b300da060c00a80fd104625ba07ec69f0b4a0ca46a18689231e0c244cc81df086a195c07e417b905e07c44c24177824201b400a898d107a07c2090c0151052173439a87330e7a1cfc34b870b0d6604844e489a91386269c4d88177139904860bd88290b9a1cd436f82a1140a281c4fa8eef09720afc090417b9052173439a87330d2e1cf4385873f0d6605ec03683230d3e1a3485a881503f20daa0bdc68d002a26244b7898312e6257c2db8b0902ee463c40a873082ef1a7c194918f0f6a350c01f821d06c504d62aa84c705361e7c016c323097a0b5c1a7802c805f0ba427d8fb4802b15940bd802f002a0a8488389cd0872157487a40158aa600542e6873509be1c4c100890a805f154c86d802e802b05ec0bb847d116205ec2a9840908be04d400a417b8aca27220bbc17703f2060c02141778aca154c38984b5139105d61a286e682e3059c10741699c5609ba0b3c0310a52091c0b2408d841e02320b2c54b081e153a098c131139105663e388b7071e270205bc0bb017a02dc15b89d282a72d242f2414f8b9e00720a4c4391cad04de2e8881c803304dc00c89de826f080c09b413f866e088209dc9ad023a22ea09cc2ff06e904de0ff8996826b12b423e8491152d04c66fc8a3a82470b8c29d41118a4220541018c76821f080c16d813708a21a4a086c5ab02ea1df42ee829b03f21a8c8b9826882171c44101899c805f00bc02141098b6a171c39e870b20a241fc268835b0ab2155c88f85088097069c025410786460b4a082cabb087d040e191914281a3033c06840ff895e3b6207ec1ab0edd03d627385f481e7166426940ef8642215206ec3231049034606881bc81b716e4218832f051e186428587570a56462206cc5a5094d035e3588d90818f2be451340ad8ea628ea055c16d147502a61a88368814b08ec6fc40a383f2010a04fc4270a31027657682031299024e42f8548812311d42ee402b8056006c63d8208811737e451a40899ca6395c2bc408789ce04941a14077876226ba039d16508d9015e3c5890911ea081c48e40538ea225544d181ff13e1013e2588b9680932c145878bfd164101062dc84d1086211e42e785a906de009c186874b10ce18640d380e70dda0fd4142891508e500fe0e7878122d900be0fc87128053086c001401d8b5602aa00cc9110402258a00ac3990449004e2608042801b462c15240038006336a002c1231fbe06da001c0031a36004c1fb83ef1a32347400283b71a2d001600680031a36347c0028c95002a309c01b851b0c3a1ae4224837f073d00560018d1b00260fdc68c83ef07863472009c00d000a05a41ec800d1a3e001464a8d1d0a0e004c03b8c268027003468f8d1d01ce001464a80131a320f5468b80870269004e0018d1b02260072006c3d107ae345c0068d191a3a039c1ed812b184d00360018d1b0772345c1df8d1d01ce0f1c61388790c4a1b7428640098e2e13b2001c00318fa336c0028c9503160054004400399b6005468e80e7000610340144003807e336c0068005192a000c68c8d55111612341e38cc506ce309a001c03f001a2ebc0018c271c5e1fc419180130a221792009c003184e1fc41258e2f0306012400a8d1d07e2019401f8cdb01ce001464a80cd198a04e404180fd034612f427781c11a2a36ec68685471ebe348c68782850f75000e00a8d1d07e2004c68b837d00ca00fc2638cdb01ce001464a804507be2eb45d888791a22186c6de86510c7616f400184f90a0a0334662808301fa068c0c2874f02e63a2c30090f3086a0afc2928d768007005468e80131a2e21e4310866307e2019401f8cdb01ce023c0028c950006006406982710082331424f81cb09ee00bc235889e8083020c0d18185096d00fe66d80151a3a039c014cd210352140c01f81d3030638bc014403f8026345c00686611bd621e461381490026345c3308deb10f2) (ReplayFast.packedGroup 6 0x21c5478a3b0262400c34c4087805a01b406b87350d1a01cc0438093182224c2049ca35010f00b403680d70e6a1a340398575010e229460888c8810f00b4036807300263c0c6438125010e0d4421140878b6601b406b873f0d66006c7818f7b064e0a6c1b18899035a22fa039c01b005a008400989c90ac63c0c64385f9064e131c0ac85b30b921cfc359807300da1d8c7bd829b06c626ea039c9c913ae19dc8cb4067918e01160518df8805b011400d80130ac63c0c2fc88870522017400d8021008a003400985631e06221c14887d90b921cf438587350d1a17e40e08f531ef6105c43b84c7054212f43e68f310a1200b2022c013004201cc0338f0306a20c9c643812501ae1cfc359801b008a297c1b1829b13a5019e7818351190e158c09284bd06b2019c08180d2808b004c7818327024a035c39a869f0042006c1a4823d008a11fc4e48ea31475011603980130ac617e42638f0306a2049406b873d0e161cd434680210542011420b84070a1203740fc8130808b006c00985630bf2131c7818327190e035c39a86f90dbe00841508f7b01520a6c1f68ff5088220c449380f9089a113c2498045074228bc0d689ba80e7004c2b185f9098e3c0c1a88c87024a035c39e870b0e6a1b7c01082a10b4a1dec20680d3010e01cc386849f0ba6161451d81bd0cfa113c2848117082e06540768f7a810f00840098f0306a20c9c2b185f9024a035c39e870b05420fa42b1877b081a006c26384ef093e21bc23f8509082e3dec14d8e271fea06544368117146226fc08d8a7a80e7035c39a85a5012500860398013010e035c39a8021024a10b4009918309820c8c06e83031f2a0004069834f012e0a22043d183013e006c2b18f030bf21534273835309b5008604f85a5004220ac40687ab0e190086092842d0026460c03984c1013e11a406980871ef60cac07685e10041024e38680930dee076c2644073808601cc10540938b4a1c3406c86f6810b035c39a868d021101ce04f80131e06460c64385630bf2139c07a805d017a110a009c5910b32170c04980ad010a02fc009830300da006c4df89ad13be26dc23d892b1611004e05f801b0126027c2cc85910ac6047c2a484271ef6082c039801300860fac2f280310a69021604280ad0126027c2e185e7012a11ec0be85d1095e03cc07f8565130903fe23d8997143608ac18e40f3810a02b404a847b0126170c2c8830300da239c50d8a4d023a1b6a04ac0850126170c2d78591012a0c0c036804303f2328c3ea4095810a170c04a80f31f622832079c5c30126027c04280951f62276407940958b32158c2a4811f010a02b4049809f0b8616bc2c881f90026179409481f900860f7c04f85c70e6a1be404a8aa501fe131c33d87e910e218e204ac5c70e66081c47c90e713b214b404a8985026e261a094c7d1095e43a2079c5811f62168a068c68b216902b6049809f0b86034455b8ac513b6286456680ad1285034606880930b8601b426085911e620fa404f85af0bce05f42e485d10e6a383434690c9206a168a068c5c30126027c2c887d1142e275c56185d111ca0c740fc83e900263cc40214093811a02fc00d80930b86297c0068a170b32047c11e8b09148d024e2e180bf001a02340688093003610c42e19093143629ec0798fb081a3170c00d8599023e08f44d689bf161226da049c2a1011a02fc2e1800d012616bc06885c70e6a1a3455280f30fa90446021909f117503ce0fc80430b86166408f823d0b223d3c19180f312f207fc0dc40f396122832068c5c30036444c2e1801b0b221a3436f844f023a29fc46784bd1e6210943ea40938866006c2d785c70e6a1b7c37c844f1556299c2cc80d113be158c04940d1886604742e185990ac615241ef8497092634fc2638a1b099638b433d82bd224502fe4e780859566021449d8ab7015a2a7c2188a92815b02842ea8110811b20a4217407b88ee0a6c037815708ba1d1404080a50cf900961b687da8037006c1a6845504a5006e00d82528043066c41b819e803702b4190802500f602341a5801b0b32416c2f985491f2a08fc26c84030556008404b81e90c8d006e046834b00f604a40568321004a03440b3801b0556034c01181071dea025c077407b80f61152046c0ad004a023403a82ab0ada07dc2fd80f30bfd01ee056808d00f602fc2358f06820f403c011408d86423e5200dc01b011901ee05682ab08e2025c07b80ad06420de40ab807b004607a40cf40ad838a010c7c78944805b1c6c0984025804a00b40cb821f015a17c41088042815b00940cb8cc9020e02b423b8f33079a3dea056c197202a05e43ec821f013e075438d80ac83ab40540bc802d013e437c012901502f21f642e3873d0e16065c6648107098e142420b8f7a832f00b401284c7013e0a8402181f904a6065c0bc87d90f9a02b42e3873d08aa1c2c2fb82e4839f37e47d889f8805b12f4190802509d613a401682531f2e416c23584710bf500b6012802d00ea17dc25e809f0d4e164c2a480cd0f5a094a016c2b104a500960e7802503aa094c05d872706420aac04b816900590756012872708e2123c2ff859b112e11aa012c3e7004a0d620e7c7030b32010c55d85630cf6047c1a589411eb1072e2de880a821337e408441458b860512054cc71015215e20e3c5c3071d069e103817e8097)) (q (ReplayFast.packedGroup 6 0x17842d685791cf6155473c857f1eea09a400f803100322c3c5d18b95173e33fc5c98b9700be0fc417a82ef16b22e6c0d887431bd60e9c5be40198b5a12c40098018800f001c1e28b2107822c7c00085df0bc216b4586851d0a0e00941ba825f14e900961e283c10bbe147400085790302003a003c3c1000d00668228052800f00041dd83c512e215e42d68c190286181414a8007007201c431286dd0032240c2ef8dfc80332fb42868bea801f003c1eb800f084e16b4046800f0ae22fc403c8be507fa01845ed81b500022f1c13b801901c2017c0078bf30326020429e803b176e068c7ba8025006d01862c88079001e109c030801900be000404185710bf2021c5f88bc717ca2fcc20080e104f202545b5846f0366025c75840958bbe16541788f47094a02b2043c5ad0119020e2d6800f084e0234040c3cd17c101e61e0800e80c3003c21383d70b5a02345ea4019801e006459085ad084e023200ccb2300322c1c0d9800f077e0f2c58e8b1b08de0ff475886c51abe43ac6058b0480332c5c591800f0bbe16b40aa814d16422c3428b8b050a02005c547846308922c741db8b1a801f0064007800100c225c403c8b6916d60f141e88b6702562d9203cc06100f20f440aa8bcd17ae2f4c5c08c3f10f101e6000806112e2003c5f68bd517e20fcc0a6902f16a6107471e8c3280c300640078b0704b22c8200cc00f000215e400c81f91cf6018454f85ad002601e44ef8ae105a2293203cc1330aaa16b400980790e4a2a8203cc5ad002616442cb8327061e05e44314061800215e400c82951832082c1258e7b00c22fbc5918bc917ce2ee413a83f1046a0e0a030c061036611bc0008be317862c745d9807907e609d411a81848033003c00085790aaa17842d68019010200e47ba814304d2020c258801300a62a142378bc3046e2c72041cba708de2e7a040c93b0b5a004c00085790aaa3ba449b907f12790066499800100c2003c2bc85e100723dd40a18269006e0f4400c8b0f17462e9c5ca8b93173e2e744b881b307e61d0c361863a806f00043cc400f800215e42ef85ad08ee145401b890301b202045cb8ba7172a00e40d984650afe3dd41778143027a2e8c1f980e9001e2e7a040c477006e16b42ef85150002240c04080490af20a5460c83dd10b20e6454e8017124101e60008082806f000403c8037010725c40748b1480f3177c23b8515000215e45b48bef00f22d4400b846317c6104c1da8bfd052a2e8a03cc14d17a500de2ef84770a2a00dc59180830db2198c043403780f200dc27f80830dae1b646f5866310f21dcc619809501362d0c0a68b56813706a442540958b5a2f344478b96806f2db42ef84770a2a02545eb8001179205341888b550afe00dc1548bb8812b11dc2d6902f14e901e6000835f00f22f245b68bd706260bc45c7836117b901e62ef84770a2a13fc4e480830dae1b646f58663010e16b454782a100f21dcc43c8c3305b6043c34a8af502ee1852043c5ad09fe2a3c4e48b07162e05345868b0503520474325408389fe0fcc20e407b8276285a02bc5df1ce5013e7ed8b60808f11ec00b40398072011c58782351721011e11b809a8073000458a8b9504662eaa012c0010bc2079c01240358bc23dfc0218842800f001c58d8047161d0096387820a800f00ec01c8b9c8003009401a8311000e17841b986f1190a057c40b8023004a00d41888001009d009600380dd0459001e01a80570bbe44c401283c50002082c2b9807b162e000c5e78bd9172e08cc003407b806a015c2ef9131004a0004105836d02aa008c10584b101062e445cd82df16b10096000820b0aee15cc14d85910b5a01ec01285fb010e0364024890517222dec0bc8507018d015e01a85df07b20f6c7398001041601ec04a80350002082c2b985df07b239cc1ed83c90b220db40a8815700ae17ec057805301b212c41ad8b8a812b16b40278bd502f21f3203dc31117aa03645cb4057806a0db40a883d507b20f6c0ab805700df2dac5c58bed176e2f6c5f28b5305be039c14083f1036d015e037829b0b5a165448180d9010201ec05289b480931f344ae403593c216b406e85770092004c04a80010ae6015c15c8e2709622ea416e80f116f62c3c5d18b2f07ea020c01a8ba50a0e30ba04ac0010415012600080dd0aee0a6c10580570572389c078833f0ece15cc0248327012a03642128ff509610256587805f16f62e445d38ba317520a0c0a040498b5a0a8416e820b0bbe16442cb85e1060e434c187814d033e012404a81c501b202044b3895d15fe05fa06ec59322d103662d680811206224410187cd15bd020e10584b1009e2c3c5bd815b02aa020a05fc093179502b6096800d03dd025e364818e812b2e2c5db8bdb174a037c1408ed6809f082c0274093855a003415a40578e120c4c2d6820b172e12c42128057002644d402983311795021e1058bed17aa2e945db8b2117e6038c1fa836d00ae08cc02980390506068c19d8bda81072d640f08b4480e711f40414021865e0a1a009c02d0042006c009808700e62a3c52f88e1159607342d98f051e2501ce00d8021010e01cc0168093012a22ec47788cf114619ac46340958aea047451290a315e5024e0438073005a00840498a3b0aea231a049c0d70e6a1a34039802d0089021e039802d004201b406b87350d1a) (ReplayFast.packedGroup 6 0x240038aa9154e00b416e800503320032002c009000e2aa4553802d002e16dc41184450306279453f899b14aa0afc472832913323f4c1028d9b1e2603ec0024007954e00440038a2114aa2bac40f894a800f0004553801100120034181800712ee003c4b24007954e005c008802b135626f4018829f0402001a018c913005715945534011954e035c39f86b30e66351c39d87190e6a1a7c16e85b1002e00240c18031006a25fc3d789770da2386489e8fb5035209e407284010056062c19e8653002207940b9916e806b2a9c06b8031006a00dc39a85cf101e43248674037806e00c400b8aa7007225fc40789bc80732a9c01b80310b6200e43d789770356259201ccaa7001200dc0cc8014806f00c455380d7006b1cd43468017133629fc52a89e522ae37e415f8018806328e455380d70e7e1acc3998d470e761c6439a869f0d1a0b742d88009030600c43688e19227a3ed407281a9053609e4200802b047a24bc0fc8df9138d00c600b8a6280570cbc8a7831b0b160b3416581730cb2371c3808187016a156c0328540804b381439f86b30e66351c39a869f22ea41cc3688fb51c3244f40d7827f01ca100419e4017802e2a9c55281791412002200bc253154d002655388d5138e002402181f902422a32004c009002e01b406b8735008607e44e3801f8d1a1c447dd82d5022e162c12684ce80331cfc35987350d3e433470c8059229d005e4f2801901ae1cd4346804303f237e452a4009802e0024531401795462a9c00b801901ae1cfc359873d0e16230c46281cd149611f405c90511551005e00b88b313ce0734368817c802f005c0fc8aa71bf21a5439f80d70031005e021801f1bf21a3435782bf11d2073433f868f15520c9c19480171e05007e021809c80330024001806d1441005e2e18a22801300244e3400f908e2402004caa700362aa42d880a302f5001e702873f0d6608e48998a8080070b740368a670006004c0e282dd0086001c0fc806d11ca27244ef8677019226da003c563013e0ecc1328261068e1532001c00305ba01b402181f911ca27c2001c003066216dc2e482eb1f9e1ccc39f86970d660d8c13c840106621f3c0d480e50ab61aac380818f0342018c170400386620b74001800705360bac2aa89d4800f0cc42db8612800701b42db85c90e6a1cfc34686b30006437408888b4800716dc2e4873f0d661ccc34b873b0e320cc417585571f9e21fc47587cf06c6070c03e8649129e086c6b582e10b160b247f485408003000c00380010cdd001e001800702a205740ab800f07b20f241ea8c1b0012007c5b58bed17c22fc407d803c8013001c001815d02ae054400783c918360f642ef8517001221ec6148ada801f000c00385e1001e082c026820f02ae00040b4815101d63e3c10985910b2e0bfc1878018801f000c1ed80030792003c0158025002d00ae004800f033a045c0038003000217845d283d907920f545f68be517c212c4137826901d605441498b8b16d6069407d803d17e20bfc3c3806e804b045c00380030bbe054405791311121003e003800f003f000c0ae8024801f001c00183d902ae015c06c8b448013002420a85ad002600042f0800f005600d4060400f8012003c08b8019000e000c03f8151082a16442cb82ff061e084c14b80d303761ef40214019800601fc003815102ba00042f0816313de04e2007c00f000e007c5a98009098e16b400985550006177c82283d90a3a1e4a007c3db0005002600380030012003c0ae85ad0026000c0ab8b530e8a012400c8408804b055c5a9400f800e000c0ae8025022e060c0048001006e003c0188bc717162fc45f680e903520fcc81781d31d92199201bc3d90005009600183d9000e000c0ae8007003e00242d680130aaa0004007802500622f1c5c58bf117da03a41f9902f151e272408e878311da012c39240318b5a112443d8a8e804b007c2d6801316a621ec4e48745009200665228792801f16b4007887b151e00640238b4c803f055c001401987aa000a007c00307aa2f82004c0070006177c0ae8516800f001c00183d5179a0f6c5ea83c9179e0f645e980011782177c2f085ad170220ec2838a8f0892054c0a58b61120605ac233829d14f1001e2b88056800716440018007001215c42fd40098b2e17840038003084e003c00c80010b223b840df8375061e024c00f8b18800f003c001842b080e164c0e084430209000e012800f0002177c2ca8579000e12a400185f70382394a001c5df0b2a009400384a9001e00042bc84150032165c2f08375226213bc00481bf028a303c1898bc11796000c0278b80800f000401b8579001e17dc0478415006213ac2b580d30032001c2c885970bc203dc1ba85c107ba434c6078313179a2f045e581eb170200ec1b082a8806f023c0008579001e00dc0c0833f05fd00de01b800f000200642c885970bc213d41ba81bf061e0c4c05f4037867e003c01884e3000215e4047816e8063003c2ef8031226213b2018c0011ef500960078025093e06ec00080cd0e9a0222012c0251f06000400781bb0af214fc19f8f7b0ecd00967c1800f03761644203842b084e15c428985fb1dc1007e213800f080e00042f08ee109da029c0dd848d06ea024c5c18b77010e0d9c5ed8b4b02b602fa00cc59300323dd42a540198ae2001c00784c70002))) (q (q (ReplayFast.packedGroup 6 0x1a600188dc80cf000c4dc4065800626ba031c00313b501860018a1880bf000c4a840498006255a022c0031329010e001899e807f000c4d240398006289a019c003157100c60018a5c805b000c572402b80062bea012c00315a1008e0018a408043000c524401f800627ca00dc003119500660018924802b000c4794013800624ea008c0031291003e0018916801b000c4a1400991c6000e001800f00120acc0248023020e05c404c805501dd0026008800500120054009800d14ce0034830832f14790056007803b0005004e007824b001a21fc51d8a83139241cc8a381dd004900260068009156900460068009156a003451e8003001e00ec0068a67000612f4006832f005a004439a80d720f2007a008c003001e0c8c346869f0041003e44080098006004c004800f0b861244023400f8026006c00182510d8d002600188230025000e00180d70e7e1acc39e870b0e6a1a34004800f00360064006804303f204c46fc8a31149a02e44634003801e002400d8003001a280450d88bb14522894852873d0e7e1c2c35980b8801f002400981c5013e12fc242804308c205c2004c019001a005400480b314350026006801510fa0064007804303f2004423d80088023010c0fc800d1f6201ec846400f802a004400c81c5001a214c02181f9005611f4007402b801a005401587350d1a010c0fc81cf003100560088019038a003406b87350e7a1a3437c870b002a214c018804303f237e416d8131043e293423e8123000900c600c800d00cd005606b87350d1a00340088019002a231c02c8df8802b035c39a86df0d1a003400a8045148d0056006839120062932008c0310066035c39a86df0032003400a8011118e0e44526401181ae005439a868d0032003435690030682004446740338062035c39a868d001a00640198039008a28c201cc0d70e6a1a3400c81c5007200440348a3b097e010c0fc829505b6045c01b826105ce3c542cf81648023035c39a868d003207141258011001a1e144638df903f6009201cc7331a8e00340c6873d0e16003403484b5039a3c945264033803200340228a5a806300340018019140222ec515801f00d227e200fc00d214a28a200cc00d139500560068acf14be275c4708069148d004649c800d80620054411806d008607e406b87350e7a1c2c37c8031002a0064006801f043e001401989b11182290c51b88331f7613544298495147611f40084033800a01b406b87350df200fc4e889c5115e17f416c401f808607e48ac8a6c803300340188015003626ec411803f145d00360068019006200cc00a400d8032007c0188015001a28dc51d882308fa071c4604019803e0064521401f803e00e401fc06d0086128c06b4039802a208c018401f8032007c018801513a200ce08c882300d9007e00c8031002a003406b873d0e7e1c2c35989d11392271405c8823115d00660188e050e66351c00f8fb5098e00641f08061139100667028847057e00648a3401f9c0a1cd40188015006600ec02189b103f2007a019ca3b146e28fc3fe803307321fb42ed8072806728ec0188015146e11f4702873d0e1613448bf88c1100600cc80c4031802a00c40318065007e004c00a803b007201bc4e8403981ae1cd402f803f03f2051c032806b00de26c4213803880df035c39a81f9028e1a342238df9118101ae00a89bb088e00ec466406581ae1cd401f81f900be1a340328a031375019601f81f901ae1cd4009868d15d200fc031806b1f1e0192035c03f03f2018c06b873f0d661cd4346813108fe02144d8867f115d019606b873503f21cf438586f90dbe1a3400a8323026211fc0328df905aa27747dd87fd05760b0c160839d0736045c0c88dc70b06001425e81150b1e067c1a7862704c6213a032c0d70e7e1acc4d886e90616386489e81350009018e01f81f901ae1cd43468062807f010c5af803e80c30a3c4e2403f80ca004c06b87350d1a001401f89d1127a3044521403f81ae017c39f86b30e7a1c2c39a806b146a26c448f8a3b145e19f43f0810b007e0182035c05f00d6270c4e489bb08fe1ba2035c05f01ae1cd43468df9108e0afc00c892680cb0054021803d864600f2031c08b1385017e48380148073035c39f86b31c32435c89e402f8092001200ac253038a00546438038802b017c00a897300be00541b2806300ca035c3998d4700de01e400a85a512da08c44e4802f0e1900e602f801500ca035c39f86b300de1a7c38880130ac6170c092804b087231c41ac877b00720c9c3958605023e035428f852900d60e6429b897d12e6257c10183631bbe3a8a02fc06501ae01bc038805f05f225f44b980798d1a0afc6fc8c1100322642038c09f009501be39a80d700cb2d7c0064063802a25f202fc9bb13622744197805f121d0186089870680bf381439f86b32216257a02cc1f900462acc4e782031275015e190803680a70474320404f8e5200f2000c0011e61012e000832a8093000435340478002040201ec0011e9d00ee0008302807300043ad40378002179201ac9f3057e2972018c00100da0c0c006402d9392446c4ef402b9e36099a00bc487075a133a008c1230155003e4728a248013239450b4007865e0432002c00100122a9c0038aa9005a208c002800f06562882007c9c7000e2a9c0048aa9005a208c2b28986800b) (ReplayFast.packedGroup 5 0x8c0008183049600a42ea804f000601f4019832f00e6024c2238005157e116c35781fd040607243418e18800b0cbc15f82d5088e45243458757047a0bb401e808c800301a401d8005000100ee0058023005200cc03e805100e601bc036832f0076014c034405180e613342ed85d9057e000c037805100e1014e0b68052810735f40414045808a00940a7800c8127027403e4015802a009200dc01b023a008203ac047083d015e0238f84802b007c08e8014802f005c03e8057023a01ca02bc05700d101ae049806a80af130402b4017822e00a41f086e11e2a005c0a4405d808e107c039405b8006080c039405580e601e401985cf034d001625e8004802f12fc00b405188f2036a020c4b30081013e005806e80270074009404d8b9e00a40194047811a176c0268002805300a401bc003011a021c0118073058e01e2014c0370306013c00180290b86008c0398f030e060174193823d1d461a846ba8c11002500f60e58070806f00a401e81250b86158c05887030ef60c9401b8499008d00f664380511e0600a401e80370ec601443818c870ac63dec054825d081a3b0a01ec02900a23c0c6438563065a00a402887031e0607042b1879f190e00f426280cb09de07dc2448539024e0f543b040518b8600a2026c02300261cbc039404b939228ec38d877c80530234039801300f607cc0148313001601e487e86910e2a404c001403d800600f40058119011a148401d809f000a1744039807100de01a403d843500460af42f4816d06521a8418c403d813e0014001807300e2012c03c843500f6081c04f80050ba202340f180d08017115400585c5013200f4122804d019e0c7c01b8f971da6014478383d91d320f5c0b04051807a155404c8245009a033c7cb808d018605d40018521012d002e04c803d048a013406182b304c6026c02a800b00b601d2026cf970589002e03981f9013600f41318033047a013402a824b012a01a408e800b00a2294c1888c06813b0474034409b807a098c21b405185b61a2c6f3807b0fba008a01ec099063e0acc135826900a21e4401e8170813302f405d80b7120e0d74062409780f6004c019813f00450256009807d0006169c18f821f104621ac002807100d201b421a80950de200cc0c48022812b00142e8800300f60284046400380062aca027c003009d00d6001803480ef000c03b4093800603f2047c00306e102360018ab68117000c2584089800609ea043c0030e71021600187288107000c50f40818006294203fc00313c501f60018a9280f7000c50840798006263a039c003139d01c60018a9e80df000c535406d80062aba035c003114d)) (q (ReplayFast.packedGroup 4 0xba004c005000e0044188800d0542001400580290002003c004801500c6011403040098012020c03f40159e7a11e437280270d2a173c2c3801f007e440c024400f801a0014005802900be00ac021800f00710046002800b000e00a40478015062201dc035800f8b9e00341508001003a01ca006c0050016022c00b80290112000402e4007800e0014005820a800f00a4007801f001a272403182a10002019c003807e801f003c02c8004801f00445cc800d05420004007841e802300341509043000a00a400083210efa00c451d812f0101003e15080010efa006a006c00d00e6016c0008003000a005c16d86910e2a4274046400d801e001400580290092173c000800d002e022c03a400d801a00442188005005201242e7904300020a8402f8903066604bc190806a800f16a4003400580de01f40028072800f0744020400580520014000801906462d7c15080890066001c0114019800a410c000801916be0004150804a803300a404484b30e1a1d5c04587750efa00d404090f10081001600280730116011c0498001009a107a004c5cf005900160239043005200040398089000a00940108091001100160148089208601cc0238001000a015c00a811d065e0214086400580520224023800100361cb46ba800305b6080c00c4001810e) (ReplayFast.packedGroup 2 0xc01b88230001000e001806f00d201cc01180290066000423a832f0eba01c42dc828f1b0601b426383e0800700a4023800b00aa000a000c0090052003404480050542001c0058001062201e4009807a80130014003800906220192004c00d0012019c4e480050052007c82180010986))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27355 : (runProg 6 (evenMask 217) (s27355,get4 s27355 0) p27355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h38 h64 h76 h80 h84 h90 h93 h100 h102 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4379 u38 38) u93 93) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z877,(R Z5437 u114 114),Z877,Z877⟩,⟨(R u7 Z1997 7),Z6734,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4666 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5627 u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2264 u12 12) u36 36),Z7006,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3545⟩,⟨⟨(R u1 Z402 1),(R Z5065 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1386,(R Z5915 u28 28),Z1386,Z1386⟩,⟨Z2461,Z7518,Z2461,Z2461⟩,Z3756⟩,⟨⟨(R Z651 u93 93),(R Z5241 u114 114),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z6310 u28 28) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2941 57),Z4090⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4438,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,(R Z5482 u114 114),Z938,Z938⟩,⟨(R u100 Z2061 100),Z6797,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3355⟩,⟨⟨(R Z297 u102 102),(R Z4914 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1199,(R (R (R Z5724 u38 38) u102 102) u107 107),Z1199,Z1199⟩,⟨Z2339,(R Z7199 u80 80),Z2339,Z2339⟩,Z3593⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5106 u84 84) u93 93) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u126 Z1542 126),Z6014,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),(R Z7594 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3824⟩,⟨⟨Z705,(R (R Z5301 u114 114) u124 124),Z705,Z705⟩,⟨(R (R Z1735 u36 36) u38 38),Z6378,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z2963 121),(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4547 u38 38) u102 102) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),(R (R (R (R Z5540 u38 38) u93 93) u102 102) u124 124),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2128 121),Z6878,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4968 u38 38) u93 93) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1244 57),(R Z5760 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2390 126),Z7309,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3644⟩,⟨⟨Z519,(R Z5150 u84 84),Z519,Z519⟩,⟨Z1577,Z6102,Z1577,Z1577⟩,(R Z2637 u52 52),Z3866⟩,⟨⟨(R u71 Z751 71),(R (R Z5347 u90 90) u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z6494 u28 28),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,(R u57 Z3034 57),(R (R (R Z4270 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4590 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R (R (R Z5599 u38 38) u102 102) u107 107),Z1107,Z1107⟩,⟨Z2188,Z6898,Z2188,Z2188⟩,Z3471⟩,⟨⟨(R u7 Z340 7),(R Z5015 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1362 u28 28),(R (R Z5806 u107 107) u114 114),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2430,(R Z7419 u80 80),Z2430,Z2430⟩,Z3710⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5198 u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1614,(R Z6194 u28 28),Z1614,Z1614⟩,(R Z2851 u53 53),(R Z3911 u90 90)⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5385 u90 90) u107 107) u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6614,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u126 Z3206 126),(R (R Z4328 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4387 u93 93) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5456 u38 38) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),Z6743,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3323⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4690 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5652 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z7070 u80 80),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3551⟩,⟨⟨(R u65 Z422 65),(R (R Z5073 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,Z5963,Z1390,Z1390⟩,⟨(R Z2475 u64 64),(R Z7530 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3760⟩,⟨⟨Z657,(R (R Z5261 u38 38) u102 102),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z6330 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2945 57),(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4514 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z5494 u114 114) u115 115),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u100 Z2074 100),Z6811,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3373⟩,⟨⟨(R u7 Z306 7),(R (R Z4926 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u56 56),(R (R Z5731 u38 38) u102 102),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2346 u125 125),Z7220,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3611⟩,⟨⟨Z473,(R (R Z5118 u84 84) u107 107),Z473,Z473⟩,⟨Z1554,Z6034,Z1554,Z1554⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7615,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3835⟩,⟨⟨(R u7 Z714 7),(R (R Z5318 u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z6398,Z1765,Z1765⟩,(R u62 (R u57 Z2971 57) 62),(R Z4186 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4551 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u93 93),(R (R Z5549 u93 93) u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2151,(R Z6886 u80 80),Z2151,Z2151⟩,Z3425⟩,⟨⟨(R u71 Z328 71),(R (R Z4974 u93 93) u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1251 57),Z5773,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2402,Z7332,Z2402,Z2402⟩,Z3651⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5163 u84 84) u107 107) u124 124),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1586,(R Z6130 u28 28),Z1586,Z1586⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3875⟩,⟨⟨Z772,(R (R (R Z5366 u38 38) u90 90) u102 102),Z772,Z772⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6522,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4599 u107 107) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5603 u38 38) u102 102) u115 115),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2200,Z6919,Z2200,Z2200⟩,Z3500⟩,⟨⟨(R u7 Z344 7),(R Z5034 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1366 u28 28),(R Z5821 u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2441,(R Z7471 u80 80),Z2441,Z2441⟩,Z3718⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5203 u90 90) u115 115),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1633,Z6214,Z1633,Z1633⟩,(R u120 Z2859 120),(R Z4050 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5397 u90 90) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1914 117),Z6654,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3231,(R Z4336 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4398 u93 93) u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5462 u38 38) u102 102) u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u71 Z2021 71),(R Z6764 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3328⟩,⟨⟨Z268,(R Z4730 u124 124),Z268,Z268⟩,⟨(R u71 Z1169 71),(R (R (R Z5711 u38 38) u102 102) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z7084,Z2310,Z2310⟩,Z3568⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u76 Z1426 76),Z5978,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2481,Z7583,Z2481,Z2481⟩,Z3776⟩,⟨⟨Z695,(R (R Z5267 u38 38) u102 102),Z695,Z695⟩,⟨(R u65 Z1701 65),Z6350,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2949 121),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4522 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R (R Z5515 u93 93) u114 114),Z971,Z971⟩,⟨(R u57 Z2086 57),Z6818,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3380⟩,⟨⟨(R u7 Z315 7),(R (R Z4943 u90 90) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,(R (R Z5737 u38 38) u102 102),Z1222,Z1222⟩,⟨(R u62 Z2358 62),(R Z7253 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3616⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5138 u38 38) u84 84) u102 102),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1560,(R Z6062 u28 28),Z1560,Z1560⟩,⟨Z2579,(R Z7734 u28 28),Z2579,Z2579⟩,Z3854⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5329 u38 38) u90 90) u93 93) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1788 u36 36),(R Z6411 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z3019 57),Z4222⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4556 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R (R (R Z5557 u93 93) u107 107) u124 124),Z1082,Z1082⟩,⟨Z2161,Z6890,Z2161,Z2161⟩,Z3441⟩,⟨⟨(R u71 Z332 71),(R (R Z5002 u38 38) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5788 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2407,(R Z7398 u80 80),Z2407,Z2407⟩,Z3670⟩,⟨⟨(R u76 Z580 76),(R (R Z5176 u84 84) u124 124),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1598,Z6150,Z1598,Z1598⟩,(R (R u117 Z2771 117) u125 125),Z3879⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5372 u38 38) u90 90) u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z6546 u28 28),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4290 u90 90) u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4618 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1129,Z5609,Z1129,Z1129⟩,⟨Z2210,Z6923,Z2210,Z2210⟩,Z3506⟩,⟨⟨(R u71 Z366 71),(R Z5046 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1373,(R Z5837 u124 124),Z1373,Z1373⟩,⟨(R Z2450 u107 107),Z7492,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3727⟩,⟨⟨Z620,(R Z5216 u114 114),Z620,Z620⟩,⟨(R Z1654 u128 128),Z6231,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u120 (R u116 Z2910 116) 120),(R Z4060 u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R Z5407 u90 90) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),Z6690,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3254,(R Z4346 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4425 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R Z5471 u124 124),Z924,Z924⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6790 u80 80),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3341⟩,⟨⟨Z290,(R Z4908 u84 84),Z290,Z290⟩,⟨(R u71 Z1175 71),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2323,Z7104,Z2323,Z2323⟩,Z3574⟩,⟨⟨Z447,(R (R Z5087 u84 84) u90 90),Z447,Z447⟩,⟨(R Z1470 u30 30),Z5994,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7590 u28 28),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3789⟩,⟨⟨(R Z701 u80 80),(R (R Z5283 u107 107) u124 124),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1712,(R Z6363 u28 28),Z1712,Z1712⟩,(R u121 Z2955 121),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4532 u38 38) u102 102) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5534 u38 38) u93 93) u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 Z2115 121),(R Z6845 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3386⟩,⟨⟨(R u71 Z319 71),(R (R Z4955 u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5752 u38 38) u102 102) u124 124),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2377 126),Z7287,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3633⟩,⟨⟨(R Z514 u12 12),(R (R (R (R Z5142 u38 38) u84 84) u102 102) u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1571,Z6082,Z1571,Z1571⟩,⟨Z2625,Z7827,Z2625,Z2625⟩,Z3861⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5338 u90 90) u93 93) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1846 100),Z6438,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u57 Z3030 57),(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4570 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R (R Z5570 u93 93) u124 124),Z1095,Z1095⟩,⟨Z2183,Z6894,Z2183,Z2183⟩,Z3447⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5006 u38 38) u102 102) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1312 u28 28),(R (R Z5796 u107 107) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2425,(R Z7412 u80 80),Z2425,Z2425⟩,Z3692⟩,⟨⟨(R u76 Z587 76),(R Z5193 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1603 u93 93),Z6178,(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2843,Z3883⟩,⟨⟨Z811,(R (R Z5377 u90 90) u115 115),Z811,Z811⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z6566 u28 28),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,(R u62 Z3188 62),(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4642 u124 124),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u7 Z1139 7),(R Z5618 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2243,(R Z6949 u28 28),Z2243,Z2243⟩,Z3521⟩,⟨⟨Z387,(R Z5060 u84 84),Z387,Z387⟩,⟨Z1377,(R (R Z5845 u115 115) u124 124),Z1377,Z1377⟩,⟨Z2454,Z7503,Z2454,Z2454⟩,Z3735⟩,⟨⟨Z632,(R (R Z5229 u93 93) u114 114),Z632,Z632⟩,⟨(R (R Z1658 u80 80) u128 128),Z6278,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z4080 u38 38) u102 102)⟩,⟨⟨Z864,(R (R Z5425 u93 93) u114 114),Z864,Z864⟩,⟨(R u7 Z1992 7),(R Z6716 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3258 u125 125) u128 128),Z4366⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4380 u38 38) u93 93) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z879,(R Z5441 u124 124),Z879,Z879⟩,⟨(R u71 Z2007 71),Z6735,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4670,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5632 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2267 u12 12) u36 36),Z7031,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,Z3546⟩,⟨⟨(R u65 Z415 65),(R Z5066 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,Z5954,Z1387,Z1387⟩,⟨Z2463,(R Z7522 u28 28),Z2463,Z2463⟩,Z3757⟩,⟨⟨Z652,(R (R Z5258 u38 38) u102 102),Z652,Z652⟩,⟨(R u1 Z1675 1),(R Z6314 u80 80),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z2942 57),Z4093⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4446 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R Z5486 u124 124),Z940,Z940⟩,⟨(R u120 (R u100 Z2062 100) 120),Z6801,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,Z3357⟩,⟨⟨(R u7 Z302 7),(R (R Z4915 u84 84) u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1203,(R (R Z5725 u38 38) u102 102),Z1203,Z1203⟩,⟨(R Z2342 u125 125),Z7203,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3596⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5109 u84 84) u93 93) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1546 126),Z6018,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2521 57),(R Z7596 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3825⟩,⟨⟨(R u7 Z707 7),(R Z5302 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1740 100),Z6382,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4170 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4548 u38 38) u102 102) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1049 u53 53),(R (R (R Z5541 u38 38) u93 93) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2131 u107 107),Z6882,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3415⟩,⟨⟨(R u71 Z325 71),(R Z4971 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1245 57),(R Z5762 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2393 126),Z7315,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3645⟩,⟨⟨(R u76 Z520 76),(R (R Z5155 u84 84) u124 124),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1578,(R Z6110 u80 80),Z1578,Z1578⟩,(R u117 Z2757 117),Z3868⟩,⟨⟨Z761,(R (R (R Z5363 u38 38) u90 90) u102 102),Z761,Z761⟩,⟨(R u100 Z1851 100),Z6506,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u121 Z3057 121),(R (R (R Z4271 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4592 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R (R Z5600 u38 38) u102 102),Z1108,Z1108⟩,⟨Z2194,Z6900,Z2194,Z2194⟩,Z3472⟩,⟨⟨(R u7 Z341 7),(R Z5019 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),(R (R Z5810 u107 107) u115 115),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2431,(R Z7420 u80 80),Z2431,Z2431⟩,Z3713⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5199 u90 90) u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6199,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 (R u117 Z2853 117) 120),Z3915⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1897 u53 53),Z6634,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z3209 126),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4390 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5457 u38 38) u102 102),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2016 71),Z6753,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3324⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4692 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z7073 u80 80),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3563⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z5966,Z1391,Z1391⟩,⟨(R Z2477 u64 64),Z7561,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3762⟩,⟨⟨Z663,(R (R (R Z5262 u38 38) u102 102) u114 114),Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z6334 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2946 57),Z4118⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4516 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R Z5498 u114 114),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z6813,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,Z3375⟩,⟨⟨(R u7 Z308 7),(R Z4931 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1210,(R (R (R Z5732 u38 38) u102 102) u114 114),Z1210,Z1210⟩,⟨Z2348,Z7224,Z2348,Z2348⟩,Z3613⟩,⟨⟨(R u76 Z479 76),(R Z5120 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1555,Z6038,Z1555,Z1555⟩,⟨Z2566,Z7627,Z2566,Z2566⟩,Z3837⟩,⟨⟨(R u7 Z716 7),(R Z5319 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1779,Z6406,Z1779,Z1779⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4212 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4553 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R (R Z5551 u93 93) u107 107),Z1076,Z1076⟩,⟨Z2154,Z6887,Z2154,Z2154⟩,Z3427⟩,⟨⟨(R u71 Z329 71),(R (R Z4977 u93 93) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1253 57),(R (R Z5774 u114 114) u115 115),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2403,(R Z7333 u28 28),Z2403,Z2403⟩,Z3661⟩,⟨⟨(R u76 Z574 76),(R (R Z5166 u84 84) u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1588,Z6134,Z1588,Z1588⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3876⟩,⟨⟨Z773,(R (R (R (R Z5367 u38 38) u90 90) u102 102) u114 114),Z773,Z773⟩,⟨(R u100 Z1855 100),(R Z6534 u28 28),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4600 u107 107) u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u118 118),(R (R (R Z5606 u38 38) u102 102) u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2202,Z6920,Z2202,Z2202⟩,Z3501⟩,⟨⟨(R u71 Z361 71),(R Z5036 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,(R (R Z5823 u114 114) u115 115),Z1369,Z1369⟩,⟨Z2443,(R Z7483 u80 80),Z2443,Z2443⟩,Z3719⟩,⟨⟨Z599,(R (R Z5206 u90 90) u124 124),Z599,Z599⟩,⟨Z1634,Z6218,Z1634,Z1634⟩,(R u120 Z2860 120),(R Z4052 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R Z5398 u90 90) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u102 102),Z6658,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z3232 u64 64),Z4338⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4402 u93 93) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5463 u38 38) u102 102),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2022 71),(R Z6779 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3333⟩,⟨⟨(R Z269 u38 38),(R Z4904 u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1171 71),(R (R (R Z5715 u38 38) u102 102) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2316,Z7096,Z2316,Z2316⟩,Z3569⟩,⟨⟨(R u65 Z431 65),(R (R Z5080 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z5982,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2485,Z7584,Z2485,Z2485⟩,Z3778⟩,⟨⟨Z696,(R Z5271 u114 114),Z696,Z696⟩,⟨(R u65 Z1703 65),Z6354,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2951 121),(R (R Z4134 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4524 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R (R Z5519 u93 93) u124 124),Z973,Z973⟩,⟨(R u57 Z2089 57),(R Z6829 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3382⟩,⟨⟨(R u7 Z316 7),(R Z4944 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1223 120),(R (R (R (R Z5741 u38 38) u102 102) u114 114) u124 124),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2360 62),(R Z7254 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3619⟩,⟨⟨Z493,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z493,Z493⟩,⟨Z1562,Z6070,Z1562,Z1562⟩,⟨(R Z2581 u52 52),(R Z7751 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3858⟩,⟨⟨(R u7 Z723 7),(R (R Z5330 u90 90) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,Z6422,Z1791,Z1791⟩,(R u57 Z3020 57),(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4558,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1083,(R Z5559 u93 93),Z1083,Z1083⟩,⟨Z2171,(R Z6891 u28 28),Z2171,Z2171⟩,Z3443⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5790 u107 107) u114 114),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2408,(R Z7399 u80 80),Z2408,Z2408⟩,Z3689⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1600 u93 93),Z6154,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u62 Z2790 62),Z3880⟩,⟨⟨(R Z780 u12 12),(R (R Z5373 u90 90) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1859 100),(R Z6550 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4294 u90 90) u115 115)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4619 u107 107),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z1132 7),Z5610,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2212,(R Z6934 u80 80),Z2212,Z2212⟩,Z3512⟩,⟨⟨(R u71 Z367 71),(R Z5056 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1374,(R (R Z5838 u114 114) u115 115),Z1374,Z1374⟩,⟨Z2451,Z7496,Z2451,Z2451⟩,Z3729⟩,⟨⟨Z621,(R (R (R Z5224 u38 38) u93 93) u102 102),Z621,Z621⟩,⟨(R (R Z1655 u80 80) u128 128),Z6238,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u120 (R u116 Z2911 116) 120),Z4062⟩,⟨⟨(R u65 Z853 65),(R (R Z5417 u90 90) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1986 7),Z6698,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3255,(R Z4348 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4426 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R (R Z5475 u107 107) u114 114),Z926,Z926⟩,⟨(R (R (R Z2053 u36 36) u38 38) u56 56),Z6794,(R (R (R Z2053 u36 36) u38 38) u56 56),(R (R (R Z2053 u36 36) u38 38) u56 56)⟩,Z3351⟩,⟨⟨Z294,(R (R (R Z4910 u38 38) u84 84) u102 102),Z294,Z294⟩,⟨Z1182,(R (R (R (R Z5719 u38 38) u102 102) u107 107) u114 114),Z1182,Z1182⟩,⟨Z2332,Z7155,Z2332,Z2332⟩,Z3579⟩,⟨⟨Z450,(R (R (R Z5091 u38 38) u84 84) u102 102),Z450,Z450⟩,⟨(R Z1471 u30 30),Z5998,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z7591 u28 28),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3792⟩,⟨⟨(R Z702 u80 80),(R Z5286 u114 114),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1720,Z6366,Z1720,Z1720⟩,(R u121 Z2956 121),(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4535 u38 38) u102 102) u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5535 u38 38) u93 93) u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2117 121),Z6851,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3388⟩,⟨⟨(R u71 Z320 71),(R Z4960 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,(R Z5754 u107 107),Z1235,Z1235⟩,⟨(R u126 Z2380 126),(R Z7295 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3635⟩,⟨⟨(R Z515 u12 12),(R (R (R (R Z5146 u38 38) u84 84) u102 102) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1572,Z6086,Z1572,Z1572⟩,⟨Z2629,Z7837,Z2629,Z2629⟩,Z3862⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5341 u38 38) u90 90) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6454 u28 28),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,(R u57 Z3031 57),(R (R Z4258 u90 90) u93 93)⟩⟩,⟨⟨⟨Z87,(R Z4582 u124 124),Z87,Z87⟩,⟨Z1103,(R (R Z5576 u93 93) u114 114),Z1103,Z1103⟩,⟨Z2185,Z6895,Z2185,Z2185⟩,Z3449⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5007 u38 38) u102 102) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5800 u107 107) u124 124),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2426,(R (R Z7413 u28 28) u80 80),Z2426,Z2426⟩,Z3694⟩,⟨⟨(R u76 Z588 76),(R (R Z5194 u90 90) u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1604,Z6182,Z1604,Z1604⟩,(R (R Z2848 u53 53) u56 56),Z3885⟩,⟨⟨(R u1 Z814 1),(R (R Z5380 u90 90) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6586,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,(R u62 Z3191 62),(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4646,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1141 7),(R (R Z5619 u107 107) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,Z6950,Z2245,Z2245⟩,Z3522⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,(R Z5852 u124 124),Z1379,Z1379⟩,⟨Z2455,(R Z7512 u28 28),Z2455,Z2455⟩,Z3737⟩,⟨⟨(R Z646 u93 93),(R Z5234 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,(R Z6294 u80 80),Z1659,Z1659⟩,(R u57 Z2938 57),Z4082⟩,⟨⟨Z866,(R (R Z5429 u93 93) u124 124),Z866,Z866⟩,⟨(R u7 Z1993 7),Z6717,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3259 u125 125) u128 128),(R Z4370 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4382 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z881,(R (R Z5454 u38 38) u102 102),Z881,Z881⟩,⟨(R u71 Z2010 71),Z6737,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3319⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4674 u114 114) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5636 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2279 100),Z7056,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3547⟩,⟨⟨(R u65 Z418 65),(R (R Z5071 u84 84) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,Z5958,Z1388,Z1388⟩,⟨Z2469,(R Z7526 u28 28),Z2469,Z2469⟩,Z3758⟩,⟨⟨Z653,(R (R (R Z5259 u38 38) u102 102) u107 107),Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z6318 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2943 57),(R Z4097 u114 114)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4462 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R Z5488 u114 114),Z943,Z943⟩,⟨(R u120 Z2064 120),Z6802,(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3359⟩,⟨⟨(R u7 Z304 7),(R (R Z4916 u84 84) u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5726 u38 38) u102 102) u114 114),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2344 u125 125),(R Z7205 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3609⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5113 u84 84) u93 93) u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6026,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u57 Z2522 57),Z7602,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3830⟩,⟨⟨(R u7 Z710 7),(R Z5312 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1753 100),Z6386,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4172 u84 84) u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4549 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1053 117),(R (R Z5542 u93 93) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2136,Z6884,Z2136,Z2136⟩,Z3422⟩,⟨⟨(R u71 Z326 71),(R Z4972 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5766 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2396 u102 102),(R Z7322 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3647⟩,⟨⟨(R u76 Z522 76),(R (R Z5158 u84 84) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1584,Z6114,Z1584,Z1584⟩,(R u117 Z2758 117),Z3873⟩,⟨⟨Z762,(R (R (R (R Z5364 u38 38) u90 90) u102 102) u107 107),Z762,Z762⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6514,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R (R Z4272 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4594 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,(R (R Z5601 u38 38) u102 102),Z1113,Z1113⟩,⟨Z2196,Z6901,Z2196,Z2196⟩,Z3475⟩,⟨⟨(R u7 Z342 7),(R Z5022 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R (R Z5816 u107 107) u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2435,(R (R Z7450 u28 28) u80 80),Z2435,Z2435⟩,Z3715⟩,⟨⟨(R u76 Z596 76),(R Z5200 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6202,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u120 (R u117 Z2854 117) 120),(R Z3919 u93 93)⟩,⟨⟨(R u1 Z828 1),(R (R Z5391 u90 90) u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u117 Z1909 117),Z6638,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4392 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R Z5458 u38 38) u102 102) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u71 Z2018 71),Z6759,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4702 u115 115) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5709 u38 38) u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2295,(R Z7079 u80 80),Z2295,Z2295⟩,Z3564⟩,⟨⟨(R u65 Z427 65),(R (R Z5075 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R Z5970 u80 80),Z1392,Z1392⟩,⟨(R Z2479 u64 64),(R Z7568 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3763⟩,⟨⟨Z665,(R (R (R Z5263 u38 38) u102 102) u115 115),Z665,Z665⟩,⟨(R u65 Z1698 65),(R Z6335 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2947 57),(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4518 u38 38) u102 102) u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z5508 u124 124),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u120 Z2076 120),Z6814,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3376⟩,⟨⟨(R u7 Z309 7),(R Z4935 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1212 120),(R (R (R Z5733 u38 38) u102 102) u115 115),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2351 62),(R Z7248 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3614⟩,⟨⟨(R u76 Z481 76),(R (R Z5121 u84 84) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1556,(R Z6042 u80 80),Z1556,Z1556⟩,⟨Z2567,(R Z7694 u28 28),Z2567,Z2567⟩,Z3840⟩,⟨⟨(R u7 Z719 7),(R (R Z5321 u90 90) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1782,(R Z6409 u28 28),Z1782,Z1782⟩,(R u126 (R u121 Z2997 121) 126),Z4214⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4554 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R (R (R Z5553 u93 93) u107 107) u114 114),Z1077,Z1077⟩,⟨Z2157,Z6888,Z2157,Z2157⟩,Z3428⟩,⟨⟨(R u71 Z330 71),(R (R Z4980 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1254 57),(R (R Z5777 u114 114) u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2404,Z7367,Z2404,Z2404⟩,Z3663⟩,⟨⟨(R u76 Z575 76),(R (R Z5170 u84 84) u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1589,Z6138,Z1589,Z1589⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3877⟩,⟨⟨Z774,(R (R (R (R Z5368 u38 38) u90 90) u102 102) u115 115),Z774,Z774⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z6538 u28 28),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4602 u107 107) u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5607 u38 38) u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2204,Z6921,Z2204,Z2204⟩,Z3503⟩,⟨⟨(R u71 Z363 71),Z5041,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,(R (R Z5826 u114 114) u124 124),Z1370,Z1370⟩,⟨(R Z2448 u107 107),Z7489,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3722⟩,⟨⟨Z609,(R Z5207 u90 90),Z609,Z609⟩,⟨Z1637,Z6222,Z1637,Z1637⟩,(R u117 Z2865 117),Z4054⟩,⟨⟨(R u65 Z847 65),(R (R Z5401 u90 90) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1977,Z6674,Z1977,Z1977⟩,(R Z3233 u64 64),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4414 u93 93) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,(R Z5464 u107 107),Z919,Z919⟩,⟨(R u71 Z2023 71),(R Z6780 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3337⟩,⟨⟨(R Z270 u38 38),(R (R Z4905 u84 84) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1172 71),(R (R Z5716 u38 38) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2318,(R Z7097 u28 28),Z2318,Z2318⟩,Z3570⟩,⟨⟨Z436,(R (R Z5081 u84 84) u90 90),Z436,Z436⟩,⟨Z1461,Z5986,Z1461,Z1461⟩,⟨(R Z2501 u128 128),(R Z7588 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3780⟩,⟨⟨(R Z699 u80 80),(R Z5275 u124 124),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1704 65),Z6358,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2952 121),(R (R (R Z4146 u38 38) u84 84) u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4526 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R (R (R Z5532 u38 38) u93 93) u102 102),Z976,Z976⟩,⟨(R u57 Z2095 57),Z6834,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384⟩,⟨⟨(R u7 Z317 7),(R (R Z4946 u90 90) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1224 120),(R (R (R Z5742 u38 38) u102 102) u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2364 62),Z7262,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3620⟩,⟨⟨Z509,(R (R (R Z5140 u38 38) u84 84) u102 102),Z509,Z509⟩,⟨Z1563,Z6074,Z1563,Z1563⟩,⟨(R Z2582 u52 52),(R Z7763 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3859⟩,⟨⟨(R u7 Z725 7),(R (R Z5332 u90 90) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6430,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,(R u57 Z3021 57),(R Z4234 u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4562,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1086,(R (R Z5560 u93 93) u114 114),Z1086,Z1086⟩,⟨Z2175,Z6892,Z2175,Z2175⟩,Z3445⟩,⟨⟨Z334,(R (R Z5004 u38 38) u102 102),Z334,Z334⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5791 u107 107) u115 115),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2413,(R Z7400 u80 80),Z2413,Z2413⟩,Z3690⟩,⟨⟨(R u76 Z582 76),(R (R Z5182 u84 84) u114 114),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1601 u93 93),Z6158,(R Z1601 u93 93),(R Z1601 u93 93)⟩,Z2825,Z3881⟩,⟨⟨Z782,(R Z5375 u90 90),Z782,Z782⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6554 u28 28),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,(R u62 Z3181 62),(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4626 u114 114),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1135 7),(R Z5615 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2213,(R Z6937 u80 80),Z2213,Z2213⟩,Z3517⟩,⟨⟨(R u71 Z370 71),(R Z5058 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,(R (R Z5841 u114 114) u124 124),Z1375,Z1375⟩,⟨(R Z2452 u107 107),Z7497,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3732⟩,⟨⟨Z625,(R Z5225 u93 93),Z625,Z625⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6254 u28 28),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u120 Z2914 120),Z4064⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5420 u38 38) u93 93) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1987 7),Z6713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3256,(R Z4350 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4430,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R (R Z5476 u107 107) u115 115),Z932,Z932⟩,⟨(R (R Z2055 u36 36) u56 56),Z6795,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,Z3352⟩,⟨⟨(R Z295 u102 102),(R Z4911 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1187,(R (R (R (R Z5720 u38 38) u102 102) u107 107) u115 115),Z1187,Z1187⟩,⟨Z2334,(R Z7178 u28 28),Z2334,Z2334⟩,Z3589⟩,⟨⟨Z459,(R (R Z5096 u84 84) u114 114),Z459,Z459⟩,⟨(R Z1472 u30 30),Z6002,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7592 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3822⟩,⟨⟨Z703,(R Z5292 u114 114),Z703,Z703⟩,⟨Z1732,Z6370,Z1732,Z1732⟩,(R u121 Z2957 121),(R Z4158 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4536 u38 38) u102 102) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R (R (R Z5536 u38 38) u93 93) u102 102) u114 114),Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z6853,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3390⟩,⟨⟨(R u71 Z321 71),(R Z4964 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R (R Z5755 u107 107) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2384 126),(R Z7298 u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3641⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5147 u38 38) u84 84) u102 102),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1574,Z6090,Z1574,Z1574⟩,Z2632,Z3863⟩,⟨⟨(R u71 Z748 71),(R Z5344 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1848 100),Z6478,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u57 Z3032 57),(R Z4262 u90 90)⟩⟩,⟨⟨⟨Z88,(R Z4584 u124 124),Z88,Z88⟩,⟨Z1104,(R (R Z5586 u93 93) u124 124),Z1104,Z1104⟩,⟨Z2186,Z6896,Z2186,Z2186⟩,Z3469⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5010 u38 38) u102 102) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,(R (R (R Z5802 u107 107) u114 114) u115 115),Z1341,Z1341⟩,⟨Z2427,(R Z7416 u80 80),Z2427,Z2427⟩,Z3696⟩,⟨⟨(R u76 Z592 76),(R Z5195 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1605 u93 93),Z6183,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R Z2849 u53 53) u56 56),Z3886⟩,⟨⟨(R u1 Z817 1),(R (R Z5383 u90 90) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1866 100),Z6590,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z4318⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4648,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u7 Z1143 7),(R (R Z5620 u107 107) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2248,(R Z6961 u28 28),Z2248,Z2248⟩,Z3524⟩,⟨⟨(R u1 Z392 1),(R Z5063 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1381,Z1381⟩,⟨Z2458,Z7513,Z2458,Z2458⟩,Z3741⟩,⟨⟨Z647,(R (R Z5236 u38 38) u102 102),Z647,Z647⟩,⟨(R u1 Z1663 1),(R Z6299 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2939 57),Z4084⟩,⟨⟨Z873,(R (R Z5432 u38 38) u102 102),Z873,Z873⟩,⟨(R u7 Z1995 7),Z6719,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3260 u125 125) u128 128),(R (R (R Z4377 u38 38) u93 93) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4386 u93 93) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,(R (R (R Z5455 u38 38) u102 102) u107 107),Z882,Z882⟩,⟨(R u71 Z2012 71),(R Z6738 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3321⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4686 u114 114) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5642 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2281 76),Z7059,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3550⟩,⟨⟨(R u65 Z421 65),(R Z5072 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,Z5962,Z1389,Z1389⟩,⟨Z2472,(R Z7528 u28 28),Z2472,Z2472⟩,Z3759⟩,⟨⟨Z654,(R (R Z5260 u38 38) u102 102),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z6322 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2944 57),(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4466,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R Z5492 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z6808 u28 28),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,Z3372⟩,⟨⟨(R u7 Z305 7),(R (R Z4919 u84 84) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5730 u38 38) u102 102) u124 124),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2345 u125 125),(R Z7217 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3610⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5116 u38 38) u84 84) u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7614,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3833⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5316 u38 38) u90 90) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6390,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4550 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1056 117),(R (R Z5545 u93 93) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2143,Z6885,Z2143,Z2143⟩,Z3424⟩,⟨⟨(R u71 Z327 71),(R (R Z4973 u93 93) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1250 57),(R Z5768 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2401,Z7329,Z2401,Z2401⟩,Z3649⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5160 u84 84) u107 107) u115 115),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1585,Z6118,Z1585,Z1585⟩,(R u117 Z2761 117),Z3874⟩,⟨⟨Z768,(R (R (R Z5365 u38 38) u90 90) u102 102),Z768,Z768⟩,⟨(R u100 Z1853 100),Z6518,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R Z3092 u52 52) u64 64),(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4598 u107 107) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R (R (R Z5602 u38 38) u102 102) u114 114),Z1114,Z1114⟩,⟨Z2198,Z6918,Z2198,Z2198⟩,Z3498⟩,⟨⟨(R u7 Z343 7),(R (R Z5023 u107 107) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),(R Z5817 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2437,(R Z7470 u80 80),Z2437,Z2437⟩,Z3716⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5201 u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6206,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u120 (R u117 Z2855 117) 120),(R Z3967 u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R Z5395 u90 90) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1911 117),Z6642,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3211,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4394 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z5459 u38 38) u102 102) u115 115),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u71 Z2019 71),Z6761,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3327⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4706 u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5710 u38 38) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2308,Z7082,Z2308,Z2308⟩,Z3566⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5077 u38 38) u84 84) u90 90) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z5974,Z1393,Z1393⟩,⟨(R Z2480 u64 64),(R Z7578 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3764⟩,⟨⟨Z683,(R (R (R Z5266 u38 38) u102 102) u124 124),Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z6338 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2948 57),(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4520 u38 38) u102 102) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u115 115),(R (R (R Z5510 u38 38) u93 93) u102 102),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2083,Z6815,Z2083,Z2083⟩,Z3378⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4941 u38 38) u90 90) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1217 120),(R (R (R Z5736 u38 38) u102 102) u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2354 62),(R Z7250 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3615⟩,⟨⟨Z484,(R (R Z5125 u84 84) u124 124),Z484,Z484⟩,⟨Z1557,Z6046,Z1557,Z1557⟩,⟨Z2570,Z7727,Z2570,Z2570⟩,Z3841⟩,⟨⟨(R u7 Z720 7),(R (R Z5325 u90 90) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u36 36),(R Z6410 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3018,Z4221⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4555 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R (R (R Z5554 u93 93) u107 107) u115 115),Z1079,Z1079⟩,⟨Z2159,Z6889,Z2159,Z2159⟩,Z3430⟩,⟨⟨(R u71 Z331 71),(R Z4985 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z5778 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2406,Z7392,Z2406,Z2406⟩,Z3665⟩,⟨⟨(R u76 Z576 76),(R (R Z5172 u84 84) u114 114),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1597,Z6142,Z1597,Z1597⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3878⟩,⟨⟨Z778,(R (R (R (R Z5371 u38 38) u90 90) u102 102) u124 124),Z778,Z778⟩,⟨(R u100 Z1857 100),(R Z6542 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4284 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4614 u107 107) u124 124),Z141,Z141⟩,⟨(R Z1128 u118 118),(R Z5608 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2207,(R Z6922 u28 28),Z2207,Z2207⟩,Z3505⟩,⟨⟨(R u71 Z364 71),(R (R Z5042 u114 114) u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,(R Z5827 u114 114),Z1372,Z1372⟩,⟨(R Z2449 u107 107),(R Z7491 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3725⟩,⟨⟨Z615,(R (R Z5211 u38 38) u102 102),Z615,Z615⟩,⟨Z1643,Z6230,Z1643,Z1643⟩,(R u117 Z2866 117),(R Z4058 u90 90)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),Z6678,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3234 u64 64),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4418 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R Z5467 u114 114),Z922,Z922⟩,⟨Z2030,(R Z6782 u80 80),Z2030,Z2030⟩,Z3339⟩,⟨⟨Z287,(R Z4906 u84 84),Z287,Z287⟩,⟨(R u71 Z1174 71),(R (R (R Z5717 u38 38) u102 102) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2320,Z7100,Z2320,Z2320⟩,Z3572⟩,⟨⟨Z440,(R (R (R Z5086 u84 84) u90 90) u124 124),Z440,Z440⟩,⟨(R Z1469 u30 30),(R Z5990 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7589 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3783⟩,⟨⟨(R Z700 u80 80),(R (R Z5279 u107 107) u114 114),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1706,(R Z6362 u28 28),Z1706,Z1706⟩,(R u121 Z2953 121),(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4528 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R (R (R (R Z5533 u38 38) u93 93) u102 102) u107 107),Z982,Z982⟩,⟨(R u57 Z2099 57),Z6835,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3385⟩,⟨⟨(R u71 Z318 71),(R (R Z4947 u90 90) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1228 120),(R (R (R (R Z5745 u38 38) u102 102) u115 115) u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 Z2367 62),Z7275,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3632⟩,⟨⟨Z512,(R (R (R Z5141 u38 38) u84 84) u102 102),Z512,Z512⟩,⟨Z1566,Z6078,Z1566,Z1566⟩,⟨(R Z2584 u52 52),Z7779,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3860⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5334 u90 90) u93 93) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1845 100),Z6434,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u57 Z3022 57),Z4250⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4566 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R Z5566 u93 93) u114 114),Z1088,Z1088⟩,⟨Z2180,Z6893,Z2180,Z2180⟩,Z3446⟩,⟨⟨(R u7 Z335 7),(R (R Z5005 u38 38) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5794 u107 107) u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2423,(R (R Z7401 u28 28) u80 80),Z2423,Z2423⟩,Z3691⟩,⟨⟨(R u76 Z586 76),(R (R Z5192 u84 84) u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1602 u93 93),(R Z6174 u80 80),(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2842,Z3882⟩,⟨⟨(R Z783 u12 12),(R (R Z5376 u90 90) u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z6558 u28 28),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,(R u62 Z3182 62),(R (R Z4308 u90 90) u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4630 u115 115),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u7 Z1137 7),(R Z5617 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2242,Z6947,Z2242,Z2242⟩,Z3519⟩,⟨⟨(R Z386 u80 80),(R (R Z5059 u84 84) u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1376,(R Z5842 u114 114),Z1376,Z1376⟩,⟨(R Z2453 u107 107),Z7501,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3733⟩,⟨⟨Z629,(R Z5227 u93 93),Z629,Z629⟩,⟨(R (R Z1657 u80 80) u128 128),Z6258,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4078 u38 38) u102 102)⟩,⟨⟨(R u65 Z856 65),(R Z5424 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1990 7),Z6715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3257,(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4434 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R (R Z5479 u107 107) u124 124),Z935,Z935⟩,⟨(R (R (R Z2056 u36 36) u38 38) u56 56),(R Z6796 u28 28),(R (R (R Z2056 u36 36) u38 38) u56 56),(R (R (R Z2056 u36 36) u38 38) u56 56)⟩,Z3353⟩,⟨⟨(R Z296 u102 102),(R (R Z4912 u84 84) u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1193,(R (R (R (R Z5723 u38 38) u102 102) u107 107) u124 124),Z1193,Z1193⟩,⟨Z2336,(R Z7198 u80 80),Z2336,Z2336⟩,Z3591⟩,⟨⟨Z460,(R (R (R (R Z5104 u38 38) u84 84) u93 93) u102 102),Z460,Z460⟩,⟨(R u126 Z1541 126),Z6010,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,(R Z7593 u28 28),Z2507,Z2507⟩,Z3823⟩,⟨⟨(R Z704 u80 80),(R Z5296 u124 124),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6374,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 Z2961 121),(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4546 u38 38) u102 102) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R (R (R (R Z5537 u38 38) u93 93) u102 102) u115 115),Z1044,Z1044⟩,⟨(R u121 Z2126 121),Z6866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3412⟩,⟨⟨(R u71 Z322 71),(R Z4966 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R (R Z5759 u107 107) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2386 126),Z7308,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3642⟩,⟨⟨(R Z518 u12 12),(R (R Z5148 u84 84) u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1576,Z6098,Z1576,Z1576⟩,(R Z2635 u52 52),Z3864⟩,⟨⟨(R u71 Z749 71),(R (R Z5346 u90 90) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1849 100),Z6490,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u57 Z3033 57),(R (R (R Z4269 u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4586,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R Z5598 u38 38) u102 102),Z1105,Z1105⟩,⟨Z2187,Z6897,Z2187,Z2187⟩,Z3470⟩,⟨⟨(R u7 Z339 7),(R (R Z5011 u38 38) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,(R (R (R Z5805 u107 107) u114 114) u124 124),Z1358,Z1358⟩,⟨Z2429,(R Z7418 u80 80),Z2429,Z2429⟩,Z3708⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5197 u38 38) u90 90) u102 102),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1606,Z6190,Z1606,Z1606⟩,(R Z2850 u56 56),(R Z3903 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6610,Z1871,Z1871⟩,(R u126 Z3205 126),(R (R Z4326 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4649 u114 114),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u7 Z1145 7),(R Z5626 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2254,(R Z6972 u28 28),Z2254,Z2254⟩,Z3525⟩,⟨⟨(R u1 Z398 1),(R (R Z5064 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,Z5899,Z1384,Z1384⟩,⟨Z2459,Z7517,Z2459,Z2459⟩,Z3754⟩,⟨⟨(R Z650 u93 93),Z5239,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1666 1),(R Z6302 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2940 57),(R Z4086 u107 107)⟩,⟨⟨Z875,(R Z5434 u107 107),Z875,Z875⟩,⟨(R u7 Z1996 7),Z6720,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3261 u125 125) u128 128),(R (R (R Z4378 u38 38) u93 93) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27355 ok27355)
