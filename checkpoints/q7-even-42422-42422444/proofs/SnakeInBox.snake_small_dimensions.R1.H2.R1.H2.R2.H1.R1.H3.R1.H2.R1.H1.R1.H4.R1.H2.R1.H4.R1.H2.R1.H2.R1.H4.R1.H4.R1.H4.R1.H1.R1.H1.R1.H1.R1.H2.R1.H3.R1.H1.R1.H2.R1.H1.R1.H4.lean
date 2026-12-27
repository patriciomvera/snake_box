import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s23226 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 139650191573046) (lf 548899) (lf 548899)) (node (lf 3959857203) (lf 8265123239698251857992) (lf 3959857203) (lf 3959857203)) (node (lf 17114603743) (lf 882793493264105504) (lf 17114603743) (lf 17114603743)) (lf 3227975)) (node (node (lf 663565) (lf 109955995041832) (lf 663565) (lf 663565)) (node (lf 1432213954964701238) (lf 134703328591940) (lf 1432213954964701238) (lf 1432213954964701238)) (lf 57731273498665) (lf 3441023)) (node (node (lf 120407194820755) (lf 7822338316140471222316) (lf 120407194820755) (lf 120407194820755)) (node (lf 57729796874311) (lf 7453232278088559411208) (lf 57729796874311) (lf 57729796874311)) (lf 1108019663920054450) (lf 981886982677020730)) (node (node (lf 1035923583015338118) (lf 7527109351664846848054) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728711) (lf 675621314945531924) (lf 1728711) (lf 1728711)) (lf 17249018081) (lf 7379535382582227583000))) (node (node (node (lf 7158066364012550996100) (lf 15301640256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512784544503578662) (lf 9371981929517390020684) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1153045214564941984) (lf 101166210482214) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244383)) (node (node (lf 12013756563) (lf 125351036977192) (lf 12013756563) (lf 12013756563)) (node (lf 4765294659) (lf 5903624711100845686792) (lf 4765294659) (lf 4765294659)) (lf 15973564586) (lf 12483387450)) (node (node (lf 14966841503) (lf 1035927976698888244) (lf 14966841503) (lf 14966841503)) (node (lf 120410282221763) (lf 891813890416492552) (lf 120410282221763) (lf 120410282221763)) (lf 16712130791) (lf 981894679258415176)) (node (node (lf 1400875) (lf 9371972910223507357750) (lf 1400875) (lf 1400875)) (node (lf 1843353) (lf 6493992585651732906004) (lf 1843353) (lf 1843353)) (lf 3293463) (lf 426024))) (node (node (node (lf 1122439) (lf 126457528238156) (lf 1122439) (lf 1122439)) (node (lf 9076653869361651826838) (lf 1103464381204840456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 59930430971973) (lf 108863999836230) (lf 59930430971973) (lf 59930430971973)) (lf 3457383)) (node (node (lf 1237015) (lf 1144034160575987752) (lf 1237015) (lf 1237015)) (node (lf 55531042054213) (lf 675614716265152520) (lf 55531042054213) (lf 55531042054213)) (lf 17114718439) (lf 17046790270)) (node (node (lf 11208532131) (lf 123151745286196) (lf 11208532131) (lf 11208532131)) (node (lf 990904631520952460) (lf 909801896888844296) (lf 990904631520952460) (lf 990904631520952460)) (lf 1007707) (lf 10200875032)) (node (node (lf 97318390292645) (lf 9371900854828492554298) (lf 97318390292645) (lf 97318390292645)) (node (lf 104576584816600607743361050) (lf 891794097059708948) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162411) (lf 11543248940))) (node (node (node (lf 112711552835717) (lf 136354475212896) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916399583387) (lf 1103469879702585366) (lf 103916399583387) (lf 103916399583387)) (lf 57731273252903) (lf 3449251)) (node (node (lf 1261025489527668744) (lf 6863008545114027376684) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 8412634141899923931268) (lf 7305631303900850290696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1007699) (lf 9328656436)) (node (node (lf 55528894275589) (lf 981901273039798324) (lf 55528894275589) (lf 55528894275589)) (node (lf 1728707) (lf 6125012663782550487052) (lf 1728707) (lf 1728707)) (lf 14093884496544902529086) (lf 837753097467265048)) (node (node (lf 11879702695) (lf 1008922871206674496) (lf 11879702695) (lf 11879702695)) (node (lf 6510321749) (lf 720660609754202138) (lf 6510321749) (lf 6510321749)) (lf 3522871) (lf 14630469684)))) (node (node (node (node (lf 1204357) (lf 116560715481146) (lf 1204357) (lf 1204357)) (node (lf 12282388643) (lf 8486511190180933402696) (lf 12282388643) (lf 12282388643)) (node (lf 14967070927) (lf 87967910199328) (lf 14967070927) (lf 14967070927)) (lf 3195211)) (node (node (lf 401441) (lf 139646432870440) (lf 401441) (lf 401441)) (node (lf 140200551866543) (lf 5460866824533992112136) (lf 140200551866543) (lf 140200551866543)) (lf 66527500738633) (lf 10201686040)) (node (node (lf 981871590588432522) (lf 9150539918246993887276) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 44535120437257) (lf 8781397851398063046664) (lf 44535120437257) (lf 44535120437257)) (lf 958517) (lf 1116994971498381370)) (node (node (lf 26940786663461) (lf 9150422830154240180278) (lf 26940786663461) (lf 26940786663461)) (node (lf 1826967) (lf 693635711844433940) (lf 1826967) (lf 1826967)) (lf 3293443) (lf 1143997876692058136))) (node (node (node (lf 4630814725) (lf 112163608428616) (lf 4630814725) (lf 4630814725)) (node (lf 105015777091751) (lf 9371954912317672259668) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913024035) (lf 8191210143922015158310) (lf 6913024035) (lf 6913024035)) (lf 3375457)) (node (node (lf 46732801122323) (lf 954873077803057192) (lf 46732801122323) (lf 46732801122323)) (node (lf 14161584323) (lf 7231790284410349322248) (lf 14161584323) (lf 14161584323)) (lf 7315497005) (lf 13422911560)) (node (node (lf 53330676293657) (lf 900822184887795764) (lf 53330676293657) (lf 53330676293657)) (node (lf 14698504387) (lf 101164197412872) (lf 14698504387) (lf 14698504387)) (lf 2089207) (lf 1117002668079775816)) (node (node (lf 11745468587) (lf 1035930175722225722) (lf 11745468587) (lf 11745468587)) (node (lf 15101239497) (lf 6272640663966070390804) (lf 15101239497) (lf 15101239497)) (lf 3522841) (lf 13422362664))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (node (lf 16644513974) (lf 1103473177297993736) (lf 16644513974) (lf 16644513974)) (node (lf 107598678076773038304280644) (lf 130854232637544) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3285391)) (node (node (lf 100615582834835) (lf 1144039658134208552) (lf 100615582834835) (lf 100615582834835)) (node (lf 117111747289283) (lf 6051225685288554807304) (lf 117111747289283) (lf 117111747289283)) (lf 17248936113) (lf 9328656424)) (node (node (lf 11476983971) (lf 918844280247222324) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 5682263784414951669772) (lf 16040714443) (lf 16040714443)) (lf 893021) (lf 102264782405656)) (node (node (lf 95119232770189) (lf 9371954898024021098554) (lf 95119232770189) (lf 95119232770189)) (node (lf 122610245066955) (lf 828750302432985110) (lf 122610245066955) (lf 122610245066955)) (lf 3326251) (lf 119858310889516))) (node (node (node (lf 1433739) (lf 139653278580836) (lf 1433739) (lf 1433739)) (node (lf 855787295844221098) (lf 134700912672800) (lf 855787295844221098) (lf 855787295844221098)) (lf 131407143526599) (lf 3187075)) (node (node (lf 88520954912905) (lf 9371765739143089799212) (lf 88520954912905) (lf 88520954912905)) (node (lf 56629748359235) (lf 6125057697579801018376) (lf 56629748359235) (lf 56629748359235)) (lf 679987) (lf 125353654517812)) (node (node (lf 94569074278532) (lf 1117009263874179124) (lf 94569074278532) (lf 94569074278532)) (node (lf 1744981) (lf 828753600296828940) (lf 1744981) (lf 1744981)) (lf 141304358887647) (lf 1116976278524985368)) (node (node (lf 12819226795) (lf 1117019159478976576) (lf 12819226795) (lf 12819226795)) (node (lf 14832853205) (lf 738678306798600224) (lf 14832853205) (lf 14832853205)) (lf 3506491) (lf 16643981364)))) (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (node (lf 29140480991253) (lf 9150620998433449492552) (lf 29140480991253) (lf 29140480991253)) (node (lf 9371954918371161129118) (lf 792723701350400036) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3424597)) (node (node (lf 1543675923) (lf 1035927976698888232) (lf 1543675923) (lf 1543675923)) (node (lf 860289795624386718) (lf 6124949611188743929864) (lf 860289795624386718) (lf 860289795624386718)) (lf 13282196222757368004680) (lf 83571943931928)) (node (node (lf 10805829783) (lf 9150611975841031946284) (lf 10805829783) (lf 10805829783)) (node (lf 13490512009) (lf 7453250292487068925960) (lf 13490512009) (lf 13490512009)) (lf 2023543) (lf 125353654517824)) (node (node (lf 57727649128487) (lf 1026920777310011446) (lf 57727649128487) (lf 57727649128487)) (node (lf 14161600663) (lf 828750302298767380) (lf 14161600663) (lf 14161600663)) (lf 3547567) (lf 8486403077401597247512))) (node (node (node (lf 13221568645) (lf 125357748158536) (lf 13221568645) (lf 13221568645)) (node (lf 105015642841255) (lf 8486511200076538052698) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369789603) (lf 891817192172601406) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 117108257235091) (lf 1144024264971190312) (lf 117108257235091) (lf 117108257235091)) (node (lf 15235342531) (lf 666607518621007880) (lf 15235342531) (lf 15235342531)) (lf 1958119) (lf 14630871130)) (node (node (lf 123156108132504) (lf 1026922976333217844) (lf 123156108132504) (lf 123156108132504)) (node (lf 44535388921869) (lf 8191210127429340741640) (lf 44535388921869) (lf 44535388921869)) (lf 2023607) (lf 1035951068658057312)) (node (node (lf 12550758563) (lf 8486403096093294919738) (lf 12550758563) (lf 12550758563)) (node (lf 15101141145) (lf 747678908983590932) (lf 15101141145) (lf 15101141145)) (lf 3195173) (lf 15033172008))) (node (node (node (lf 900803497552822404) (lf 139652204838996) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16644513944) (lf 1103490769484300296) (lf 16644513944) (lf 16644513944)) (node (lf 107598678076773038304034852) (lf 107759119499332) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359091)) (node (node (lf 12282159251) (lf 819749693805723692) (lf 12282159251) (lf 12282159251)) (node (lf 125908377215173) (lf 7231817306008113594376) (lf 125908377215173) (lf 125908377215173)) (lf 17181819056) (lf 125353654517800)) (node (node (lf 15235113123) (lf 1035937872303685684) (lf 15235113123) (lf 15235113123)) (node (lf 53331750395977) (lf 6493920523659648335884) (lf 53331750395977) (lf 53331750395977)) (lf 2105533) (lf 116558433779736)) (node (node (lf 103915728511117) (lf 954873077803057216) (lf 103915728511117) (lf 103915728511117)) (node (lf 999920078253867162) (lf 8191102048734865047574) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391797) (lf 136350985551916))) (node (node (node (lf 1695879) (lf 819749693805658152) (lf 1695879) (lf 1695879)) (node (lf 855786745484361882) (lf 134702926594110) (lf 855786745484361882) (lf 855786745484361882)) (lf 131407143297191) (lf 3416479)) (node (node (lf 10805780617) (lf 9371783753541599313964) (lf 10805780617) (lf 10805780617)) (node (lf 179227241013314) (lf 7010501413119470108680) (lf 179227241013314) (lf 179227241013314)) (lf 2007251) (lf 837769595577647158)) (node (node (lf 125355869642884) (lf 1144034160575987764) (lf 125355869642884) (lf 125355869642884)) (node (lf 12544308438262509879364) (lf 5682272796012252938260) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1153061708850118878) (lf 1008889885857579032)) (node (node (lf 16040583343) (lf 8265060189303468556360) (lf 16040583343) (lf 16040583343)) (node (lf 14832804045) (lf 882806692772347936) (lf 14832804045) (lf 14832804045)) (lf 3375425) (lf 109963377180726)))) (node (node (node (node (lf 1597579) (lf 13690830912) (lf 1597579) (lf 1597579)) (node (lf 1387172460461588500) (lf 8412697194487219961932) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1585320401457348688) (lf 8191120071929467584550) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391835)) (node (node (lf 12013707411) (lf 981886979388424232) (lf 12013707411) (lf 12013707411)) (node (lf 1144019320927797406) (lf 7010393326728413020168) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 16040681643) (lf 1105972)) (node (node (lf 12819095707) (lf 100059853537332) (lf 12819095707) (lf 12819095707)) (node (lf 1486237360156401730) (lf 792708306576998408) (lf 1486237360156401730) (lf 1486237360156401730)) (lf 8523800679) (lf 918844284475113544)) (node (node (lf 57727112224777) (lf 8486403093894271664182) (lf 57727112224777) (lf 57727112224777)) (node (lf 2040021) (lf 7453205263087864905748) (lf 2040021) (lf 2040021)) (lf 3178773) (lf 9150503878454858579992))) (node (node (node (lf 11074183301) (lf 116561923440716) (lf 11074183301) (lf 11074183301)) (node (lf 7010591510958326464662) (lf 9150621013826612281444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859747) (lf 909834889216999492) (lf 1859747) (lf 1859747)) (lf 3457381)) (node (node (lf 116558434312338) (lf 1008922871206674472) (lf 116558434312338) (lf 116558434312338)) (node (lf 1613893) (lf 7010438362724686807048) (lf 1613893) (lf 1613893)) (lf 17114718439) (lf 15436177510)) (node (node (lf 2617548835) (lf 109955995140148) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 882780300735184904) (lf 112713566560397) (lf 112713566560397)) (lf 206716307161204) (lf 1144039659006836836)) (node (node (lf 26941055131661) (lf 8412634134196832010298) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909905947) (lf 101165002719252) (lf 52232909905947) (lf 52232909905947)) (lf 3326247) (lf 17046683688))) (node (node (node (lf 1155211) (lf 136354072559706) (lf 1155211) (lf 1155211)) (node (lf 11585104751532957909018) (lf 134699570298892) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1099004218327990436) (lf 3252619)) (node (node (lf 18143619768341) (lf 954857684640104492) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840311429) (lf 6051252706886319079432) (lf 125907840311429) (lf 125907840311429)) (lf 974947) (lf 900814492802809900)) (node (node (lf 29140078370853) (lf 1008918473160097844) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698586323) (lf 7453151215494289850380) (lf 14698586323) (lf 14698586323)) (lf 140753864720572) (lf 126454038577176)) (node (node (lf 846773498580123788) (lf 1008918473160097856) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1810525) (lf 999881587628425238) (lf 1810525) (lf 1810525)) (lf 3522869) (lf 524340))) (node (node (node (lf 927837191354269830) (lf 1116987273641295912) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 35738356244535) (lf 134705074077790) (lf 35738356244535) (lf 35738356244535)) (lf 1108012517094375590) (lf 3539325)) (node (node (lf 1269787) (lf 1026915279751872556) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 6494001586253917896712) (lf 1646665) (lf 1646665)) (lf 2023603) (lf 102263910039610)) (node (node (lf 1324114368224616482) (lf 1144039658134208564) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 12544308438262509764628) (lf 7010438369321756573716) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 17249067257) (lf 819738699360550936)) (node (node (lf 11879702701) (lf 8265096218100487585864) (lf 11879702701) (lf 11879702701)) (node (lf 192422991355994) (lf 999900283084193824) (lf 192422991355994) (lf 192422991355994)) (lf 3522881) (lf 123157516910646))))) (node (node (node (node (node (lf 1161964990027153412) (lf 12482773050) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3557187603) (lf 8486484168583169130568) (lf 3557187603) (lf 3557187603)) (node (lf 15101321375) (lf 882793494874718240) (lf 15101321375) (lf 15101321375)) (lf 3260743)) (node (node (lf 270345) (lf 125351036878888) (lf 270345) (lf 270345)) (node (lf 105015911309487) (lf 134703462613062) (lf 105015911309487) (lf 105015911309487)) (lf 66527500755017) (lf 3506559)) (node (node (lf 120409073901723) (lf 8265060173910305767468) (lf 120409073901723) (lf 120409073901723)) (node (lf 44535120453641) (lf 747672310303211528) (lf 44535120453641) (lf 44535120453641)) (lf 991349) (lf 1008908580441292858)) (node (node (lf 1035927981061849222) (lf 7822257256844736544822) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728663) (lf 5903651739295679725588) (lf 1728663) (lf 1728663)) (lf 2105569) (lf 7527109335172172431384))) (node (node (node (lf 1089541) (lf 15435874368) (lf 1089541) (lf 1089541)) (node (lf 11437512784544503578646) (lf 9372062994310682837068) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1859683) (lf 101166210678822) (lf 1859683) (lf 1859683)) (lf 3277151)) (node (node (lf 14161240211) (lf 126450682822696) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 6124985639985762959368) (lf 5033746499) (lf 5033746499)) (lf 15168258218) (lf 1105984)) (node (node (lf 8191210140627843104918) (lf 1116992771199516724) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758980291) (lf 909828288926007304) (lf 13758980291) (lf 13758980291)) (lf 2040055) (lf 1008916276754251848)) (node (node (lf 1342104577746755618) (lf 9371981917422762115126) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 2040009) (lf 828752501322055700) (lf 2040009) (lf 2040009)) (lf 3326231) (lf 12214255656))) (node (node (node (lf 1237127) (lf 136353133035596) (lf 1237127) (lf 1237127)) (node (lf 9076653868811560468630) (lf 1103466580228128776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 59930430971941) (lf 108864000032838) (lf 59930430971941) (lf 59930430971941)) (lf 3309929)) (node (node (lf 1252030384833749010) (lf 1117015860944044072) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 55531042086981) (lf 8191029983444245594120) (lf 55531042086981) (lf 55531042086981)) (lf 16040911055) (lf 94567328481320)) (node (node (lf 11476967587) (lf 125351036977204) (lf 11476967587) (lf 11476967587)) (node (lf 120960037978252) (lf 8191264170624869285896) (lf 120960037978252) (lf 120960037978252)) (lf 1007675) (lf 94568200896536)) (node (node (lf 103915728511147) (lf 8265123232001670463546) (lf 103915728511147) (lf 103915728511147)) (node (lf 122610379350227) (lf 81370840432660) (lf 122610379350227) (lf 122610379350227)) (lf 3195179) (lf 109962706092076))) (node (node (node (lf 94567463469188) (lf 139653010145376) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015911276699) (lf 134702523662358) (lf 105015911276699) (lf 105015911276699)) (lf 61029808136231) (lf 3473785)) (node (node (lf 88520954929289) (lf 819749694476828716) (lf 88520954929289) (lf 88520954929289)) (node (lf 8412670170696942895236) (lf 720650712538939400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1007667) (lf 109960223064116)) (node (node (lf 88255274378863047984037892) (lf 1008922871206674484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728659) (lf 828750301761896460) (lf 1728659) (lf 1728659)) (lf 14093884496544902398014) (lf 900803493189976088)) (node (node (lf 12819243183) (lf 1144030862041055296) (lf 12819243183) (lf 12819243183)) (node (lf 6510321741) (lf 6272640667264605274138) (lf 6510321741) (lf 6510321741)) (lf 3359035) (lf 15033172020)))) (node (node (node (node (lf 1335429) (lf 119859250413626) (lf 1335429) (lf 1335429)) (node (lf 12282388627) (lf 9371954905720602493000) (lf 12282388627) (lf 12282388627)) (node (lf 17114587355) (lf 6494001601647080685604) (lf 17114587355) (lf 17114587355)) (lf 3244363)) (node (node (lf 663585) (lf 837769590141796392) (lf 663585) (lf 663585)) (node (lf 140200551866527) (lf 5534653800828964536328) (lf 140200551866527) (lf 140200551866527)) (lf 66527500738601) (lf 83572212170776)) (node (node (lf 981886983952621706) (lf 9371900847131911159852) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 57729259970569) (lf 6494019600652427411464) (lf 57729259970569) (lf 57729259970569)) (lf 2040053) (lf 1144016569262653498)) (node (node (lf 22542605918217) (lf 9371783759039157452854) (lf 22542605918217) (lf 22542605918217)) (node (lf 2023623) (lf 6051252713483388846100) (lf 2023623) (lf 2023623)) (lf 3318163) (lf 7822320290746845429784))) (node (node (node (lf 9463472261) (lf 116561655005256) (lf 9463472261) (lf 9463472261)) (node (lf 105015777091735) (lf 9150611997831264501844) (lf 105015777091735) (lf 105015777091735)) (node (lf 15504023779) (lf 855775195645329446) (lf 15504023779) (lf 15504023779)) (lf 3408225)) (node (node (lf 46732801155093) (lf 1026930672914726952) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235326147) (lf 7305577260705321746440) (lf 15235326147) (lf 15235326147)) (lf 1639370194458083372) (lf 13691347020)) (node (node (lf 6510092321) (lf 918836583665713204) (lf 6510092321) (lf 6510092321)) (node (lf 8043708269824413548682) (lf 7231979435594699227144) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114783927) (lf 1144024265575612488)) (node (node (lf 11611234467) (lf 1116994970222854202) (lf 11611234467) (lf 11611234467)) (node (lf 16711950549) (lf 6494001592850987663380) (lf 16711950549) (lf 16711950549)) (lf 3195163) (lf 13690830888))) (node (node (node (lf 40134926082057) (lf 125358553464916) (lf 40134926082057) (lf 40134926082057)) (node (lf 136351858475160) (lf 1103475376321282056) (lf 136351858475160) (lf 136351858475160)) (node (lf 107598678076773038304280612) (lf 891817186803892286) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309935)) (node (node (lf 100615985504407) (lf 1117019159478976552) (lf 100615985504407) (lf 100615985504407)) (node (lf 125907840311491) (lf 6125012661583527231496) (lf 125907840311491) (lf 125907840311491)) (lf 2097390) (lf 109960223064104)) (node (node (lf 12013854883) (lf 954873077803057204) (lf 12013854883) (lf 12013854883)) (node (lf 16040714439) (lf 5903624713299868942348) (lf 16040714439) (lf 16040714439)) (lf 1711434936395595868) (lf 10201071640)) (node (node (lf 103915460059277) (lf 9150620990736868098106) (lf 103915460059277) (lf 103915460059277)) (node (lf 122610245001371) (lf 7305631311597431685142) (lf 122610245001371) (lf 122610245001371)) (lf 3391789) (lf 123156845821996))) (node (node (node (lf 1695883) (lf 136354877866086) (lf 1695883) (lf 1695883)) (node (lf 855787295844221082) (lf 134702523777060) (lf 855787295844221082) (lf 855787295844221082)) (lf 131407143526567) (lf 3219847)) (node (node (lf 10805780629) (lf 837764092986343468) (lf 10805780629) (lf 10805780629)) (node (lf 179225227747394) (lf 6272631650169745866760) (lf 179225227747394) (lf 179225227747394)) (lf 111830139851395718072385586) (lf 126453166161972)) (node (node (lf 125355869642914) (lf 1144030862041055284) (lf 125355869642914) (lf 125355869642914)) (node (lf 51132995625029) (lf 828755799320117260) (lf 51132995625029) (lf 51132995625029)) (lf 141304358887615) (lf 1143997876691861528)) (node (node (lf 16040452267) (lf 1144040757645852736) (lf 16040452267) (lf 16040452267)) (node (lf 14832853197) (lf 828753601639006240) (lf 14832853197) (lf 14832853197)) (lf 3522875) (lf 17046683700)))) (node (node (node (node (lf 1597575) (lf 136351925076026) (lf 1597575) (lf 1597575)) (node (lf 1387172460461703204) (lf 9371981927318366765128) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1843297) (lf 101166076461092) (lf 1843297) (lf 1843297)) (lf 3473749)) (node (node (lf 1812111379) (lf 1144014369366392872) (lf 1812111379) (lf 1812111379)) (node (lf 1144019321196298414) (lf 6272523563778688778248) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 13282196222757233557544) (lf 900803497418096664)) (node (node (lf 12819112095) (lf 9371972904725949218860) (lf 12819112095) (lf 12819112095)) (node (lf 13490495625) (lf 765686708812726280) (lf 13490495625) (lf 13490495625)) (lf 8523817079) (lf 126452897726528)) (node (node (lf 57727112241161) (lf 1035927976698970166) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108007568218308758) (lf 7010483405318030360596) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3383707) (lf 9150485864056349065240))) (node (node (node (lf 10000375941) (lf 126457259802696) (lf 10000375941) (lf 10000375941)) (node (lf 105015642841239) (lf 9371954915616207143002) (lf 105015642841239) (lf 105015642841239)) (node (lf 1892579) (lf 104465953325118) (lf 1892579) (lf 1892579)) (lf 3539297)) (node (node (lf 117108257235077) (lf 954875276826345512) (lf 117108257235077) (lf 117108257235077)) (node (lf 14161633475) (lf 5682272789415183171592) (lf 14161633475) (lf 14161633475)) (lf 2089199) (lf 15033491552)) (node (node (lf 15033704606) (lf 1035930175722176564) (lf 15033704606) (lf 15033704606)) (node (lf 42336231399437) (lf 7305793433487435923464) (lf 42336231399437) (lf 42336231399437)) (lf 2039929) (lf 1117015862219309152)) (node (node (lf 6862972516324592599178) (lf 9371846811632964010042) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16711753881) (lf 792714905257377812) (lf 16711753881) (lf 16711753881)) (lf 3162407) (lf 15301640232))) (node (node (node (lf 109960357789828) (lf 123159932829786) (lf 109960357789828) (lf 109960357789828)) (node (lf 1531963) (lf 134699301863432) (lf 1531963) (lf 1531963)) (node (lf 125909316706469) (lf 108858631127110) (lf 125909316706469) (lf 125909316706469)) (lf 3391859)) (node (node (lf 12282224791) (lf 94562295382060) (lf 12282224791) (lf 12282224791)) (node (lf 125907571875973) (lf 7453178234893030866952) (lf 125907571875973) (lf 125907571875973)) (lf 2097328) (lf 126453166161960)) (node (node (lf 8338730055520019054755) (lf 1144024264971190324) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1728595) (lf 828743704692031500) (lf 1728595) (lf 1728595)) (lf 2007261) (lf 119856968712216)) (node (node (lf 103915460010125) (lf 1026930672914726976) (lf 103915460010125) (lf 103915460010125)) (node (lf 999920078253801626) (lf 855785094336987158) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424565) (lf 139649520484396))) (node (node (node (lf 1433759) (lf 94562295316520) (lf 1433759) (lf 1433759)) (node (lf 12685107373) (lf 134703329247300) (lf 12685107373) (lf 12685107373)) (lf 135805189808295) (lf 3441021)) (node (node (lf 12416458905) (lf 900814488306450476) (lf 12416458905) (lf 12416458905)) (node (lf 15503794375) (lf 7305649318299359805448) (lf 15503794375) (lf 15503794375)) (lf 2007219) (lf 981884783653765174)) (node (node (lf 1368103) (lf 1144037459110920244) (lf 1368103) (lf 1368103)) (node (lf 12544308438262509879316) (lf 6124994653782087483412) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1153061708850118846) (lf 1026904284635496472)) (node (node (lf 1450033) (lf 9150503904843137646664) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 891813892027105312) (lf 1826911) (lf 1826911)) (lf 3408193) (lf 112162400469046)))) (node (node (node (node (lf 1335443) (lf 14227767360) (lf 1335443) (lf 1335443)) (node (lf 1499191) (lf 8412724216084984234060) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348640) (lf 828759099599880230) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3440987)) (node (node (lf 14161191059) (lf 1144016568389681192) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028272) (lf 630578719991365640) (lf 175926223028272) (lf 175926223028272)) (lf 15235375275) (lf 1138740)) (node (node (lf 14966579355) (lf 954863182198259764) (lf 14966579355) (lf 14966579355)) (node (lf 181425458995266) (lf 792708308187611144) (lf 181425458995266) (lf 181425458995266)) (lf 8523800631) (lf 954873081225707592)) (node (node (lf 57727649128457) (lf 9150503894947532996662) (lf 57727649128457) (lf 57727649128457)) (node (lf 1745049) (lf 720657309608706068) (lf 1745049) (lf 1745049)) (lf 3211543) (lf 9371864807339775852568))) (node (node (node (lf 13221666949) (lf 119860458373196) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 9372063007504822370404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 107764488208452) (lf 1876069) (lf 1876069)) (lf 3506533)) (node (node (lf 954846693886673028) (lf 1026937269984591912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 46734143692867) (lf 7231799291609604079624) (lf 46734143692867) (lf 46734143692867)) (lf 16040911055) (lf 16644104312)) (node (node (lf 2885984291) (lf 112155286831156) (lf 2885984291) (lf 2885984291)) (node (lf 120960038027460) (lf 8781532959386884407304) (lf 120960038027460) (lf 120960038027460)) (lf 206716307144808) (lf 1117019160754192486)) (node (node (lf 24741897609229) (lf 9150503897146556252218) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232909840411) (lf 7305793440084505690132) (lf 52232909840411) (lf 52232909840411)) (lf 3408169) (lf 11543150636))) (node (node (node (lf 1269899) (lf 139652607492186) (lf 1269899) (lf 1269899)) (node (lf 105016045559963) (lf 1103469879568367636) (lf 105016045559963) (lf 105016045559963)) (lf 134155788124324) (lf 3375481)) (node (node (lf 13745439023113) (lf 981879282806980652) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182341) (lf 828750301493461000) (lf 125908377182341) (lf 125908377182341)) (lf 974931) (lf 1026915282369413164)) (node (node (lf 55528357437477) (lf 1026932871938015284) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295916739) (lf 666609716033650700) (lf 14295916739) (lf 14295916739)) (lf 2089087) (lf 136349643374616)) (node (node (lf 846771849111306380) (lf 1026932871938015296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510321755) (lf 6125039693076896153626) (lf 6510321755) (lf 6510321755)) (lf 3359031) (lf 13422362676))) (node (node (node (lf 106505) (lf 1144008871808172072) (lf 106505) (lf 106505)) (node (lf 69823350956091) (lf 16443179112) (lf 69823350956091) (lf 69823350956091)) (lf 9076870067985174806694) (lf 3359103)) (node (node (lf 155035032051730) (lf 1144008871808335916) (lf 155035032051730) (lf 155035032051730)) (node (lf 44535120453701) (lf 828753600028393480) (lf 44535120453701) (lf 44535120453701)) (lf 1859795) (lf 900822189384204346)) (node (node (lf 1324114369164140578) (lf 1144040757645852724) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14832804037) (lf 7305586274501646270484) (lf 14832804037) (lf 14832804037)) (lf 2105599) (lf 7379517368183718068248)) (node (node (lf 11879694508) (lf 8486457146985404858440) (lf 11879694508) (lf 11879694508)) (node (lf 15101321435) (lf 101165808025632) (lf 15101321435) (lf 15101321435)) (lf 3547567) (lf 125356540198966))))) (node (node (node (node (node (lf 1106053) (lf 109963645616186) (lf 1106053) (lf 1106053)) (node (lf 3959873587) (lf 9371927884122838220872) (lf 3959873587) (lf 3959873587)) (node (lf 140202833862863) (lf 891800692518862880) (lf 140202833862863) (lf 140202833862863)) (lf 3293511)) (node (node (lf 401417) (lf 126450682724392) (lf 401417) (lf 401417)) (node (lf 105015911309471) (lf 134703462809670) (lf 105015911309471) (lf 105015911309471)) (lf 66527500754985) (lf 3539327)) (node (node (lf 120409073868947) (lf 9150503889449974857772) (lf 120409073868947) (lf 120409073868947)) (node (lf 57729259986953) (lf 8191102041038283653128) (lf 57729259986953) (lf 57729259986953)) (lf 958565) (lf 1026922978950807610)) (node (node (lf 1035927981531652230) (lf 8264979114614571089974) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1827015) (lf 6125012668180596998164) (lf 1827015) (lf 1827015)) (lf 3195139) (lf 9371783742546483036184))) (node (node (node (lf 2483101701) (lf 16643981376) (lf 2483101701) (lf 2483101701)) (node (lf 101717107957927) (lf 8412697198885266473044) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913040483) (lf 7305766428382346068006) (lf 6913040483) (lf 6913040483)) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 139646432968744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 6493920521460625080328) (lf 13356277955) (lf 13356277955)) (lf 7315693645) (lf 1138752)) (node (node (lf 1318945) (lf 1144014369366392884) (lf 1318945) (lf 1318945)) (node (lf 14698520779) (lf 101164197216264) (lf 14698520779) (lf 14698520779)) (lf 16712130743) (lf 1026930675532202056)) (node (node (lf 163830185680930) (lf 9372062982216054931510) (lf 163830185680930) (lf 163830185680930)) (node (lf 1646745) (lf 7231862348601457147924) (lf 1646745) (lf 1646745)) (lf 3408153) (lf 12482723880))) (node (node (node (lf 1368199) (lf 139651667968076) (lf 1368199) (lf 1368199)) (node (lf 136901614297241) (lf 1103469878763061256) (lf 136901614297241) (lf 136901614297241)) (node (lf 57731139018789) (lf 12348883024) (lf 57731139018789) (lf 57731139018789)) (lf 3342697)) (node (node (lf 152833727062034) (lf 1035953265466703912) (lf 152833727062034) (lf 152833727062034)) (node (lf 97926681079912863791333380) (lf 675614717875765256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911023) (lf 9328558120)) (node (node (lf 12013838499) (lf 136347495432244) (lf 12013838499) (lf 12013838499)) (node (lf 13893198023) (lf 74773770665992) (lf 13893198023) (lf 13893198023)) (lf 1007725) (lf 10200973336)) (node (node (lf 97318390292621) (lf 9371927876426256826426) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610379350219) (lf 5903651740395191353366) (lf 122610379350219) (lf 122610379350219)) (lf 3244331) (lf 112161729380396))) (node (node (node (lf 112159649513604) (lf 126459138850916) (lf 112159649513604) (lf 112159649513604)) (node (lf 105015911211163) (lf 134702523744288) (lf 105015911211163) (lf 105015911211163)) (lf 108203214782563847118798918) (lf 3506553)) (node (node (lf 10268893321) (lf 7379517379178834346028) (lf 10268893321) (lf 10268893321)) (node (lf 8412670172895966150788) (lf 8191075019440519381000) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 811091) (lf 119856096297012)) (node (node (lf 125905692565667) (lf 1026937269984591924) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698569923) (lf 6493992581253686394892) (lf 14698569923) (lf 14698569923)) (lf 14093884496544365527102) (lf 918817891967893528)) (node (node (lf 16040468655) (lf 1144037459110920256) (lf 16040468655) (lf 16040468655)) (node (lf 6241820749) (lf 8191102050933888303130) (lf 6241820749) (lf 6241820749)) (lf 3391803) (lf 15301640244)))) (node (node (node (node (lf 1597573) (lf 123157785346106) (lf 1597573) (lf 1597573)) (node (lf 12550824099) (lf 8486529204579442917448) (lf 12550824099) (lf 12550824099)) (node (lf 14967070879) (lf 828753601907441700) (lf 14967070879) (lf 14967070879)) (lf 3375445)) (node (node (lf 663601) (lf 100059853537320) (lf 663601) (lf 663601)) (node (lf 140200551833775) (lf 5682227753418909384712) (lf 140200551833775) (lf 140200551833775)) (lf 57731139051561) (lf 774702708119928856)) (node (node (lf 981886983751221386) (lf 9371927868729675431980) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 57729796874249) (lf 828755799051681800) (lf 57729796874249) (lf 57729796874249)) (lf 2007269) (lf 109960223064128)) (node (node (lf 57727112241189) (lf 900819985864589366) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630359) (lf 6125039689778361270292) (lf 1630359) (lf 1630359)) (lf 3449251) (lf 8043681219631762702360))) (node (node (node (lf 10000343173) (lf 119860189937736) (lf 10000343173) (lf 10000343173)) (node (lf 101717107859607) (lf 9371972926716181774420) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876195) (lf 855785096081817648) (lf 1876195) (lf 1876195)) (lf 3440993)) (node (node (lf 46732801122309) (lf 1035937872303685672) (lf 46732801122309) (lf 46732801122309)) (node (lf 13624729795) (lf 666607517010395144) (lf 13624729795) (lf 13624729795)) (lf 1957999) (lf 14228185172)) (node (node (lf 123705863954585) (lf 981886979388424244) (lf 123705863954585) (lf 123705863954585)) (node (lf 1679437) (lf 7453340364479616499720) (lf 1679437) (lf 1679437)) (lf 2023655) (lf 1144024265844047944)) (node (node (lf 12550774955) (lf 7527172404258653405242) (lf 12550774955) (lf 12550774955)) (node (lf 16711852233) (lf 7010510426915794632724) (lf 16711852233) (lf 16711852233)) (lf 3244315) (lf 14227767336))) (node (node (node (lf 9740205152083657170948) (lf 126458065109076) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 136351858475160) (lf 134702523547656) (lf 136351858475160) (lf 136351858475160)) (node (lf 107598678058756990325784612) (lf 891820483728162884) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3342703)) (node (node (lf 12282175639) (lf 1144040757645852712) (lf 12282175639) (lf 12282175639)) (node (lf 125908377182403) (lf 6272586614173472079880) (lf 125908377182403) (lf 125908377182403)) (lf 17181819056) (lf 116557561364520)) (node (node (lf 15235080355) (lf 981894675969933364) (lf 15235080355) (lf 15235080355)) (node (lf 16040845519) (lf 6051198665889813790732) (lf 16040845519) (lf 16040845519)) (lf 2105589) (lf 109961363914776)) (node (node (lf 103915728511141) (lf 9371981919621785370682) (lf 103915728511141) (lf 103915728511141)) (node (lf 120410684874907) (lf 720658409120333846) (lf 120410684874907) (lf 120410684874907)) (lf 3522861) (lf 125355869110316))) (node (node (node (lf 1302663) (lf 139653412798566) (lf 1302663) (lf 1302663)) (node (lf 855787295844155546) (lf 134701180911652) (lf 855787295844155546) (lf 855787295844155546)) (lf 127008828350631) (lf 3375485)) (node (node (lf 101715094446217) (lf 7527109346167288709164) (lf 101715094446217) (lf 101715094446217)) (node (lf 1468229558448218178) (lf 6493992579054663139336) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 2023669) (lf 136348770959412)) (node (node (lf 125355399856260) (lf 1008926169741606964) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132995624981) (lf 891813890684928012) (lf 51132995624981) (lf 51132995624981)) (lf 140204310388927) (lf 9371720692151699734552)) (node (node (lf 12819226791) (lf 1144050653250650176) (lf 12819226791) (lf 12819226791)) (node (lf 15101305045) (lf 828759099197227040) (lf 15101305045) (lf 15101305045)) (lf 3211583) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 139650460008506) (lf 1204363) (lf 1204363)) (node (lf 1387172460461703188) (lf 8412670172889455689804) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690051105) (lf 7010528451209908797478) (lf 53332690051105) (lf 53332690051105)) (lf 3490133)) (node (node (lf 1812127763) (lf 102258876825640) (lf 1812127763) (lf 1812127763)) (node (lf 1144019321196298398) (lf 6493884492663606050824) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 16040878283) (lf 1138728)) (node (node (lf 14966595743) (lf 9372062976718496792620) (lf 14966595743) (lf 14966595743)) (node (lf 110514207752328) (lf 8191120055436793167880) (lf 110514207752328) (lf 110514207752328)) (lf 8121147495) (lf 126453166161984)) (node (node (lf 26940786647049) (lf 1116992771199598646) (lf 26940786647049) (lf 26940786647049)) (node (lf 1843413) (lf 7231844334202947633172) (lf 1843413) (lf 1843413)) (lf 3178761) (lf 9371846792941266337816))) (node (node (node (lf 11074117765) (lf 136352864600136) (lf 11074117765) (lf 11074117765)) (node (lf 100617327796375) (lf 9371981937213971415130) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504007331) (lf 104465953521726) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 83572884127876) (lf 1026932871938015272) (lf 83572884127876) (lf 83572884127876)) (node (lf 15235375299) (lf 6272568599774962565128) (lf 15235375299) (lf 15235375299)) (lf 1958095) (lf 15033524320)) (node (node (lf 123156108132504) (lf 1116994970222805044) (lf 123156108132504) (lf 123156108132504)) (node (lf 44535388872717) (lf 7453367386077380771848) (lf 44535388872717) (lf 44535388872717)) (lf 1693419988264583272) (lf 1035953267949748324)) (node (node (lf 1417261) (lf 7822338323837052616762) (lf 1417261) (lf 1417261)) (node (lf 1117015867118911640) (lf 855785094202769428) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3260711) (lf 15435874344))) (node (node (node (lf 900803497552822404) (lf 125358956118106) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638576050203) (lf 134699302060040) (lf 34638576050203) (lf 34638576050203)) (lf 134155788370116) (lf 3424627)) (node (node (lf 6715326495144419672198) (lf 900814488306352172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125908377247941) (lf 693629114774667272) (lf 125908377247941) (lf 125908377247941)) (lf 974965) (lf 136348770959400)) (node (node (lf 1351717) (lf 954875276826345524) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 7231790286609372577804) (lf 6107603027) (lf 6107603027)) (lf 2007229) (lf 123155503644696)) (node (node (lf 846773498580123812) (lf 1035937872303685696) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990912328639266970) (lf 8191246163922941165590) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473717) (lf 12214255668))) (node (node (node (lf 1695903) (lf 954857684640038952) (lf 1695903) (lf 1695903)) (node (lf 12685099180) (lf 134703463465030) (lf 12685099180) (lf 12685099180)) (lf 1108016365720846534) (lf 3473789)) (node (node (lf 12416393353) (lf 954857684640202796) (lf 12416393353) (lf 12416393353)) (node (lf 15503777987) (lf 738665112659066888) (lf 15503777987) (lf 15503777987)) (lf 2023651) (lf 1035927979182309430)) (node (node (lf 56628540153895) (lf 1035953265466703924) (lf 56628540153895) (lf 56628540153895)) (node (lf 12544308434414017740820) (lf 6272568606372032331796) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1153061708849987774) (lf 1116976278525083672)) (node (node (lf 35737416605737) (lf 9371864833728054919240) (lf 35737416605737) (lf 35737416605737)) (node (lf 69825498701915) (lf 909828290536620064) (lf 69825498701915) (lf 69825498701915)) (lf 3440961) (lf 116560447045686)))) (node (node (node (node (lf 1597587) (lf 14630469696) (lf 1597587) (lf 1597587)) (node (lf 34638307581975) (lf 9150611993433217990732) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401323032608) (lf 792724800862027814) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3490139)) (node (node (lf 10403111059) (lf 116553870213160) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028256) (lf 630578721601978376) (lf 175926223028256) (lf 175926223028256)) (lf 15973761226) (lf 12214919222)) (node (node (lf 12819095703) (lf 1008906378532012084) (lf 12819095703) (lf 12819095703)) (node (lf 120410416455883) (lf 855785093397463048) (lf 120410416455883) (lf 120410416455883)) (lf 7986798647) (lf 954873081494143048)) (node (node (lf 10920940892388331929636) (lf 9371900852629469298742) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1843401) (lf 8191075026037589147668) (lf 1843401) (lf 1843401)) (lf 3227927) (lf 9371900836136794882072))) (node (node (node (lf 13221798021) (lf 123158993305676) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 9372063008604333998182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 59930162520133) (lf 999906881764573252) (lf 59930162520133) (lf 59930162520133)) (lf 3539301)) (node (node (lf 116558232961156) (lf 1117009263874179112) (lf 116558232961156) (lf 116558232961156)) (node (lf 46734412161093) (lf 7305586267904576503816) (lf 46734412161093) (lf 46734412161093)) (lf 17114718415) (lf 16644137080)) (node (node (lf 6644080675) (lf 116553870213172) (lf 6644080675) (lf 6644080675)) (node (lf 112713499443340) (lf 891787498379329544) (lf 112713499443340) (lf 112713499443340)) (lf 1153058410315284664) (lf 1144040758518464614)) (node (node (lf 26941055082509) (lf 8265096210403906191418) (lf 26941055082509) (lf 26941055082509)) (node (lf 104576584825608357357961290) (lf 882786897804951572) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3457321) (lf 100067101294636))) (node (node (node (lf 1400971) (lf 125359358771296) (lf 1400971) (lf 1400971)) (node (lf 103916399648939) (lf 738671711003901972) (lf 103916399648939) (lf 103916399648939)) (lf 1892455) (lf 3408249)) (node (node (lf 18143619768329) (lf 1116987273641361452) (lf 18143619768329) (lf 18143619768329)) (node (lf 8412670172896167502018) (lf 7010483398720960593928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 974899) (lf 1035922481624170540)) (node (node (lf 55528894308389) (lf 1035940071326974004) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295916691) (lf 666609717644263436) (lf 14295916691) (lf 14295916691)) (lf 69826438225983) (lf 139648178307096)) (node (node (lf 846773498580074636) (lf 1117004865827602496) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6241869909) (lf 828750302701420570) (lf 6241869909) (lf 6241869909)) (lf 3408183) (lf 13690830900))) (node (node (node (lf 270349) (lf 100059182432296) (lf 270349) (lf 270349)) (node (lf 69823350956087) (lf 12349038696) (lf 69823350956087) (lf 69823350956087)) (lf 66527500755045) (lf 3383707)) (node (node (lf 155037179535378) (lf 8486403088396713525292) (lf 155037179535378) (lf 155037179535378)) (node (lf 57729259987013) (lf 7010510420318724866056) (lf 57729259987013) (lf 57729259987013)) (lf 1859763) (lf 918836587625283642)) (node (node (lf 127005875364007) (lf 1144050653250650164) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295802005) (lf 675621313334919188) (lf 14295802005) (lf 14295802005)) (lf 17249067233) (lf 9371765728147973521432)) (node (node (lf 1466419) (lf 9150539933640156676168) (lf 1466419) (lf 1466419)) (node (lf 123710025195727) (lf 1071957877122252832) (lf 123710025195727) (lf 123710025195727)) (lf 3195205) (lf 126456051843126))))) (node (node (node (node (node (lf 1138821) (lf 112162668904506) (lf 1138821) (lf 1138821)) (node (lf 12550856883) (lf 8412724213885960978504) (lf 12550856883) (lf 12550856883)) (node (lf 140202833862815) (lf 891800694129475616) (lf 140202833862815) (lf 140202833862815)) (lf 3342663)) (node (node (lf 663561) (lf 136347495333928) (lf 663561) (lf 663561)) (node (lf 140200551866551) (lf 16442523728) (lf 140200551866551) (lf 140200551866551)) (lf 57731273269289) (lf 10201653272)) (node (node (lf 837756402512576650) (lf 9371864818334892130348) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57729796874309) (lf 747672311913824264) (lf 57729796874309) (lf 57729796874309)) (lf 958549) (lf 1035930178205564986)) (node (node (lf 8486322024707295297670) (lf 8486340043499488362550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2023647) (lf 7010456383720266088468) (lf 2023647) (lf 2023647)) (lf 3227907) (lf 954846689523925016))) (node (node (node (lf 2483200005) (lf 17046683712) (lf 2483200005) (lf 2483200005)) (node (lf 101717107957911) (lf 9371927890719907987540) (lf 101717107957911) (lf 101717107957911)) (node (lf 6913024067) (lf 7453340380972290916390) (lf 6913024067) (lf 6913024067)) (lf 3342687)) (node (node (lf 1220629) (lf 918844280247222312) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 828743704423596040) (lf 13624713411) (lf 13624713411)) (lf 7315693613) (lf 13422878792)) (node (node (lf 4362346521) (lf 102258876825652) (lf 4362346521) (lf 4362346521)) (node (lf 14698537163) (lf 999900281473581064) (lf 14698537163) (lf 14698537163)) (lf 17114783975) (lf 1035937874786959432)) (node (node (lf 102816082665643) (lf 1008908577555349562) (lf 102816082665643) (lf 102816082665643)) (node (lf 2039961) (lf 738671709728833556) (lf 2039961) (lf 2039961)) (lf 3490073) (lf 524328))) (node (node (node (lf 1630343) (lf 119860995244116) (lf 1630343) (lf 1630343)) (node (lf 12416630936) (lf 1103472077786349576) (lf 12416630936) (lf 12416630936)) (node (lf 59930162274341) (lf 122058139566174) (lf 59930162274341) (lf 59930162274341)) (lf 3244397)) (node (node (lf 152835740327954) (lf 1117018059967332392) (lf 152835740327954) (lf 152835740327954)) (node (lf 125907571876035) (lf 5903651732698609958920) (lf 125907571876035) (lf 125907571876035)) (lf 17114718415) (lf 102263909990440)) (node (node (lf 15235063971) (lf 139646432968756) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 5534689831825006821388) (lf 14966972619) (lf 14966972619)) (lf 1007709) (lf 100065759117336)) (node (node (lf 103915460059301) (lf 8412724206189379584058) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510733373595) (lf 6125039690877872898070) (lf 121510733373595) (lf 121510733373595)) (lf 3260715) (lf 116559775957036))) (node (node (node (lf 1302667) (lf 136354743648356) (lf 1302667) (lf 1302667)) (node (lf 102816351084699) (lf 134700912476192) (lf 102816351084699) (lf 102816351084699)) (lf 108203214782563847118798886) (lf 3539321)) (node (node (lf 12416393367) (lf 8412535047308448284716) (lf 12416393367) (lf 12416393367)) (node (lf 8412670172896167501956) (lf 720650714149552136) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 811059) (lf 123154631229492)) (node (node (lf 125905692565637) (lf 1035944469373550644) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569875) (lf 738667311682322444) (lf 14698569875) (lf 14698569875)) (lf 141304358953199) (lf 1035911484024356888)) (node (node (lf 11745452199) (lf 1144039658134208576) (lf 11745452199) (lf 11745452199)) (node (lf 15101305051) (lf 882806692369694746) (lf 15101305051) (lf 15101305051)) (lf 3440955) (lf 15435874356)))) (node (node (node (node (lf 1138823) (lf 125356808634426) (lf 1138823) (lf 1138823)) (node (lf 12550824083) (lf 9150611991234194735176) (lf 12550824083) (lf 12550824083)) (node (lf 17114587295) (lf 747687705076613156) (lf 17114587295) (lf 17114587295)) (lf 3391829)) (node (node (lf 1204243) (lf 1026920777309929512) (lf 1204243) (lf 1204243)) (node (lf 140200551833759) (lf 6051162634893771505672) (lf 140200551833759) (lf 140200551833759)) (lf 66527500509225) (lf 837753102903230488)) (node (node (lf 10805829787) (lf 8412724198492798189612) (lf 10805829787) (lf 10805829787)) (node (lf 110514274869385) (lf 7231889363602151653384) (lf 110514274869385) (lf 110514274869385)) (lf 2007253) (lf 119856096297024)) (node (node (lf 26940786663433) (lf 1008906378532094006) (lf 26940786663433) (lf 26940786663433)) (node (lf 2023575) (lf 6272613642368306118676) (lf 2023575) (lf 2023575)) (lf 3514795) (lf 8412616101106624823320))) (node (node (node (lf 11074084997) (lf 123158724870216) (lf 11074084997) (lf 11074084997)) (node (lf 135802102669479) (lf 9372062998708729348180) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789635) (lf 101166881767472) (lf 15369789635) (lf 15369789635)) (lf 3490145)) (node (node (lf 10182981044251920580612) (lf 1117002666804314152) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14161600707) (lf 8191020976244990836744) (lf 14161600707) (lf 14161600707)) (lf 24562753638) (lf 14228217940)) (node (node (lf 10805821592) (lf 1008908577555300404) (lf 10805821592) (lf 10805821592)) (node (lf 44535388921925) (lf 855758701360300040) (lf 44535388921925) (lf 44535388921925)) (lf 16577781943) (lf 1117012563684425818)) (node (node (lf 11745452195) (lf 8412616119798322495546) (lf 11745452195) (lf 11745452195)) (node (lf 16711950537) (lf 8191102047635353419796) (lf 16711950537) (lf 16711950537)) (lf 3277083) (lf 14630469672))) (node (node (node (lf 83572078723204) (lf 136353669906516) (lf 83572078723204) (lf 83572078723204)) (node (lf 136351858475160) (lf 1103489669972656136) (lf 136351858475160) (lf 136351858475160)) (node (lf 107598678076771388835266596) (lf 891820485338775620) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3482023)) (node (node (lf 10671546515) (lf 1144050653250650152) (lf 10671546515) (lf 10671546515)) (node (lf 125907840344261) (lf 7010456377123196321800) (lf 125907840344261) (lf 125907840344261)) (lf 1949872) (lf 119856096297000)) (node (node (lf 12013887651) (lf 1026930672914726964) (lf 12013887651) (lf 12013887651)) (node (lf 1071978770998051014) (lf 6272559594774731063308) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2105565) (lf 112160387203096)) (node (node (lf 97318390243469) (lf 9372062984415078187066) (lf 97318390243469) (lf 97318390243469)) (node (lf 999920078253867210) (lf 720658410730946582) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375413) (lf 126455380754476))) (node (node (node (lf 1433735) (lf 139654620758136) (lf 1433735) (lf 1433735)) (node (lf 846779546229620890) (lf 134702523793446) (lf 846779546229620890) (lf 846779546229620890)) (lf 135805726941351) (lf 3391869)) (node (node (lf 12416393365) (lf 9150422824656682041388) (lf 12416393365) (lf 12416393365)) (node (lf 179227241021511) (lf 828752500516749320) (lf 179227241021511) (lf 179227241021511)) (lf 2007267) (lf 139647305891892)) (node (node (lf 1026915284114751620) (lf 1026940568519524404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132995510293) (lf 101164465848332) (lf 51132995510293) (lf 51132995510293)) (lf 140203773386943) (lf 918817891967991832)) (node (node (lf 16040452263) (lf 7822338331533634011208) (lf 16040452263) (lf 16040452263)) (node (lf 15101305037) (lf 855785095008075808) (lf 15101305037) (lf 15101305037)) (lf 3350935) (lf 12214337590)))) (node (node (node (node (lf 1335435) (lf 13422362688) (lf 1335435) (lf 1335435)) (node (lf 11363716796102272647188) (lf 9150539935839179931724) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332689952801) (lf 7453250308979743342630) (lf 53332689952801) (lf 53332689952801)) (lf 3539285)) (node (node (lf 10403094675) (lf 954865381221548072) (lf 10403094675) (lf 10403094675)) (node (lf 1144019321196232862) (lf 828739306377019400) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 16040878251) (lf 11543863340)) (node (node (lf 10671579287) (lf 837769590141796404) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 828759097586614280) (lf 1663051) (lf 1663051)) (lf 8121147447) (lf 136348770959424)) (node (node (lf 57727649128485) (lf 1144014369366474806) (lf 57727649128485) (lf 57727649128485)) (node (lf 1745097) (lf 7305631310497920057364) (lf 1745097) (lf 1745097)) (lf 3260681) (lf 8412634115505134338072))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (node (lf 105015642742935) (lf 9372063002007264231514) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859779) (lf 891820490707484740) (lf 1859779) (lf 1859779)) (lf 3424613)) (node (node (lf 954846693886673028) (lf 1117004865827602472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8338874188302428700867) (lf 828744803935240200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1958063) (lf 15301959780)) (node (node (lf 15033704600) (lf 1144016568389681204) (lf 15033704600) (lf 15033704600)) (node (lf 59928551661581) (lf 882780299124572168) (lf 59928551661581) (lf 59928551661581)) (lf 1693419988264583272) (lf 1117018061242564708)) (node (node (lf 26941055131685) (lf 8043699252721969889338) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794139) (lf 891813891221798932) (lf 1794139) (lf 1794139)) (lf 3309863) (lf 16643981352))) (node (node (node (lf 109961364447366) (lf 126458467762266) (lf 109961364447366) (lf 109961364447366)) (node (lf 11585104751532957909034) (lf 134702523580428) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 134155788370084) (lf 3506547)) (node (node (lf 1253401) (lf 918828887084269612) (lf 1253401) (lf 1253401)) (node (lf 117111747289221) (lf 8191047997842755108872) (lf 117111747289221) (lf 117111747289221)) (lf 1007735) (lf 139647305891880)) (node (node (lf 55528894275619) (lf 981896874993221684) (lf 55528894275619) (lf 55528894275619)) (node (lf 1745107) (lf 7305577262904345001996) (lf 1745107) (lf 1745107)) (lf 1810621) (lf 125354526933016)) (node (node (lf 792728653582860428) (lf 1144024264971190336) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 999919527894007962) (lf 82470352060438) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506485) (lf 12482723892))) (node (node (node (lf 1695919) (lf 1008900880973791272) (lf 1695919) (lf 1695919)) (node (lf 1564735) (lf 16443179088) (lf 1564735) (lf 1564735)) (lf 1108016365720846502) (lf 3506557)) (node (node (lf 6789122479188201341064) (lf 981879282807078956) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8486430125394151096454) (lf 6272640657369000624136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2023635) (lf 1116992772475125814)) (node (node (lf 1324087979945549858) (lf 1117018059967332404) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 102762974726246480931749908) (lf 828744804740546580) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1153061708313116862) (lf 6863008534118911098904)) (node (node (lf 4362477609) (lf 8043735289215570313288) (lf 4362477609) (lf 4362477609)) (node (lf 192420978090074) (lf 101165807829024) (lf 192420978090074) (lf 192420978090074)) (lf 3506497) (lf 119858981978166)))) (node (node (node (node (lf 1597603) (lf 15033172032) (lf 1597603) (lf 1597603)) (node (lf 65425170161687) (lf 9371972922318135263308) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101304993) (lf 855785095410728998) (lf 15101304993) (lf 15101304993)) (lf 3211615)) (node (node (lf 14161207443) (lf 123151745286184) (lf 14161207443) (lf 14161207443)) (node (lf 175926222913568) (lf 5682263782215928414216) (lf 175926222913568) (lf 175926222913568)) (lf 15973761194) (lf 12214951990)) (node (node (lf 14966579351) (lf 1026920777309929524) (lf 14966579351) (lf 14966579351)) (node (lf 13893214411) (lf 882806691161735176) (lf 13893214411) (lf 13893214411)) (lf 17114800375) (lf 981894678989979720)) (node (node (lf 10920940892388331913224) (lf 9371954895824997842998) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 2040033) (lf 720657311219318804) (lf 2040033) (lf 2040033)) (lf 3277079) (lf 11543085096))) (node (node (node (lf 7231862348606289805445) (lf 125358016593996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076626847213796245654) (lf 1103458883646619656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 59930162520101) (lf 107764488405060) (lf 59930162520101) (lf 59930162520101)) (lf 3424615)) (node (node (lf 116558434312324) (lf 1144030862041055272) (lf 116558434312324) (lf 116558434312324)) (node (lf 55530505183301) (lf 7453160220494521352200) (lf 55530505183301) (lf 55530505183301)) (lf 17114718383) (lf 17046757502)) (node (node (lf 2886000675) (lf 119852807749684) (lf 2886000675) (lf 2886000675)) (node (lf 120960038027404) (lf 891787499989942280) (lf 120960038027404) (lf 120960038027404)) (lf 1040507) (lf 1144050654123114616)) (node (node (lf 11068532859376786243596) (lf 8412670162993851039802) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 104576584825608357357961242) (lf 891794095449096212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522857) (lf 102266124582956))) (node (node (node (lf 1663115) (lf 126458870415456) (lf 1663115) (lf 1663115)) (node (lf 103916399648923) (lf 134702523645972) (lf 103916399648923) (lf 103916399648923)) (lf 61029942616135) (lf 3424633)) (node (node (lf 18143619751945) (lf 1144008871808237612) (lf 18143619751945) (lf 18143619751945)) (node (lf 7822338331541218279556) (lf 7231844327605877866504) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1007715) (lf 102263909990452)) (node (node (lf 55528894341157) (lf 1144026463994478644) (lf 55528894341157) (lf 55528894341157)) (node (lf 1794259) (lf 8781316788803793485836) (lf 1794259) (lf 1794259)) (lf 14093884496544902529118) (lf 819738698689347608)) (node (node (lf 11879702699) (lf 981901273039798336) (lf 11879702699) (lf 11879702699)) (node (lf 6241869901) (lf 8191075029336124031002) (lf 6241869901) (lf 6241869901)) (lf 3424567) (lf 14227767348))) (node (node (node (lf 401421) (lf 4295393320) (lf 401421) (lf 401421)) (node (lf 69823216705591) (lf 134703328395332) (lf 69823216705591) (lf 69823216705591)) (lf 57731273498697) (lf 3408255)) (node (node (lf 1270064576834265106) (lf 9371846803936382615596) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 40136939708425) (lf 7231871349203642138632) (lf 40136939708425) (lf 40136939708425)) (lf 1728691) (lf 954865384912748602)) (node (node (lf 819750800901554310) (lf 7379535399074901999670) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 9003002017000365523092) (lf 8191029990041315360788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2105593) (lf 837753097870065688)) (node (node (lf 3691421747) (lf 9371900862525073948744) (lf 3691421747) (lf 3691421747)) (node (lf 140202833862875) (lf 7305793446681575456800) (lf 140202833862875) (lf 140202833862875)) (lf 3211591) (lf 136351656640566))))))
set_option maxRecDepth 524288 in
private def p23226 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd641e74d4986be0f426a3c1f900f1351613985589a8712fc03c4d41999a0a7269fc1ad093d34f62a584d7193534ee0d682689a7312cc2b94d379996326a30dc61b1a6b197c64d4d3380b201e2698c00902d134be2ab833a9a5b0fac1ea4d2b806e0192140c255050134a6219849c9a4f00ac0324d2588120d7c1e74d23822e02740834d2186be0f9c1fd83ce9a3f043c0834d1d820e042c05183ce99f310e467c4d1b8a5615c268cc3ef0675345e021811d00f134560f181fa898f131c2b84d13885a1152688c4b3094103b601680ec9a1f0fc42ac4d0d8532081c1374d0b828e10b40b64c77824231da684c4b500f1341e01e82de9a0b195c1714c7783e231da681c42d09453406100825699ff330464e825699fb0c4c02a4cd78426174465ac5f30535074e0e98558994f0a9416f46ff8aa2134a076c0ed009d1676062859d01f919e633c82908cfb31e40b7467b86960a9417b467983e215c233bc5290ae119d604a80c48ce715bc0f882988ce331f4227466b996e162c66b4661854a0b8a32cc54b0bf20a7232bc2ab055214022b5c1f10ad60a6232ac57d0a5210042b845ed8a62090a120c5c30bd908e611c84f90481158e29f85628c9f016c37f464d8a8619ea325c53f1969192629f8ca6877b15041de444d8a0a1132227c505089d085e2848216842b142410a42198a1208621bac50706e90de6283837886ef141c1bb43738a0e0dca109c5090425157e29f855e84af150c12b43c18a820f021dfc541077d09662a182588a77140c29d43718a0e0dc22b0c53f0ac1159629f856488a3141422844498a0a1122225c505089518fe33086548c6f198431f45df8cc2177a318c6610c6d17ee33886568b9719c42e540038cb2000a2fcc5fb0bf117ae2fd85ea8bb317ec2ec45cd8bf617322dfc5fb0b7d16a62fd85a88c5f18c4317461d8c62187230ac6310c29190632786408c73193c31c45878cfa161a2f7c5ef0c9919162f786448c4f17bc31346258c4a192a321c6250c85188e32486228b0b19ac2c245fd8cd617f22d8c66b0b61152e33c854a8cdf19dc2a546578cde152a328c6750a95191e339854a89d7195c27545878ca213aa255c6470955000e2c380028b0b16140014cfb8056013a660c5091981324602e8c90990700e4641432b80be0caa22bc50d08ad05fe022817e830f01140c34183808a060a0c0c045030106160228184836701740d942f7808e0bda06ac04301a9015e020805680cb0164032406380b2018a22ac50d08a9116e286845a88b3143422c437f8a1e0dfa29ec50b0a79318602d8c608213016c084410780b6041a086c05b02190146018805098af011462b4cf9886e008267bc111025d031e04a80c699eb1044679c35f07a9171e25985778af615da2d7c5c70b5d16de017804e8b13000c2c485b699e300741724cef828205b2029c041005e014a676c7ed04fa200a675c1e9052d33a62d585fe8c1319ac3044ce780ba077c03c4ce583e20a5a671c07303f5194e338865309d5222e13d888a8b5b09ec400459d8b3a16b2670c14303b1181e2f7860699bf050c0b44cdd83ca132a66dcccd053d3366410827b101d335e04a80c2834709540d14cd5823232e2663c503198d334e0fa829e99a309ec14d4ccf8cfe179633885e48b8f19242e3459f80b2073c2cf4ccd8cbe17d22c4c6250b1114de29b8ccb8a961974338866e999317542dec64f0b7914e6281835507ba14e22c7c58f0c29322e645841a998f144c29b46198ce21862662c1f3095a133232fc6610cbd183e338860e998714241008214998308041094cbf88fa31a233dc20504fe0962334c67d0cf632ba2f1c34d0821170633485c08b2719f42f145638b26158a2e1c66b0b85180632c860082f304fc0bc4cbd85460bc22cec6590b3932ee0f6823e8b6719a42d945ab8cd616aa65cc1e3052d16d608982968b3f00d4031458b8b3e19242da41718b1616da0b5c16b001605c2085c05b021532de09f817680ab010402a4cb58a26158463285348cdb003400f81688b2719ec2c982958cda152a149c29500e60a4a2f0c57b097215ca2c8c5910bc1327664e85e2829b052c0a685008a730dcc30a85390b1f163c3324cb3819a08fa658c515090614d2657c5131941325e64b85e2995b19742e8c6710ba1163632f858d0bea0a6a655c1f3053532a663c8020994f146c2b14ca582520a72651c5f10bb719f42ed4ca18a7e158a64fc67b193b19f42e74c7b842a174e2a58c7b0ba5326e281853899330fac2ac46558caa13aa308c6610c21169e2c785a6992f19f432d4c958b1a177c1114c938cc2174a648c1e90365323e1f583250675323620c8c8b8cbe19843164c898a3609f41104c878012007416f4c85828a050c137404f8082013a641c099016931b61568c6c990309cc1374c7f8c92167a37fc05d04de1bfa038c06b00e2008263ec54b0c6e31ee330867298f305140a3850098ef0d3403c4c7587de0cfa028c04101e20c4c0284c7387de0d0a638c073026531be020805298db017c1a2832a98d7152c14d866f0ce217ca634c5030a6e112c32e86358ce218d2633c3ef0ab1319632d8c638cfa19ea630c0a30211317e281848f0a75317628185170a710d761ad835d0041316e281853909ba084a62cc543040a09e412b4c578292079c0c34c5582ea067229ac5030a69) (q (ReplayFast.packedGroup 6 0x2edc00880051cc22efc5728bc300822ab25dfcae500820c0c1808ab095cb011c5df8ae5176d163e2c7853a9c93176410c4bb7808e01045db837d1c9e2a9a5dbc041176e39245928305188939265db8041060639245534bb7808e39245db4e6b89fe13e41c94e698a6a32b410a4e679baa1142732c469198d398e19983189b9b0f746e64ddb9bb6330a600cbf706062fca5ffcbff06063002572c37d01de2b92730c37d01de02da72fcb2905fa2c7a72ec4dd0429396e32e85d11ba52efe0208aab177e0c345e04b3785fa2cda72cc60105e12c1e2158456831306245834e5781de38e272ac4250891394e17f8c509ca3174410c4e4f976e0c145dc4e4d9c9a0c2c17f8c429c9b30dc1828c3e9c970bfc61d4e498022001405e4e478a1a1562722ce110a7535d61ab83f11ae9390e289855e9c8314b4219847a9c7f0c9424e4e3d84f632ba71dc5ab01f938e60088005016938be32e8e2b8ba2084a709cddf0a751c4e03680d7026a1c4a6f6cbc71641364e023804116420c045944cd7808e010c0208ac506022af25ecc04700822b9c1808ae097ab129c6f64bd18896137c3234bcb808e2f2c181830917752f2e023804115560bec5544713808601043894bc987b6158a5e3c303061230da5cbc0ab06f12dee0ff8cd6956f37541094aaf84ee090a389c6cb0e262a9c02180410e63036455b471380861b2c0208ada8d971b2c06e80df16ed1b2e5c880db17911a4e6c980d707462abc5ec8399070e011c02280430d261b2c06f80db17962f3c5e88bc68d97364c1d18aaf070e0e6406b8bd915ca1a4c02186cb16f61a9a365c047172e2e7c71786ca8d27035c5728bd9008e01140208013000a384c5508ab115462aac230869305fa2aa41718e2b0e2604a43984baf958203645564ae58022001405d4aaf87320e8c6c98e39155e2eba365c3050d952abe06b8011000a02ec5578bd501b603745ce4aaf808601045618aaf15c938e606b8bd980da04d25eac04700862f645ea8bd1860a064c3654aaf81b22aba5d7c0d7008a010c0208011000a2c145e880db01762eba6c9c3a70d0d18a66c986289c6f09f43248b1b85361c8e2fc86848313062458d46938e461a4c094870c96f7037406f8b81060a2dea5bec0dd01be2df25ebc30517ad2f0e1828bc29c6b06445764e33838207ea718ce130d0d38be022804117672e7c5c6819315412a965d98aa503262eaa716cdc5198538ae02380451c5310ac23c4e27809e002c0bf449b8932126c23a4e258056015267ec03119f901c603882f69c470d2c17b4e218af6131a70fc3391c3b0a9c19545ef8a5615ca07fc3bb01fd0c761f5831d1a49167604a80d90b3917260d285c90bde12ba70dc2db0072116270cc1291c2f350429d4e158fca1d5c055884a9c271a6405586ac9c23197431a84489c1f12e429385709c1b145429a4e0b86ae382629885009c0312947004e07805a0152702c0cd0a620e947014dc989b613746e44e0386be0f3c17383929c030afc24484489bff0b046bd4dfd864a0d026fdc42b08a9360e22b8455007a360a6fcc42d0352127a6fbc3db07ea0ef26fac2c705a60082678c00919e137ce13e829c8ba714242e94df18c7a16fc0ce4def88560bcc23c45e18a4e17826f6c15b08a137ae291853c9bd3005c0bf4de79b3a106a6e7c3ef1b9d3796275861506e1378e25685609bc312c42664ddf8cba17446614ddd842a376e2ec86671935376602c800700ba005c0b681da9baf112c6eac6390ba9374e0ff82148ba7174c6604dd18cba174466046d19ba205640af86d09ba31b140ad86e89b9f017c02c833e9b9b0d541b94dc380be016c1f48dc29b971a2434d80ab0d5d37261b98dc7842a37162ec86169b870d641ea4dc1800e005c0b44dbf8ca218e42244dbd885614026ddc1db000e005c0b64db980be01746884db78a2e36da64acc950d01088e2c882229b5b17646d64db78446326c2c8c5910ccd18fe31f86809b6b35fc1b84db3896613426d8c5030a6a19746d7c6350bf6137c2254dad8cce14d26d5c1e70292060245dc1e11b5522a645d88b3057e22a20a7c14f02a214026d5c141030136a608c8265020d369e28c85609b4b044c03c4da3822a01e26d0c1df0382316e0a181b28cd30a742f985f50ba2197c62d44698cd2196a158c385056215c423482f681f7025407d4d9f83c60a426cec62f0cdd366e01e80209b3315f42b84b7f81e201521a2c13b036e0692176c45f05d90b9e1a282e696f72dfc1c28b7a9b2f046413281e90521365664985f49b27318c2af4d91884a112a6c7c6110d010fb61f685589b1b14946c5c57f0a7902fe04b8106817302fc00480b89b130ae41b84d8783d20a62173c2ad05ed0b7616e800d05cd36162bf85589b070a9c16f4d8183fe17641094d7f8c2a19ba6bec3f507b6106a6bdc60f0c6a112427283709af30d641bf4d6d87d6144c2168325079e35b424e4d77895a157a6bac2d506fd35ce0668d718a620e4a6b7c531047935b625683f30abd35ae0ff827d04450aa627d845708aa00f415482de9ad30c946904d678a62033411e4d65835a32026b1c3f307a13586216849c9abf09dc1354d5d87d60c941e74d5b886200826acc5510995355e30a8665193535562898c9a9aa7197464d4d51825210726a6cd4d0429353e218842f0041353626e8c9a9a97) (ReplayFast.packedGroup 6 0x28827bfc1290eb53df66eb82189ef7081c14182689ef3210c1f188609eef09f462e8ef30cb6105463186489eeb21741f1883e9ee70f8c40c4f7190c60f8c4224f6f8fc60f8c3ee4f6d87d20d647b5c03d00720dfa6afccaf01f2357a6c0c5091b013da60fa8c6a9ecf14242fd4f639ec6211a2c6c58d0a693d9610382709ec70f6c4244f6184fa2dea7afc4a70bf521ce0af815d10e528661ee83e514313d761ee83e512ad189631286049eb702ac1b94f5985820dc27abc58309953d5631885f49ea70f7442d4f5186aa36d26a9c1ff0ca6354a7a7c2c31af53d361ee83e110a53d2e1ee83e114653d260558dc89e8f13e427e84749a1b0424686826c9e8b371c1bc487b82ba21ea7a1c3e10ff132fe2128515197d248628a89209e8312345f44d5b88b6115c16c8d5a995709dc6554f3f8bf23cf66c9829e9e6712b47994cdd99ba134a54ec12915393cee2438b9e9b7b14c46de4db58a0e36d279cc0ab0e9938be7178c5c9e6f0f8440f4f3587c21f8a2d4c6170b520382799c1f3099d3cc60ff82129c9339242a54e9b8afe132a337c66f0c2a152c2ec8e9a856b007c00682b49e5f049475b4d819b02152a6c9c1f309a50ad615a82a71b253cb6795883907c62122795c3e507c220f2794c03500c93c9e6a384d29e4b145478a4f2183fe3c82791c63b0c7a176430a8f23042d3b760f981d49c1b11f47064dc99b923b72791c4e906ed3c860aa82129e3f0d242684f1d86ce04141e84f1b82ba364278cc5d70bb218542a584e106ed3c5e29f85131e2b142469b4d0d82123432746ce8d0ae93c4e103828504d13c466408f0f84d204640844f0d98fa112a717c1ff1c5d3c2e0f884d09e1301840ec4f0788563c162968500918b123c24188c49e07070c2684f018a7e2a7277fc07505313bf626d8ca09df714a42804ef9873602d269ac5e70a2634d277bc09701693bd6281850512ed1c36009870c9de709f46a04ef182320a5a5e5cbcb053d3bbe28585810ab1336e66d8c9a9ddb09445354eeb8a3609f42b04ee99a8e134223dc52d08f5327664e8d00992f09ec6638c971a013b9e30a863a995b330c6568cc69a3701d468d4ee5856a0a9c22a4ee382a2050c22b461b8a26186c7684eb19d621a02770cc9f0ac13b7e08b809d02113b7664d865d0ba2183c74d4edb9c5e14ea76cc65d0a7539762fd86470cba324c72e85349aff35fc1bb4ed7850a08f276ac0ab0eb93b4e728865c9da30d546fb4ecf86c61402766c4fb07253b2e13b8e649d930d8c0688d709d8f02ac3a54ec589f603440524ec381a20d8c0524ec187ea399275fc4ad09953af61d9804e9d7715fc2694d858a16361275cc00d02d93ade2c184209d6b355c1bc446988d2326a72dce5b18b935066a08c5c9d670b640b384589d63197c6634eaf99260852756c5030a0e25a2755c10f00f13aa605587549d4f13d474e4ea58a7e17ec32e8cc68dc7004c3714ea3862603da750c0130d4d37161bc8dc504311c6e009871a9d3f04a43a24e9d8856380a74dc37309d2085274cc53f0a2634da665cccb0a753a5e289851712490ac61c582b0955b11f45564e2783c2389a59bc305166d37f61f58dfc9c17143c7054da583c63692740c58309a5052e0a58e809caf046c72b4e39823638e274ac27d0c9119ce09086729c1f15ec7074e93805631ba748c34d03d601e2747c53f0ca13a3627c82689d1705040bf4e89840e08ea743c48102b6129c6c84e858c6a16ea741c01b001205b2740c225030539fe0a081829cfb13f423c4e7b885a115a73cc34d024215bc2084e77827e05ea73ac40b1a9139ce2be85749ce300e405e4e6f87ba0f9441d4e6d86062f0a730c52f085611d2453c2c30582229a0bbc13902ed397e1ac83d0817f046c05f42c580520c1c22282c49a370a5c68d82909caf0d1c1e584109c9f10dc191849c9c9b393472787bb02ba1f32727c15902b61f92726c79f0f66057c3d04e11801a02d26cec52d08e9335e0a08186989f06b40ea4bd983c206025ebc03700c52f062528448955b14542128e110a69004e0098aad0086010466b8ac0955b2ab4009804306062f5a5dbc3f106fd189e1ee835506e1004e0098bc104a2004c1cc8e310c4d03162af8c651935004e55686271782313c00980c501e6022c5ec4b418b1a14ea54ecd9d0839031606b8091008a01045a08b03054603142d1860705e211845a24013976e0be40098005153a0e6c16f4a9d976e313c5e080f300820ce454e808100fa2b8a54ecc4f155a010454d8301153938e61e581089b2705a422c4bb7976e313e5568bc101e6020c1818305181131362bd8558979718bc2fb4bc180822f046c98b2497832ab4182830318892eee04880c4955b2eec0238aad18860c346204aad955a2f025e1cbc306120c2c6294bc3989a0c346274bc197762f040238c07061a30125e0c08317752efe1f5833e977701040238b21155a2b96570808b16792ab6079806d025d189e3138ae5008e01045568e5f16412ab657286271cae2ab256fcadf15c60bec5704bb7808e01045db8b33167a0c1c59f4bb7966e2ce417d8b44966f0c0459b4aad80822f2c5564627976e0c2c3138ae5008e39340238e5717812ede0238ae50c4e30dc72b8bba8c4f2b940238e4d15ca0bfc182862701de2ef2313cae505fe0c1471c8bbc87ef0fdc31385a295cb))) (q (ReplayFast.packedGroup 6 0x1c342988397049602ec389469d8d0e0e9438646878d66004c34e81290d4e1a1a351c27920c91a7635185111936199c2fc829d04ee0fcc2e386bf04fa14c434e506d87c617ea835c08d053d1a8e35185310a52144464d865b18c61a7474a86bea0d30c5c24e50678bca41961008258a0c70814110506181f2193263ec2d108a92f0663e8bc09917322c6584f8587c23e12644c5230d751a9e1d286a6962f3bac58b8c88a0bf036c06c8ae69ec7081413c82209a7709cc69d45899a7e06b47c3417788e2319209cc1390b1205da7afc0d917750a262bd82889e9b3d347b14c4f84e6313a4b0c3e712c1271629f89c49deb142477a4ca9805e32a2710c5051ebd36be2828dae9a870f7c32344bd897a350a202c4051c4141760f28da29fb33f64809505b87ea192282cc03100a9415e02c805f0681415602d805f07a9414e173833aa0a3034411f4ecf80de3b3a827c4ff1add413612a83bb0e01412e21782cd08a9412622d8457085e0b7a237c46f0a01411e1aa83768eef09ec3bb4fbb82420a5a4f8cfbb07c20f944f850458a5e11e24f6c43102ca115a4d2c9a513d93f4e21884569ebb14c47e94ee184f63b846604aa7896e077c268496187f63522398cf5d12c20f7c4aa46cb8d962b6c3988aa6a0870804819504185aa0d0a47bc62711ed27162a08543138940fe166835b06fd40f6258849ea07713746504981a056260281cc1a11a0140de02d805d04dd404613d90108db309dc7db468d8d1a1b0c02586d8a037017c80d4e578822395c135c12104d540d62a884cc91c309f413d88e0a06709ec12c503187c21072817c06903f540b611d85ed04a123362478483119940ae0378e0986be3822814ccf507a5409e03b81fa83bf077c0f2849ea04b10b458384b11b42127a811c1df0365408613b864aa00f10b422b9007203f00f422a501d83ea067a7eac4fd028a3f5204ec117013a0352698c01b1a61406e15380209d4b140c752501987ea3ac2159c2b306553ab62848eac996703346598d6f202f07b40c050158a3635aa4d2c9cf04f22692809c27b053940467db8d951981403e2168d610946050c8044c0198022b6a806ce23099d306e2588d608447144c1118d54953b22bc4618351116d2656297806f0a0125fe60d8994916309ec4bf489b9426121445848959126226c13c88a4911b0f8c54e488b912a222c446419d82b20672514c1591981289e5138a28813f08fc04f8500918322fc31388c0a0170c041868b209d9f14c47675009894612dc0d95007885a128c66f84569a6f140c7d98d3680df0824803406d808a01bc036438f871e0e0c28050078416008244ac27d04fe2252632c1ef030127a62898c649397157c2b28519139609ec4f440c58a2603124d5c4db06e126564d5827f132930be5948c2f031e308a802cdf5200714c41b1820b0a0122062418880a0030fcc7584cb38a6232ca7ffc2011db53ff606682389ff735cc1da4ff984f6095a7f8c2790f09306e13e827b1311034e0698d70962f177c340409b8132026c28043b3876614f21b0cff11836064c58b42b786c20ada7fbc24504753276660827b19393fd610081ff13093fce6e88cc6993f327c775406d808601b414b82388807100c069839296f709e45bd4ff18322066c57d4fef82ea245a758ceb11c8515b62b685009efb057c7be421184220dda7f6c52d08ed399e73382129f3f057c7cf4feb84a208fa7f4c1e305313f7e13e829a8ae70b0c2b945cd8b9a06fa797c7230ac127ce1f98f2e8ae70b044f94289851212fc2b94f9b9f36112a7a8c2c906fd357e2538f50877f0d5432e865b0c32318c6af83be88d3144c2344f518a0a057c32386311926086410980a709ce3f7c1bf4d3d87c2141469e85fb1ea2111476c4fe79e6226527a5c57b1e953f962bd85729fc715ec2f74d538a2e354a7a5c4b9099528a67a58a2890f7057c43d4a2787c20f6c513487b90f6237a7f0c2450a7919be055866e9fbf0ae422746298c52106a64fcc9f1e6117362e6863c93ef0f841ed89f69fbb0b043134fdb994a3f666ca82149faf05d42334fd588aa00f40b44c65993631942b04e998a063a627e9c3610a010ece1d982469b8f02ac6e38dcc953b0d4454e4fd18572189a7e7cdf508a9361e1378d8704d53f162158fc49f9b02ac6e64fcb897a132a7e4c1ef02fd3f1e21584589f8b0bcc6ce4fc387e615d27e0c129053d355e28b8d570c4d32366468c9a8bdb03342f64fbf8016007c16f4fbd89b636d26dec50d1b793eee4f783e313f134f669e85d90426138c26e8d369f7307fc28b82209f6f07d414d4fb59f5a09a27d9c5130a2e14544d14ccb8a06332a7d8c26b04da01747d64faf80b601741364fad841a083c0104c7b8a1231ea69ec6671a79125e13484970a013eae2868c4c9f53144c6ee4b1b963615827d3c15904253e9663c81689f4705647984fa18a2e3c527a8c5411ea13abe75784d709c637727cfccc71f3b31a432e84e71c553e6e26e8ab69da73b4c29d4d81894e36027cccbef17fb2ff42ae8bf89f2f0fd474a4d8182be36027cac15f02ba21e27c9c86107b621627c8c48b11093e3e3f183db0fc13abe2818eae9f1b0d4420c4f8b903a0f6c40f4f898a5e0a6229bc5030a6d3e1e27e82689f0b322c64d4f83840e382a7c0c48b0f713abe78a864709ba3aba510c5130a2a) (q (ReplayFast.packedGroup 6 0x13ec23c90d3211a160c29e87370daa123439440d588ba2bcc06a838901fe370c1db805f157e0a8c02c8a8b0032001c02d835f05e234b42ff82e50c12398c55d40ff84622bcc03580670032001c20880ff072a0e741718b370e51035607d823100be017402d80d5159a2c4455a8b1507760cc206ac135046203ec198806700be005418d8b43066603541d3873f07ea0e84399433380be08ac591431b846203ec579831b066301a4033829900be016c297822b046e411427d83d71b161cba18dc2a308ba01a4033805b05e218140b88299043608dc73b8acb07762c1209acaf3026a2b0a177c37d05c504d602f8abf0546016c55983bb08ba0c6c72c860a81f708c457980590dda04d437b870905de03ec545808115810bbe09a86f70e120eac035801900ce017c02c800700ba016c07f8dc305de0cf45498b11066633d41f583a305ca0cc4589433380ba017c58880591526006400383af05c60ccc587433d81fe370c02f80590032001c02d8255151a2b4c2d583af05c62b44199c33d166e0cca2d5c05b00ce0e9c0988ad501162b1a177c0ff1b8601ac00c8067001e017c003805b05de33d42ab83eb07463ec41728b370df50bbe6e1805f0032001c02e805b075e0f9c17183d509fe2cdc13886fa81ff01ac033839f082103ee09a86f70e120eac22e805d00b603fc56b8b1504aa03ec02f8cbd168503fe22e805f0032001c02e805b01fe2b4c58882550b560bc417782a105f22cd4301c39905c516ae02d805f15a603ee2ff85ab01f503fe22e805900b632f42ff85ab0c061c0c5468255012a03fa301ccbd0c06188c63f805d00b62b3404a83bb018e2a6c13f83f88e07117402d870301022b521d5c45d00be016c5968acf07562ae43818b308e13019c00a80e701a90eae02f8b2d00b22a6400c80070e120ebc1d582e3166e2cac19e833386661c62384c05f165a016454c806b0032019c003805b19ea10441f58dc307460b945978331966e0cc438c4703812a0eec65e8e3b0bfd1bde2908d8a826b14846c5805b00ba3d940338007002e09140b686f70e2e1b2438286c70d1e1b7c37c848d02ba1bec1d78703026a04a456c46c9800e005c0b6805d00b609ec38886e10e121b2238bc007002e05b402e805b0e721c2c36b86ef0e13057438b46f780b22a64033812f00fa2b72376c6f700b601747b287090e6e001c00b86d516321bb237bc24904621cfc3768737000e017400b805b0dee3d9438486d5163305b40ae8af10e2f2b2412a8aea8def1bdc38b827d16392c2e02e805b04e609b254dc05d00b62b3458a8cbd19d203fa293c0590a4e2a540468a9a8a4f01fc0408b18837b2a4c57581bd161508c629384330461434e034806704520a62579c007002e05b4579869b0d6e057434a508d8032001c6e7908d062943461af83d68b3f155c2a882cf0686116c2cf84d2a19f15442598f031cbd433640683e110112dc600e83651a5a2dc41e750cb84e607140f1826f023201e2864c84f07c22182863c54920bb122c82e50c587c2212a861c80b07ba2022860c80b07b6203285fc021020a3ec285ec3e3101942ee216801d035a083c69f8d0319020d24082832aa173017402f8d02a16f06b413990b580ca076a859c40b0ced3cbe13d8f2f20253f0e13d8fc320252a1652a8a85150d427e185830d060a29fc84f8a82a1630fcc6ae50af8aa633d402d8078950b0c0c54250ad8c6a42ae71584e7089942a62528f9aa14f21a40ae87b89b5b145c6d68f30a14b092453d50a382ba1ec2850c4e70425418e2539062a13f00f4330c50d0a1e198284ec84f01561fa260ecc1d0995426e2978242a13310cc24f4ff382ba3fca7ebc51d1fad425e2598579099542560878130999333240ce509384f2316414d8edd83423b7267fc20119fd026e04d8020a12334b4847c0bf079d418e0af8f9a8463130423a417f846205fa82ec15d1f353b3e7678020983b0d3482e4c118a52103c2ba4c0f84fe145c24281950b22331a135c11b04d506560ba9062831306540c48af4832b06540c7818b1821065660781951839423617283a905c13e7e28984a71f3d422e28783e90ab142261fa8e42a10f14243f4503d87ce04227b1c55703b138e60d6826d04d213f40508e39094530c6219903c93d712c469449a99862118460f499393d626a413f89929be714740ba8f628e471c8c6f95085918e221c0af887891cf05640ad897691a3234448f815911cd23460ae815b11a137a66f48078845f06140c0822f029906be26281af093d347608c82651a390aae15582e0829f053c648508180124202841c20504b12dc608d8106953f2dc406e8a9ea1030074170507f90be1d64094882283cf20dc41783f5105905260a481e702fd41f601680ba8c4b209c43181290eb912be22f82f10c4a12ba83dc3251a5941e61f383ff07a13e761f48e749f373e7426c8f9a9f3b3e7429a4cd783de335a6a9c5091aa523b666088ec9b6314146d884d909ae3c3231fc63f19413cfe79f8616a0ef16a41bc5075868e0caa839c43308ed41c678f84b5093941be19483ce992b00f480d432f8a36325432442c5865e0b120a8c1b302a21272833c42d093d3f0e83385f29cbf12cc24f4c8987d2397a389cfc308351a9e13b8fc28d3b10cc69f469187c23722343c2011f5100166448011000a14cc343869d0d22) (ReplayFast.packedGroup 6 0x15fc265828100320c6625a8cdd008601e2151c389070a08a4151830506022b02151c389070a08a4151830315890bf62bf84cb070a08a402184b519ba0a0400c8da305460c0c0458ae68547010c2bf84cb096a337414080191b462d140418c0885030e141148281166e0a5c62882ff16890a5e18182fb16710a061c2822904820a0462282fb187d0a0617e83011875090607a80568033001c00c90b90c0508a61148c530482021c59f42418452015c07a8c42845308a402b824104ab00c4637424181ea30dc1838c408453010c2bf84cb096a337405b8da304522b92118ccf3064a12541cc822b9b060b72114c0430afe132c25a8cdd016e368c18680831809052e45d8e7b0296061c005801f05c5052e28585250a7a06040a5800b1a09010e1cf9097000a1a4c1f986b3008e010c009872b07ea0e4c1af871e816f42e405b41d78af6132a0ddc3571e0906e6396827b0df506de2fc8cd082df017c02e805b04da09c42ab84ff07a904d635783e507c21aac6e786b4816f003c35b848b0d2901c61008dc680d71c8c74a400f801e1af200bc06b00ce017c02d9028801f003c00c8015000e005c05b83a300e102de1d383990a42362c1148007002a02dc6e58231037601540338133001e01a402f805b048e05bc0fd81bd071a0e041c28e0f07ae0a5c0db813500be016c5c98b9d170641345cc413580d2019c14b813300b618940dc8b870d4a04d413d868e83730c6435041b780b22a8403e8a8882df091c1148007002a02dc6e5823103760154007805f00b2017400b805b02de05a40b68f6319e60e046de81fd044a08ac293819b8326066c5d5416f800e015402c805d03ae06dc34681b902dd08c6033813300ba2e3c34486a502521ad20dbc05d00b2075c0db869684571b1434586cd1b8e1b3a0ddc2f3001d06e60dd81b9174108a61cf86bc826b012409a80db01be2f1209aca9f170503ee1008fd881830c145e1400f8182019c02c8015000e017400b86bd001e149434a8193033204d415182310afe36140ed853d02da091409780b5045238a4120828101f6372c5d48b8d04aa1a245d680dd04562dca07dc695001e149409a82310afe14f41228067025e001c0cc8d85002e017402c81db02da08a471483ad01f50a0602d8bdb170a037c3444229800e005405a83d900d20a8c02c801700b60604112822d045237ec15c837b1b960a0418c8b4901022e2218cc31904aa0c6a18cc05d171e0c645ba431b97262de418cc0dd0d110a063278dc50dbd08c634a806903f606640cd8059000e005c0b4807b16c904d634a800f0a4a154429e82450d12012c1d186a8801f1a540cd8199001e1a94350869f16f61a6a007c1350af2147c007806700d601a46f4805d00b60ecc1188c81034603ea118c069000e005c1184135801e019c03580691bd2001c00b8299026a2c2c118c1fb02d20b9209ac19b026a0fcc140831904620e8c35b848d0d510c6637a873d1c6e1c52140c45d050104d602f805b21a2003c033806b00d237a40c983190532017c02e805b026a2f8c60b8c1507761c0438782790de504d6007806700d601a46f481930632016c02c813500f62d8209ac06900ce0a640c9800f00d637a402f8135184e30941dd830507461c8218cc06900ce0a6402e805b183230a409a8be485cb064c0cd819918150a8e103903685030e8c07d42418e0e1b1c24383a30df506f602e805b040e32020dbc05900ba06f41208a8f036e2a52120c1b903762bb2118c0690461030685c80c0846310ac29084791d162c1a07dc6950d72121c35440c181f603020d1c4f91cf905be02c805d169e2d340db8b5081ff2d342228b5481f71af40038ebd18dd030602e805b01fe05bc06082871ec903060b780ff01822bcc118845f08c2156c10d806900b2001c02e801700b606040b68ae915ee2b2c5488b09027606ec07d8afd050209040d140fb8ab615bc07d8b04846301a4003805d002e016c39a87070e2a0604369816d0dd605746608ac915d62ba42e88255032232d20b7c0c100d2019c0b782310e7a1c1c14b871504f601a4003801703021b4c0b68afd031a2bc2118c16f01822bcc2308231090201a40338017052e060436b86c70d922bf2118c06900ce005c39c8705052e1c4413d818115f905be07f80c115e601a4003805d002e016c1038c8102de08c423082a30db61b440c08ae885472bcc2308007002e05bc060848100d2005c0c086c50d86057c5744231800e005c02e805b040e32040b780690e6a1bac36e815f03021b4c0fd817f9c6a2ba207fc0c115e636e40bf84610e7603fc39e86f50a3601a4033805900ba016c25680d509fa0a6413887150e0e09f4797807d153105fe0348017030e019c02e805b15ee2b2c06a84fd05322bf4138813584aa1be4378827d0e1503fe230805f0032001c1d183990e4e0b8c17e8b3516760a8c25740fb80b62b2c02f8b010546006400383bb07f2188430f86010c120bac18c82f905fa0cb41708afe81ab017c02e84a2818301a4033823101f63e2409a80ff01aa0304766847901f608c48698d8b046204d407f87370e7e1cbc36a848d0e52423439983f5164d04d602f805b21a208c407d813500d601a4033800f00be016c67a90af0aae0f0c296806900ce05fc27e9037052d05fe034801708f205fc280413580be016c1f383d509ee)))) (q (q (ReplayFast.packedGroup 6 0x252150c14d030104be23684730a010446235846e81ff10cc24c8476805300a4544808716b500a65ad802901162d2a014cb5d01e2015c5ad831100522d5a04ac6571b3501460048b7e805301445aa80f10b6e2d3401480ff05420b94097810f02222d245a3809505d617fc2fe8585058a04ec5ac8499169d03fe0288b55054203c41728b5f08be0bb430285b70c8603fc248853304a22d4a172c30305f62a240288b5484ab3edc6ca8fa6843b129c10e423192f228b46e48a3a843b129448341cf917e09ec44b41c59326273413c89a2831b264c13e827b130d05de1c583810a0103b607688e311d609fc47d40ed91c223a413c88f081d703a47f8878881d308743be40e792fe2692072c98f04fe269a071c3a504a103261398230818706dc3ce409180de35ba047c7430f8e02ac3dd402b8af63042012c0250056023c1988a4501e60094526808f8056154c286850b011e092453280f100a2389c2db8cfb07560f0c1d9831b14de29dc1a18445031a0cd445a408f81d6023c01585530a1a143c5328a5f012229ac078805119f60f0c1d98a7b14ee0d0c2228335142a1e5c055895a812313b427985b7005e0394071823e811f00ac047850f01da41f40748a648057142c048821b0492039c048821b004a0c6401580c8812300940618091004a15340fc80c9001606040a9c4b10995032606482f081cb14346774091804a024452480eb14dd024604880e5004a0cc4066831881cb024409285530a9a03941c480eb19f633f41d98a790842295c53b8343066a105c41e40eb8a1603aa048c091004a054c03e8a3e82a7142c04880e701d703d412840e780fa295a048c02509da13cc04880eb047e039c18c40eb89e613bc0e781c502a613b42a6850b0492090c2658025039e03ac285825101ae011c0e2808f069605dc08c82551482292c52a8a43031a19aa12ac04700b2154c0158e93061e0084156833b1a4d03ae52380e786223a4a048c1cf004a142c048825101ea030e0458a52812313b4277847909e608fc18d80eb14d60634448402587ae142c17282490436094406b833d004a039c077808314b6298404880c318fe165c12a8a69033201321ebc50b05ca03cc128433d810e0cf21d9c50b07650cf619e807b14b10f0e285825114ad0ece1288a728757142c776433d839e021c53642fd8b82069205ec03b017905de28685551a8e339c02c8dba811f142c0bb808f01de0942047c08f05cb021c53b417785fa142c17282510a1a3a0c53581770a1a143c70a8745066705743a042fd811e142c172825102ee036c06f8a6319ee2992172c08f010e020c53380f314ed05de285825114bd058e0ae88c281d7142c1248a7508c229ba047c00905e2023c00480c9874a31ba047ca530a1e14340478009003a0b8c17e82f101d60b92047c00905e20c640648a41043614347418a4701ae023c00d854d036a293c0148a5509961114061859b0b62020451f81c5149604ec2c2816305420634528817714910c66285824914990bf60458a4485e3013c19842e589e613c41728111021e0292172c12f076204ca12ac2f905ca0ccc1788a8714fe2a0c182825514a50bc619e82f106660b9417c85530a1a15542a6850f0996294c53f909f05ba0c6417e436184a235ba19ec2e5150d0cce172833306162a1a199c2e505e2294a198c50b04a2293218dc50b21490bc617c82e5048229da172c2f905ca0c1c1848a55048229ea172c2f905ca3a4c178831915020c345274319806e1982178ca8506020c3452842e58a9a132c17c85530a1a155428782f105ba0b9417ec33f0932076a178c2f915020c34527824114e50b962a9850d0a1e0b7401e833f054e0b8a151c521096241ca140c2811826308c0c58b2885030a040c9818d15dd0a06606819915f508c6640811904d108be3ac884d01561f9a114c361185d08763bb8778836f3b543f5419b9faa05aa0c4c1890e81065e25382c111ed064613d827d1309063e1f087ac83131ec409487a682ff104400b807882f7142c117414b954a052c558818f176105c605081068297066c0c88aa28033062400c82e502fd047e13e88b0818f26744e0827913c5010e43f8873114100660c481970332063457c4001873e0002007c5251fc1000600083f3074e0e640079097106e20ac417857f099612c425684d313ee1d340f980190abe146402189d4803319fc307882d1f9a1f6a007c3990032344c000857f099612c425683f3212e14cc64789f1018e003c393872d0e3a1c9438c8519058612942af8d7b0cfd031e206857f0632132a021c1291796106a00cc57f099612d466e80430032031c08d8078818f0e7c1d3857f0996337426982b9000212c425681f307e6425c06385230bc639e408f8399029605c40db821d0abe1a0c0bd862f13f227dc20d812913a106de0db821d941627fc5028a270c4e183c315841b0252275a0dbc5190a3627ec50189990c4e090c103861713aa06dc4d8417b8cfe183c3138a0113ee0de4055894c82e31e443c587950f1a14642af8d8f0c4d031e2bf84cb046200642bf84cb096a134c021850b06f60fac1e182dd0a46103473d842d0a02351c7ea4001850209542bf84cb19ba134c258838504520a0415182fd060a0c0418d812102362cbc56a839902962c0c230821d018e16842d181710c0e05ec00082f08637) (q (ReplayFast.packedGroup 6 0xe5c1af909107aa34841cd8d23026e0a9c36580e917de020c58e42a79c4a2efa0e9c40b1f3a061e29485750232168a0a6cbb517de03645e9407f8a620d7c104814d0e4608fa002c3970aa20e64002814b06be09cc2ab8717072a0e6c09b807f06fe029c421818703a618944fa895f0912300c2238ed283a7355432e85d1100e330c49d89590e121dba0c3c79713b626e450f8709143501fe002855704e601fc1ca839b026e052c2a883990e461c5c1be82a705c200c412886cb0ede1e5c3cd87990f061c0c3b2407f86be16142e0908106fd00161cd814b00fe0b542a8855704e60e641cb8717059a0b6c1af90550aaa00141f9842d108a210c234881904f609f437e8980800b155c1398723072e3a9c2ab8d490df609cc391807f05aa0b3416d839706be155400283930a0202842c540058aae0e5403f837d04e61c8c1cb839902960d7c82a852d0a6200140e9801b049604dc16a818708ae073482c86cb04521d920e9c2cd05b627b4010407f8aae0e5c139839906be0dfc1ca839b0e4604dc1af85570aaa154422d845503a6073464184f50856094470386a91cfe08a40c48b6300fe2fb219bc74d03df205c094882e830f315c0c381ef20cd0cb624a83ce848312b4437886b0a323b820a5c14b085a090216ec27b08d109062a88457039a134a118c35f081639d429485751df604640b841998e46380a0bdc92f128238f44b9414b894a15242a8867502960e741cf83a11c2a05ec4b2871512ee253c15e85131d6905ee252867502960e8470a8549073e09cc2a888671b9226fc38886870461052e33a84a5076e09cc2a8814b101e1c440bd81991042219c252884b0402129405488691aaa09ec314865d0cce17942fc80fd81fa33420ccc4a50fc905ee252854904621f942528273101e1a1c433414b8cea0d7c1d381370172129470a832d07460b7429185510a7a18240a58b95177a062437f81cd04822e940cc8aa88297154429e832d0aaa0cdc2d880291a4e07440a584cd03de05ec11281108e470e246918d488e4338f4434471f9a8e40d238ec5511e4d19d613985570aa219d238cc0f91ac519d625283970cea21a438bc40b21663e742948d230982380a38ac9790e2312cc859467587320e6c1cb8395094a219c42e867507e6352407c87111262250c38487728e2312946aa865d0bca1c44821880e8e2312944104675894a15242348d550cca18bc33a8f8d04f6274a33ac4a50a9226bc7c689c68b1713f402382e12036051422b4179a106095c33a858b02f11c3e6ee89368b8317041ea470b81420432366c4a50d991c2609486da8e0f0f847ac429786020a5a0ddc50f03750c861908b708e0b09cc71c470389163fca380c57b1a7110d61f88f50835f10d40d746fb87d2352a37cc04119511bd672189ca8de7141c6f246f1868e395a04fc20b013d1bb62a08d3c8dd7141c78c44038a62100a36fc57b1f951b7624488c4855f0a94157837e87ef0fdc5dd41ed9bda31020c2c1ed030918c628186470a6e18c426c8e008db7404c6668d548daf177c11046d58cba179484146d384ce3c247d646d1830222ec7e946cf9d0e3d5466946cd87ca3d3a1f6c50f07d91b262c183ef084119f67b6867c8d8f0b74171803718e90dbe1b78aac8d8b081c0508d1e859f0b3c22a46c3983a134a177c03b05dd1ade1be80b88d5308f411f81ed05411a8665182208d3f145c29b469782e62aba34ac15d0ca11a3e13b83c28d1b150c10286528d170fac7024683881619be1af8d5c8c6f18dc7eb42118c1e14241088652882b399420a8e1681fb340481980fd0689194628486510a9618e42ec866e8cf3129c0af86350ba219be850844a8cd7108c26c8de3093d198617584fb20f5190e13d8e991aaa11a433384150c85195e13d864f08d1190e2fc9012865f0cbc33f86850ba217942fc86431985193e1f984151a9203e47e145638a3609f40ff85090a7e17ec2a5856318f617742f985eb07ea35ac321d0130b3a40ca314cdd11aa9188e1f08f148c430f84284866e8c3f05ac670816c8c1733e425146098492181e1d382468c0b0c4c16e460389921562300c4fd041608247e745ff8156206a2feccc1043202ac40445e38402399a2e6c359064a42441bf45c1820e043408d83ce8b6316c445a88a90b620af445545b1914e22a22d7c9ab193516ae216845708aa00f466f45a38cf215d22d0c0670265137e32384df0891165e13981ad21763c422c2d08f19e515e62c185588adf12cc2948fe48abf0fd431441eb8946076c1a48e1e8367007c0d981eb1c9d154e0ae83b30431149e1928d108a430e8c1cc8d828a3f00bc02a44af8b9a112a07fc0ff1861126e0d6827303b512462c18c6687db160c1f644738a1231aa237c9eb186231b424d40cb8196081c76b446b89621a7222fc4b71a110fe616b8bb687af137c63443c38342095a1c5c38b078614547a58a3087170f0c1c5865487870e2c2898f5714650ece6ea844c87170e2c2898515096228d21d5c38d047d0e2e28a84b910ad0cf620780d2866b0074708433181561f8a18dc0ab0fc10aae632849e812b3584155849c808b011404a4319836237d468940fd8b5e03f2187c27d1f6d0bc60d684a285db008421c81b105d70c9425140eb81ae02e436540e981d203ac13e827f0efd0b9601b901a858b0c7c69440958282) (ReplayFast.packedGroup 6 0xa5429f82e30bf619fc72184ad0e3d0b8e13980050aae0b8c3f1880d103e38f4667904285c70d7c1f182e31032011c1bf8d75057220840628aad095a34a441142e387c20b8c3eb87df0e120e6c3a242e387c60d7c32b90cd100e0dfc6ba82b9101e031455684ad1a52204214ac0eb0aaa0d7c13980c3081a05c42808423017e03a40028557052a3dc443183e110a20e5c1bf8d75106e0ae443484891c890a5613980e9102a09cc074882704e603a43f5854301d6140c13980c3081a05c41f980f901d200141af8295073618946f38862852b150c7928ccb0ba6140c14a859320ca191c30885fb0cfe1974197885110da16bc6de82b1888a1c82075c273014a03a4437827301860fcc07c80a5000a03aa07fc277047903ae075839b102620943f48fc31efe2182075c53f1d5a43242fd82950cfe164c409882504f640ec81940c384e603e405280e9000a03fc1cb83a501864324437858501d221bc29f8935056225a2061c35f04e6348c1c980ff074a0c441cb813701f20294074800505c6189412880b901d6030c5c842e38a7e355474c865d219a011c32182a305c6258a2c2c53f0a120a542c988252086204a07fc27306be348c1c985571c060f3c07f84711ab114863f480fd0fd50fde2aa85b086e7193c2b1432d865a145c64d865d0bca0dcc40a86a3104d0dce3268f7710050cb63f6880105461fba190c279210503f63eb86430fb10296139839f01d209cc052800501fa1f5c1398005014a03f42a883990a12433440a8803101a202429f86210e92003c3f6827d08e6022432c40fd8a860e6407e8f6f0fd61f7c3ec827b0a0e19640448c6a81fb0e641d183b7074e14242a180fd1072206c424882b111a1d4207ec2010a12150c79585d3052a152c63d85930bf202a40558ed50e9609ec07e40a587460292158c2e30be61d143f587e305621f62171c5071e6a17ea158c27b19490896023827b2199061e6318da682972e7c82f8bce814b0e7c1cc852306be155c82a82730aaa357483d832507e610340b881070d261404004842d1a0a37f40e5845f0941011e79b881a800b00141d18187008e0fcc13980e9029602920c3c55109a607441928bbe814b206442281871085001611280a5000a0d7c1584225844a011c2ab840d08120fec0a5835f20aa210c1f986930e3908960028047014a09cc1f980e902960d7c2a882250563155c1398321064a170400482e31bfa074437f4225908a3afc062418785ba201a052c0470aae09cc05280e9000a052c2aa8187044a0d7c192842d20061702112c8431032201c1f982250856288464d865b18c638f4422422586be400c6c185c0830f155c139835f030e007421783210a4217020c3c04707f60fcc3498557014a0d7c82a855501c610b481540e382ce39ea023c18706be155c1e780a504e635246918d71055a011c298905501c6024411e8239001605c4039822505e60602112c0e3014a14c41af82730aae35246918d71030e08e4701847104490a8e69a9042844b154415840e3830e02941af82730aae35246918d710a62038c1d18e030546089411840e381c6155c1398d491a4614c42a88e0309620ac67818c30846315540978242830f09cc2ab8d4901d2154466a8f0b1de103a61af85570aaa154420590b3065a08c2052c2730aae1544052840b030e39d2052c005029609cc05280e905620cbe13c85ac8563155c2a8832f024a0ac41fd8420856300141588849000a03a419782b110a209cc0a580a502521d443fa83a7023e213a158c32f056209cc0a58005014a15241db83730c4a0e9c100886f100237246db8c5d0b3a1b521b9c32f056203a4139814b000a02942ab812b04020edc3fc806d07e6352407c86a30bce324c2ef8215202a03641fb432f84e6052c00280a5056203a42a4835f076e155c14e85f30bee1794317906501f225841e883f30836218c03687f885631f54139814b000a0294158811f0fd50ac615883a70fd10ac6158839f0fd10ac609b8005017203a4139814b014a0a4c2ab872304f21d14123814c823f146c13f855708d2326c1f9865d1a92179483040e984e6052c00280a506be155c07487ef023e0e7c412411f8aae001408f8273029602941498723026e209c13f80b9048e05343a5411f874e2094139814b000a02942ab835f01d31fbc28b8c9b0cba196c41385e518c609fc32687190c9102962ab87230aa2200c2a480a50fae0d7c07483a7102a201c3f6881304fa42c423440e9852602e409b807f01d2092c1d1811f131627244d987850c4a374c5cf82b10bad047e03f87490a92087c5c98b9f023e09f40c889830562175c10a84e91e7e0dca158c5490b4e18bc070830d0839087e094880c81d304dc1498b91176a1894074812903210296149839f0742092c0528917130626240e9c07f1b9102963eb80b903fe01fc5bb8bb5043e09f438789ce80ff2024055874880db09e4102832f1d2900161cc8005063a155c139839706be15542a881d300da102c7ce82311a460ac46b8406d83a609cc153806d0aaa155c002832100fe14c41af90550b1616141fc8723004201bc048823f014a05f477845858aae09cc002835f064a16122d8c12f047d162e0e98273054e15542ab8005072e14c41af87231c061aa4206817120f50a9e1cd825083a70924139855103a600142ab83250526))) (q (ReplayFast.packedGroup 6 0x886037842d0a010696008813f105e080424490a31db504fe0088273101a09cc00280112182200c09f839b018e0e5c40285510e9204a440587ed0a62069420d8c8b0c5a18cc408865f0bf23554652881504ee12e42f741a587e60fd440a85751c1e09dc40884831c2d04fe13987d704e606943d2800510160d54008880d21820ee4402813f05720dc430a86651936355428a8220827f09cc09f88071a26203c25286ec827f09cc2ab85510b3e203c1a1848b03a204fc26843b984e606943d2800510160d54008880d2182317c247865d0c1e0dc438382b9101e09cc216813f08b6071c24f4221902a3d2c40841a584e6202209fc4ad0966406440a40c7827e031c00282730022430440587d71aae15041aa8e2f1f420ae42238d5302aa203c2118458827f09cc0638803000a0044860821b0aa22034404839b0e92317409486651a823bcc3178277102a106c2948c1107e6168a063c011000a04fc7c585430a2e031c40e87d906aa38bc7d08d531936055421f84230cba20843078d8908b1031e10d8517002204fc64d865d0a0615441398005018e1a34211865b18c6433c40f881d01fa416c41340c7814e086c11081a504ee09fc063839b0ade1892063c2770ade031a110c517193619943178f8b044227844ef841b1afa209c1b9c4b307e619da110c51719361994317865d0bca086c299839b072e04dc1258221210619345ee8277021a042c76f800918220154365878884433e2c40f881d0772106a0d2c20510360e6c6db80d90e9504fe1028517036a09e462e8d411b6e197432d8f5f0bca176c2cd8c590442170c09f81a480ff09e462e8d410cce17e403f432f86920caa196c48511010c4614e8ccd198d0a5614a8454836f06dc42842e383521282158c4fd1d890a8e40b848910410a566a7816708b5074e4f68fce829b049c732401187420042048c1f909a101a6034806f0121049e67680fd865e03f441340918a6232ec04840fd84fe1fba028c837091221a2008c00504e60e7c1ce839500220144093814d0a26326c07e86670e9217e436d817b811233420a6c859017e213c08f881281fb03f486181d31011049e3f087e90fbe1f5c3ed85130db60b7464d812507e619743078627057a1b243ee40e98c1e3732036c29d0be617d42e8865f1a9901460088395073a0e7c00285570aa201443f087eb0fd21f7c3ed8529080215d403685390a2a383c3f3406d80da09dc0a64051873e0e740088395000a09cc2ab855101d22144404884f0a5210042ba8277024e014464d814d8cce17e414e81250841014628a8050824f376c28a8e0f109903a620980e910b21d4c405838b0636376a074c3dd01d2074c40940e9823e03a405f411f9c5a3732074c3dd1b923b540558529080215d43a6827700da199c2fc80a5853a01fe044829a80db32c4028ce0f045d00461ca839f000a207440d88250fb21d2c1ee8f48800b09cc05280e900220e540028051104e209440187d90e9608042ff8fa880a30e84008400580220e84139839512c203e40748051000a01b408f807f01560a8c428400580a200441d0827312c203e4074806d000a047e3f587d701fb049c36d400584e603a4008896101f201440028d230aae0e541ce83fb0aaa3abc07e885107ca35a442240fd9aaa3ea4151865d09d207f40ff8809100a183c1ba87ed058214c47048e9d101d01b63ae874505461d22028c0a50aae09cc008839507420e744b08d2307f603a41af886f00a214c46b88e0304a201b205fd09d0eb501b605c8d2307ee1b1402b86cb0eb5014605c8293049625fc3ad8bb51a462f4c0a680db1a3e014458e401184e6029400280110a5a14c405f806d02f614fc14a811f01fa190c3f6881104fa3e8420a8483072e201208fc17b04e6001405280110a6201b4401811f0fdd0a560bd8273000a0294008853100da203408f87f882f709cc074886304e603a44138273076e001405280e900221444298806d02f60cbc40a417b8fd6209c40a88010a8608047d08ddb065a35042ce8db680db03a443788610aae1fa441283b700da204c1b987fe817f0044298852d0a220294139800502f603a405f85570a420a5486488251026158c3ff42958a7e0a541f08d36852b202440d86571e2d05ee139880d002214c413980a5000a03a4288852d017e218442f87f9181e1ec205fc86310de02fc075c543102902fe3f5862310a10046052827301d200141af855700220f441f980bf01d621bc75680e90fd6218c40a882710a2150c1f086230bf6174c6658f2509b619fc0aa886d1b6a2c1c15840eb817e155c0088cf3014a09cc074800501d60e6c1cb850310c62054413875d106e150c4468325108903ae074886e817f004405280bf01d62092036c8130fd201b43ff40eb81d6155c052800506be0f441f9908719e60e6c0bd83251ef105ee29f88611efe379a075c55706be0f4400280a507e63ab429f90c9104a21840958de6817f03ac05f8011000a155c6798e99064a3dca075c81f017f155c1af801107a20fcc13980e90aa202fc075817b125e1a1413d85f91b260a6a075c0bf04e60014061c6430fad02fe2ab801119e609cc05f80c307c6195c19288068187155c1af801107a20fcc16e8273101902fe0028f16802309cc002835f0aae415407c80c307e6102420680bf0796041c00880eb0a06) (q (ReplayFast.packedGroup 6 0xccc66185d90cce154435786ad10561fd4198884b034a213417e87ac8667330c2ec866718b90cc666185d90cce38340a9884c846300440028f8b0126009c1188397102d08c66e4881a843f024c0138011000a20bc1cb8f4d1b92212209ec5031cb901b60088273101a001413980112182024c013806d04e63724404406d84e6200c00282730022024c013855110164304036821f07361d22036c06d04ee04f46ee82150a22144c2eb83b9102904f626e81ff19361fb433285310c5e106c6be83f30aea2052049c0050fc200443f182730fae1f647c780270a66024c3f58529066204dc3a28251025208c409e433184e61f5c3ec80110fc600143f087a101261fac34c869b004e0ecc198865d18be14ec17e87db067a0cca198c027000a0cc43f043b38faa317432e83318c1e37341cd87de84632e44063c3970171009e013869b018d04fe08680a3003a08c2063c027000a031c3f0413d86621052063c011004e04f40638531000a3e3c09f87d90fb61f8c3d08093091e1fac095841486633d2c1968951091e221209ec13d06620e947184331804e00143f08027074a1d140138011027a0e9419880c70a6200147c7813f0fb204a404987eb07661052198c96306621dc21d9c0270f42031c1998485067b06943f343339e960ccc23e848511050cce7c88974818f009c06387d4827b009c06387d50aae09cc0028011014e04fc01383970dc60d5c1bf813d05920ccc118c5310e16042c76f80750236034c08c823105ed0cce1ab83f906fe0b24199806f06220ac4705433380ba017c3728d110dce1b8404986ee862301bc01084391c1504f609f8543004e00440028f8f0aae029c1cb8273018e04f4199893912760c444a143338aae09cc0028011014e031c09f8027027a0e5c1cd85430a061d143ed87e30fca1f74252888c862312242528630827b0e5c371835706fe40fc16d87d50d360cca013c0c7014e00141398557004e0c4409e835706fe0e5c81f82db0d4a1c343f7833386ae01bc7058dbd1a9e0ac4085807502360bdc069413d804e206c0028027103a0d5400883111f1604fc1008543027a055422d8b0708ae0ae441184230a2a1bca09ec005004e2074188843b027e08040638cc10c52173c2eb85d9104e164c30a86670c4e326c15c8515027a208a188c027027e20843d3848b02ba3ffa17ec515090a14d2057c27b0621009e01383a5015d05ee1d98cc0815f02bc29480050022009c1cb8f4d027e05ec2a185030aa221243a8812905ba10542e885fb198205542218e7b10950b7631585f302521024652417b815e009c09f8201018e00141b480ab074a1d4c34487471c621d040bd822f05ba197429d848b034a1d5a16ec2010ba217943078cc10c4e057415c813c82f714542428c9b1db619740aa815d0c1e0fdc3ab413d9bf61072057c13f002202bc43186db1aaa199c2fc817a815f0014008813f015e009c06380930d7e1b04400813d0a76326c28a886d034a3e0443441a58aaa27b46fd842b200904f609f8005002202bc04980270aa2199c2fc8f3d00220e9431240af90a6069442d4027827e08040028333004e02bc09e81a582561b6a09ec83710b60d5409e8869034a123c3dc41a5880214ea09ec4890b1e1c1a057c005027e080409e882d015e3b6c0d282bb90aa05743d741a5885a433a09ec0271d4202b405480050022029c0d2839b1e9a04fc1008543018e0d5416e853b1db6332c32e81550bca183c31382b9088e0bf415d82bd027a0cf47e3841d8ff6154426085ef0d1e426209ec53b0cba140c0da85150ca604f400184aa867b001413985570ffa1ae4432884108b213ec217843120a60d0c19e806102160ac401042fd88b620c216ec0af1e9604ee41984850f5102be241848f1e961ed2013c333034a0e6c09f8005108e20ac0498851004e120c7a5884c81270fd416e40278a7619742f2813f04023b6c01381a50736031c3fa871b01ae06d420e827720ca095c049813b015e0bf42cc441d8d5e154460884bd0bdd105629d86650c5e154470b84098d4e106a1dcc62f0e250cce0d2839b0022212400881a5073620bc0028f4d027e08042a18853044214ec665865d0c1e189c76d82b902aa111c22d885c8443123c3d841a5827e150c2818005034a0ccc384812904420ee41ed8409053a19a470b86590bea17dc221865f0c5e20c4434841b19620fcc707886488131c2413b84090a76326c28a8415091220dc2f08832882b21a42f08864881304a433286670c5e17e4835841c877320b442a885b0912386413b856e84430ccc0d28129014e004400282210a2a336c1dc8f4d07b60f8c6ba883a877304a428a8c9b0cca18bc046841c844304a475080c7014e14cc00880050aae15541da835706fe40fc16d822108560ee40dd86b100de1fda110c7fd0d7214c411043b98aae0d5c1bf82db207e3a840088137000a09cc2aa842b04a241640dd86cb0e160e241c68bdd17f20eec5fa805f132a30043f843339d4204fc10080c7014e00142ab85550ea61d1c3a683330eae0ee43a88409045e10ac3a08c5f091e197476d860f02aa189c15c84588813120c65884019db619740aa860f07ef3f4422d43b98a621a241ab83b906fd0cce3a6848906663b6a0d2c0111d521acc06380a70aae15543fc88490d6a14c41ab837f034a21741dcc2db207e) (ReplayFast.packedGroup 6 0x6b4288857082a312cc19285271c7e054427a81e90e01066629481988b8b0f9441445c389660ffc290858b0b8e13dc2958e5f1b2e41e22d8c3e1105d16be094878e8b5b111c2208eda8b5312cc32a443d87ba20b2202c68d087a189a1e4c4eb0af61014774414f83d205441e4814e8a2334442888e5e8b4f122c23e88ac83af12cc0eb44c78d9a3b621e4c4f705660f24263426189d610b419284a3036209841a282d91a2509862758325085a128c0d8907b04ca323c13082d9059642fa176c2d705d90996275907b1aba0c941328c770941168e0d68f8705e1147628e853f106d167616d8e1b06fd166e3638c8e84bb13ac85c842d19320974647459987d60c941758d1d07a5147628e85918af61c4212ec2eb05b206c412e83728ae727f42b98a0e8b1f13ac1a2906f0041162e1f383ff09f613d41e784950a410bb627582e120f6041417645858a02158e2758cf88a73130434e452187fe366228ec5411059144621b907489d713ac1d18ea089d73a841cb839d074a1acc35d8e310d5a0f846e4869889b70bfc60244bd87ce15e2255c3e91af10ede1db832a88ef15046a14445894a10945e0443f9c7e13ec6ae4431836209ba214c429086228e42468a108863121c2408a0e885322bc463847f1195109e14b8b451ca6314a14bce6d052e2cfa210c6eb042a138c2748d7e883b120462a44158862050422b419584f206542c882fc8813431442e44018a9a132a1fbc05b1d550f261e4834705650ee6139826886bb0d741bf43b39eba3b3a19ec14106790dce280834586ce0d94010433d97b23194267433785e20d2469f4333806a05b2198c3e30f610b7629f8543139d03be07786b6856310e40d5849e84c7017474841278232098c0b840fd824e03f440a4011884a057400842958a1e343a04dc09b0f6e11f43da409b8902122c4354041808200b404d424190f622240ad815d11bd08c61f2882a8443213c1f28842843f0fbc05641c78af636ca0bdc29513da37d20a9c1ad20cd04fe25381f502b612ba085c4f909fa11da056c33f17ae0cea054c0a9143a12a448840a9894e1294482406d86923872013c3251a510046240844c800b09cc001c551000a0044013806d00063e4c43080a9109e2164409839b0eb604a405685f70c5e35f420d837310dd02b60948ca5202609dc2b7886e8153000c13980271026150c008815310d600147c9810b015202b443387b709021a52056c0a9000609cc01388130a8600440028f93021602b40aa85d28153000c013810b04e6204c03681530152219c09f8155038e10b48338e5f048104fe00180270152219c056c0ad0c2a009c001800507ee2162054c0ad0c3a000c013815310d609cc409810b084a129442180a90f6e0ae40ae848102f502b60028003004e21641aa810b04e6204c100854302a621ac35d86bd0a1204fc433842509d6147428c87ff10de1b7c056856e827f175c085800304e6009c409811f8402084c086c1551cf502b6146828f00f102a60028003004e216400888610aae15441a18d2f03a20c5c2688ed1096621ba049c51900e30fd465040138d420a72001c3a70152000c00280110aa209cc0a983991e9a148c036810b026e01c405682f9002621344048751090e04a402580930ba2330c2fe815502ba385422d905915cd024e09485f305ba024a009c10b00da09cc1cc8003015201c4056810d0e92080400986170bb2084c0aa815d1cf61d5a009c273021601b41cc8003015201c405c80ad021a1a241aa801305f2189c38382b90eae148c00282730aa214f43048455052a04fc158410d8252012c7e680ab0b5101c63d2874100e21eb2056c0ad021a371c10083a3100904361d1882a815b0e8c3a640a980da000c002801102a60e6408588570f5e0e9c05483a3105902a6423813701721d4c09480ab1e75000e002801104e6054c036810b10a60e6440685410aa2212442f8355023e080428480ad01523aa400787f90a3a09e43d88df30bba177c2e885e50ca617d47988c590852109c00185c5068a0a6a036c005103a009c086806d10490436013882504e6042c40183a71d8e047a085c0110fc6087c1d187db0aa20e643ef80050fc20d5434c869b02161f6407c85231f1e0e9c05c8745025214f479f870706e21f9415c8455052a0ac4304410b843e054c008800504e6042c3ec83a70e8a148c1d183f301461f8c0948137073202e45c1822f0fb62f8424387a08217087c008810b0fc60e9c3a281290fb1042e10f83a30a46054c008800504e60e9c000813717be028e086810b1dbe028c00e807505ee0e4a10fc0270fd1069608d810a82a715440a940939012404c428406d8732206a013c027012601b40d2821f0f4e377c62f40e981d2197210fc093004e01b466185d90cce06940088005043e3d3462f8dc90f59087e049802700da330c2ec8667034a004410f82210a75087e1ab8093004e01b466185d90cce17440d28013066600142a88c5f1aaa376c29d8cb10a22122410f823110da0e6c16e8758846302dc1188f4b10d108c62aa904b160e10ac0b389950f45087e1ed885b1e96215a0d2c09300da009c00880050aa2087c1188333034a0e5c66185d10be620b43f883db066232941cd874c866314c466185d70c5e09dc13d88370aea0fcc20d839b066d06960138093000a00447a68dc900da))))) (q (q (q (ReplayFast.packedGroup 6 0x17fe0ae8f308b473e8c3e9457d9d8e17fc3c3454d90e6010c0ad88d28a2b3ce43ed442989ea1a3a141c2830851065628a819487af135c1eb412789f2049a21ac2730b450e062be8380885f10bc2a6435b86b610d20f5c1eb093d137e28284de8c9f140c843463f8a7e18fa12fc25f0c9d12be25384ae8abf0f6c2af464380b2190a318c1e10da10c6602e831887af15141eb45cd87d617320b7c16f0c61174e2a185d28c473ebc31146b590421d5c094885c8d673a7c3f146b18b063512093c4ff024e41e2357c3ff1f923f12356c0a709551a9e42683e110bd1a963ef83e50fb91a8e1d2809c8cef0b4422d456b823215aa207c40f0ced1a861d28136838b040c0e283d309fe09aa0e2c10307a906360c681c48d3b3454269469b943228541ef8a2480570a2c01546998a2e2482349c47d0916228a346c85107ca211233ec81b07ca20622d3cf430fe90cc619887aa8a5b212c1f2883e862b0c543d643ff8a5a37ba0c7c5a7031e22e2093c3ff024e39ca060c0c1166e2ccc1838b3c881b402c5928305188105c61ab83e9079e0f5411a840d02e119a628985608bef224c717888889c313841b845a787c21ec22bcc3e110c512fe1a281011a5912ee2d381d488db317433385f91de602247ef445388a619a2208cf350fbd102e20583e91c0501460eb8050851b0a3425f8fe288070b5422a432d868a0f3a18ac3e50f5504ee00f813a8463114c1d9413b803a003418a405182760e7409d839500a204ec2088475080619f415c846d04620e846aa865d0c1e0cb2201c0510552160c21585f709a601446fd82a51cc212ec05b84030bbd11d62c1850d09a60fbc73d81cd0af108c623a82308cfb344c02844118276160c66e81fb09a5101e286842d20050e0e0908410855736ac1554315816e08f62f7862d08a904ee203867d0a66014409d80b70c0214c4128823d01a20e341c1817b0d1a19b428680b718f21be42f783148d1b02dc22d8fd30bdd1a1e0c08c651bf1101e33e8051027637ec58380b70c0214cc203467d874a04ea319c7c3095220a22fbc4551a0e115a1dac11919c904ee1da84750275169e79481d88a4f01bc705432d8b4e149c1bc80ab065a08ba234c4fd08d115d605b85748b5f147c82c845a8b4f169c242848f0f21169e3b184830ecd15d6010862d0a9b0b2c22a45279056123c3d644b988b60b2c2fb44699faa115a11ec23f08d208f223ac48f09061ed2236c8cd113511a620a9016880301d409943b58a6601446fd8b07007a10ac28680b708020ed482583570c6510061cd8051080210ac6fd822b1835101e215852f0a1a02dc6de9003008a1a1c7f54401816e37ec583803d059601bc215852f0a1a02dc8018177008a38a21c0c52b051e101c2ba42a3894a41b2028c05105460cce3d982f3890a2192151c53301350a0e36e85a70dba149c455423789f60f3a069c35f081a034a11ac50f06b214020d1c283050a01e2028c4b100a104be00281da82171534269405182160142088c4b102170bcc1c040ff83aa0ccc0ec405182160d5c287852f01fe12b425c8051018a0fcc0978471072608d4088412f821603fc25684b900a214cc1cd825113d209dc29781a281ff042c1cd84751aaa199c2fc810b072a03fc7a383850a6609441518137025e2ff414e40ff8a660944297823707e611a41c480fe846f042c1ca868d06ae14bc2008393046e04dc0978f988803143c23681768217042c1f98401095a12e4062805088eb3d2c028440182160e141c0c4331b3904be15181890916123c2d78a06821712c47078239054614bc29983b5019a042c34784750702100409781fd040e01446aa865d0ba2179461881a11ff24334407867d1d32110c10945f5804a338a085c2390a660ed40668e0f054614bc085824304ee133c0f9829b0bea197c6aa805084771b1c68c423989623d5a0d1c23904760e340d1468f89f611b41c9468d8a5e390408583aa8d13144c1ed83f519191a1e27d8391208919f64948489126119ae1ac866a8ceb0f7442a466b8a1e19f2334c06f0765162613985888b8b3bac6628fde8b6316c441542318b8a08c44f74659895a4082035c3f5025601aa2edc3f503fe145c281905b0bb6399433f84431c55195e3248831100a1f6c38187a8880b0d5420246558a5a11ba324c1d7106d164e194849c844709fc63185930c920fcc11190828bb70fd45e4422381f232220a4c1491fd908160d0866a82f3122c13f82050a26326c6ee82230cba196c05585e50bb605e47dc443d887a20aa2dfc4c3098a01e20a7c57b0966053c38043c9896636e41e445118a521442293c485141914462bd8526829f053c28844eb905e0f8c41441998816066220ec15b1d0e07d431e85bf08390d76275835c84c713ac13143f789d60fda1b9c4eb06e50d162758344876713ac1d9431189d60c420bdc4eb02f501a6275806883a713ac0e9465389d61b0a327c4eb0da5182e275860a863313ac18c460189d6180222fc4eb08bd0b9627582e48c9b13ac64a464389d6432a319c4eb132918c627590be8c5b13ac6a7417f89d605fa311c4eb1f691886275901a8c2f13ac815406f89d601ba308c4eb1f5917f62758fb08bef13ac6ad45ef89d637d22f3c4eb1b4517862758da48bbf13ac6a345dd89d634ca2e3c4eb18ed01e62758078804313ac01045278966) (q (ReplayFast.packedGroup 6 0x88c02885131d4a129c20682070a4d162e69d8cab189d149e40c87c51a76313c13b81f30b1910361118051024e331c33385f91032201c1efccd1062b02248094127824e088c18a82870a4d0c561118127040e1294028840d07be0c542c590630b862ab410387770f921f3c29784330469170e111805120c60f8c15f87770f960ea43e1458b894a01443f58f6f0d6e331c32e86350b162ab422487e7084614bc11a458b857e1d8a18ac73d06291036111812700a210342c5822300a212943bb84d7057204f405384ab20c63a943138cca8b171294396440d8446014434c8051094a3a9482e84d7058622fa093c4a504461a7c82e840d0b860f7c18a83310a561ebc28783590b16049a2e1c4a50d3e4174111805109ae0b0c3d685c30d5b150c66545c380a2135c15c813d014e12ac82e8ccb0a822262206c69f0446014425285c31f36417420683e50ede1e9435684a520ba1e9411180511cf614ec32e865b0c6a318c22490a7040b325c13d82048d5b0ae41ca8f710d7e1ab4656476f8d1a2024289827b015f02bc044858c881b129482e805109ae04f415c80a7081a12ac4e28cca881b129402884d70586103234fc22300a2170c3d081d70fae1fac66386670bf207dc668414f8af6053a34cc4a50d4a3a943b784d68b871e9c252905d0fb1053e287908b029d088e11185778aee122c3f985170a6a19742e885ff0fb9088e2bb84a520ba1a641118f6f0b861ada111c699094a15dc3c0905d09161cf435b87d50fd6331c13e865b0cce088c2fc87d71f6e1ddc3dd4699894a15dc24584d7058636c482e853304921a6453e869e8d333a9473d892511a2246c3bb89170a8614dc7a586988f0315dc3c090c70fb11e06252857720ba1e0428b8577094a122c6d884d70a6e056c161854311a624f43bb89268f0312942bb905d123115de3d5857708fa1224347c7b502221ea22bbc577062a0e5419845778f42129426b813d05720b0c05387ad0f4612ac34f85410f5d13662bb8e5e89af140c34784d909ae36fa3bfca1b0952243a3bed0630f890106020803109551dee25384a511ad1bbe3e383e50f8904f609e84d709c639a2375d06304f1098685c82608b1f0d6437740678012019a25fc4370dd50efe1ee83be84bb143412e406780ce12fa205c5290815097e39d858e80b7016c12f4705835a1c147464779894a21123b8c3e50ee11dde0d690b70e521c74004800d09561dcc27e80f51ac91dce178833706551dc62528f668edf0b0c4b5476584ee12b42c4476387521f6a0a4c43302911d6683187ea8e8f418c4b5473f8586114239ed0c70d491cee02d805f07a5138625284a90f990af61f282bd09c10cb6310832c8d5303443544739895a41a239bd0b908b6101c166406d885a128c03690668c4f150448644e18a06138432e853509ae3ef2270c60f09c10c6e1bc862706361d4a293c52b0e010b6e0478bb8859b0b6c166852687230e4484d47358a1a185a399c9c30c4e26f2397c4a90fb903ae28b85371d4a03aa396cea50fd51cae74b853683d709cc0d681ea8e5342dc01b849a8e4f14742758cca825b04b422f47258a82216a270c4e10bf5073e0e7889c8e47211425487d28e4342f440347198bbe071a2bbc437096615dc68842e785ce388c25040f58192042200cc0f5003115a62b4805c831306245fd470782b61bf2222c2c30889060e20a818289ef07c42c944f589ea13dc38c85928ae71c1c2b946718a0a19c2170c4fb086e0b841bf471f96fa2eba38ed0b70066126a38dc45f093d1c2615e82c1107d1b4610e87088b273bc47dd83d080bb1b4402e85630b2600822bbc57b20ea0cac68d85768e3307c40f4849e8e2f04a43e546fb88461bea38ac57910a11c467a9885086430c843888c5883330fa41cb8198829f15ec259814f0ae109e63e383dd0f91064615c85cc81cb09e40c880e48e27129425389028e23068407c86608e1f2094386c12910c11c2650f84a91225136e29f8541146d065e0cb88f486132b7c5ff830909b51b4e1f984ad087d09a613482990cf709a408c826e8ac30b9c33d849c81bb03743698ab08713007c2b0409d813a0e2464442ff95b60bfc5f846d780ee3bfa306c1870c1906ce21b81b30dd509e64e489e504f2267a2b0c4370df5146e28d85610dae1a02383c7070e1228aa366c6cd109d1c2e29f80ea8e130af41608a1c8e0f0afc1608a168e070f843a842ff85fe2fca37ec5051e19109e2138ada8df7402424e46ef803a0fa419485c08ddb03541d946eb8646128a373c34709411b961938d248dc73ecc29a4303872208fa0a5cc090606301a06ec14b01be03745c046e1890e1eda36ec2e71c46358236dc7550eb61d4c344875c8dab10cc0dd46d3a0be2b120a4c4b1029230c2368c49f0942017c2b146c58ec61e443c987810ef6303c3ca44278d8a2fda206cea5117d0306060842685f7103436841ed83da0bec7258b248da32ca4622830318851b361ee885885f72f1c17d8b1e8d8b0c245f846c3a02e08fa360c5bb033d149e31685268d7f0f8c1ef88528d77201c1ef880a8d731f841ee87de8a4314ac29046758cea212a347c53509bf197432f863509bd1016307840489cb13941bb4289814e1a3a015c0050056076e02e805903b500ae29486df00560a2403c46b78fba0f7c3f0468f857212aa093c1270a01) (ReplayFast.packedGroup 6 0x3b402d8db90af6039413981ad0e0a3444145831f0e31039602d80ed00ff15ec259856f081e0244148405b81da053c21d821f023601fc28783f101d603942358fb30a6a196c631805b04ee05340bf858d03e6313c0aa8dad0fee200404987fc82ff03b410f811b00fe10ec0a780eb01ca053428783f100b609dc2358fb30a6a19742e8817f132e17fc452417f9cca0fd440e414d829e143c1f8805b04ee11ac7d985350cba17440a6858d03e6313c0aa8dad0ff1016e0d684bf04e6162469d826d0c06016a0a6c98f0bfe227a072c21f023601fc0728863104e03f470c839b0eb90396072814d01fa399470c83f507361d4a0a6ccc70cb6318c07e881d20b61fba072ccc70cce17e407280a5103d03ae74b85350cb6199c63180eb1d2e14d432d8c630fc605fc3f5407f8236087c076814f087601fc13981ad08d6376425f8fb30a6a196c3338c630bf2053410888011b5a209c0aa849b0b16018430842119f6614d432d8c6304e60a24108865b18c60b5c4238f970fe90b5e32d8c630cba186416b83f506aa0efc27e840c85af11b43fb42119e9a3a9429f85350cba3d343fc885310be21246d6842506aa111c1084289903a207c1fa90890eca39920a6c43b01d71fac2fc81ad04e61f6407587d51f2e1f82075c91d1dd63f7c25681f3079101fe10f811b1e9a03b416b807f1002145c27080ea80ff00147a685331d4a053414480fd1c320b6c36d83a500fd0b6e66386670bf2399420b829c829b207440f83f502990b5e3f5811b043e3a5c29a865d0cb6318c4e284f102fe14144b68963123a1014497417f81fa1f5482d87e080ff10ec32b8cc70cba183c0bf8cc70cba183c7a68ea5000a0a2434487f700fe0ff2144ccc70cce17e432e860f0ba23fd410985ad02aa0a24399417f903a3f7434489e08237087c0a780ed002f0c941f5801706be0c746798d5d023605fc22f82e284973bac3698e948387160c2588c3109a200940e18490843f053c07681cb800a12440128e80832f06b413441019b9e160c1f7832509b2323c19f803703a2072c26886610c16040422f40ed83ae13040a7824b043e065c29a865d08760b5c29083f1002e0d641cb8d5d07860fcc21b8e6501da0bb464742d78a7e0fc431a84a71f3e38847c7801706b21124647907b07860b5c08285628497087c0cb814f04960b6c64782b90fa6129c3a3857909ad092e10f8197029e092c20c85218f7a1f043e587c90f7610f613e85da88330fac19280ac86630fcc21f424b8a7e129c7cf84f0843f144c28b84191d2d065e1ca814f032e087c12582db8e2214d432e87d320c638842a08970849714cc0a7821f0a7e331c198865d1c420ec412580b905b5065e0cb814f0b0610ec28e85350cba196c3338c630bf2148421e8e2111ca23fc2e288f28a430c9464786c7086e0d941e18836832f053c10f85350662148432e8ea50a7e183c7108f571d0212b40f98eb107e61b240928cdb032d148638885350cba1f4c25390631bfe25aa278c4110e55130626087ea89df0fac00b826489c314d432e8505102a2144400840510b513661f58325193213c427783cf1a5a38fc08d845e88930fc41ac83250b9a170415c801b0df61122260d0630fa5106683188e8881b422439c8df684cb0c94178843509f609921fec80b1fba20221e4c2b101fd087e192821e878738fc6ae836f895a4002198c6eb0d71053e2bb814f0662122c199c1d70f710cc6198812702aa42a2198c14f057b075c3f5414f829e122c24484a5024e055465f868e851f0c5c6fb414f824e05542528cc70cba18d422882bf0ab63e6c6d786990fb60ea47b741279cf6049c0a7883e844709cc10e42058d0a3baa0a7c205029e088a146c5411995088e0938e7b1eea075c74c8868840b0e54102814f04460a340938e7b00a2212c15e83a50e4d0a360a78e7b024e14b43f287fb1f423a642a088690b222152111c3a10409053e73d814f0446138400280511cf6049c3f2853b0cba199c2f285f9051e203c100828910d215bc146859104ee0f0c26c428f840e162a144cc971dba3342111c14f024e39ec270800504461fec62e865d0cce17942fc9093101e11ac1994237890a1eca111c0050ff614ec32e86670bca17e4849880f189e06b42c581f309fa3f7c72f8868843b313c10e8025097908160938e7b0a5a081210ec237216e13f40068772840b1f943ab8f491095053e73d8127104103a60748cc6827b0b0c1bb4127840a04f4111812700a20dba09ec12707920814111814f00a2087482e813d0a860cc4665413d8e420ff426b828902790876028892b1ede1ab20a7c40d024e0814111814f108a1aac2958701051e1b7c38c414f84ea0874295814e87fb1aec6658541136d0f261ca820486df1ddc1fe420586de081409382231e5a014440c883d108a14ac2bd84b30e0214ec2b882770cca0fcc5a0862f011a10621b7c2051e5a149a102c127044601441e486a50cfa418c3778547040a1a342a48051100e20e47378521098221041b78e128a8f081c11b4205998e196c63185130a8e140c4038839040232b4102836d0b0d0f26093822300a239ec29383c9040e08dc1fec77d0fb908de24d90b71aca34ec627864300120464084903d066e0ff41938236879301441e486ad100d0f262d48779070314ac1c083c88b5316a43684527824e))) (q (ReplayFast.packedGroup 6 0x1c547d5819e82df0f640248d852192014466385130cb6318c0b783f3194208941ec80491b0a432402881350522062c0cfc40920c610420c5cf4d04c23cb20b7cf4d1e5a0f640248d8521920c946ae843f09f60d9425684a30b32118c112833f067606c401b816e826b04d420483d900923614864818b082104d67a68f2d07b201246c290c900a204d47d58715198e196c6318c8f085a0bac0d58d6d05b20d120c5d0c7031d0126208818b008e0124353818f03ea05640cf8409084a120474384af099218f20cfc0490d4e011c0c7815903ea3cb42cf85b1090e06fc2dd865d033e0bf402590c91b1a091410241bf80921a9c0c780471e5a05640fa81b504ea15447a685490b9606fc264866705fa4324292825c899317e403e8cd28093011c024818b800a0a42024c18f036a15242088275099a10240b5905d099243241f08049091a0e8c417404987c210442a4905d219205640fa852f0cf216ec2f9819f033a0a6c024817304ee3a2412280b91d52062a264c1b5099209d2266c1b504ea081c2aa8f4d08563822264c41102b2081c0da8849082215542a88f4d0a923824215840902d64174427800f074604dc38185b102523d0225dc5151055062e5d38ab103162ec224cc0f3026d108673c86f1094107662838420834f069c0ec4217842e3c8c2eb844f0c2a1392182c05100b5052e0a58499060a0c045714499980a0c345704495a10a12544738f9511b9125646388e7122107ae21681ad08b607ac175872888fb07fc13e8fda879b05d47d181f519910d262e8860f06910f160ba8cc91f450d2610a84e91eb50c9e2d59066815f09ec23e80ae851309dc16d427180a23e7a0e6c5050a12253a0cdc953198226ca07ec4f909fe07b41138392819f18cc752883680d709cc0d68d0c809f3b94027832b1a2639ec03b834900da38cc267404f819e133c24a845709620ec406784d30afe1bfc267849508aa0a247728499009e01ac22b803d0c4612b4138856f097632241f9815501fa0c9c2b2867f0d0a17e44f485d103363f9c4a2419b9ef21744385829d033617ec26a81cc83371c340cd8cc107361dd2193cf710fd6205439185d2851315bc06784cf1dca1264269857f092a115422b86ff007a188c03582df04920a24189822908d90a26616808d1865073643787e910263b84412406b80be033c267849508ae115401e8ee50e69013e06784cf092a115c22a850d079a0a2427c8e0904e2033c02784cf1dca15bc24a845708aa360c24c839b026e0df428f86ff08ae115401e862309a615fc69184cf09620b9c035404f819e133c772849508ae115424c86ff007a188c02784570dfe12ec698404f98fa134c2bf845708aa092468f86a3007a02f4751804f0d9608a43a0419b91de12a44dd410782ce059401040cf9cf6033c1e3850d020e07340e0819a820f39ec067832719c634c40834327819e017c0818327085a077c03c414b82962b9a0cdc60320cd033e2168457085a033c2a88557033635220f2cb1d183e064c61a41239b8a2142067c3c509920d248458d8304e2066c02f81e503a6177c06786a1024507961e281e503f50f16772842d1a26127c01e85fd1b41066e1e583c51cf6132c7238499039a066a1fbc3e707960fdc75b42718b06132c24a834908aa387424c8271073a360a138c58309960d2466e805f04e2194c1fb8c8884e3160c26984570a1a12f40e683e71d6e0f2c0cdc275033609c213fcda1099901ae12682290d961b143b587690ec21d9c3af848304fe01ac32542898a0231e4050864c80870a24021894302b223e2270c0511b611366389877e89af388c26544c19aca13f417844b9885a0b3a0cbc2730a1a09942168153035a3acc25f86230c2207c46b280c9032e31842b6448b8a123922244c65d0cb61864631840c88db222c44a40db97362b8c06d8bcc88c70144325441785a60b1c20b85ee889317740ee443d93da00840b384b8883314c403786a90041105e068832100d20602190c5310641103e1929006880b082c76143fd98b61c6a1e4cd771ac10f0e1ac850f1eda3e921dfc42d1f050ece2168e3e87630504155434188aa115c01e83b285970b2c16c806e866b117c2654323919e120451e42a38a0a0a8a148c2910f950c861059050863b0cd41ad40418a1e0102171c50507ca111216bc4a705ad0b6e1038d3a85af057c37e42c9840e0a1c69d429187c21f1a144c43b0a9908e62df849e843f426425184c3056508461f884bf05920c8c0e48340840b1c0c3aa417f89fe0eca0bcc3250b35053e1918020829b007c75c40ed894e1c1a035cc4b08c630aa02dc1d700d603b4258846b1eae04440a784331c7e016c244814d0fe21f6c41b882d087a20ba0a6c51d127226344798f8b1b0103b6035805b091611f405b814f0d2605340bc88910fce03b44368857087a217a0bcc3eb064a0994056414d80b611f4244883280d7075c03540ed87520ec472d846d036d01ae076805b029a122421d865700d6053a08dc321023638fa035c47d02fe05e4088886d10ae208c035885e82f311f411c83a910da20440bc884c82ff11f419289eb10da11b4411414d88fa122421d865702221ff2076c05b091211f421d80ed0cad046e2f584ad040903b608887e681d70c7c25040e584e606b4627849b097e016403086110c461b5c321405b829e) (q (ReplayFast.packedGroup 6 0x241038055000e082c10484fd0a6200141f4817101a612ac3728f6d05ca177c0ee40558012082410580050162076c01080d1054a0e641cd839706b60e540938137106a03bc02a814a81a30024104820b000a02c40ed8021072e0d6c39b839507360e6409390b5106a015409b825101de034417a82fe8163002427e80d5001213f4104820b072a081c01082110162163c0848385056e0d1c09781d70706013a051c0a3106904be104816c82130024104820b021102c60048209041602c4084c2cd02d902c600480b1046608241058021042213f41c682b7009e05b207fc2130fc902c600482090416008427e853106ae0e4c15682af0946153c17840a38a763ac432e85d10335002629880051c161b5421c842d086e02c41ca8397025e028c81b8d65059206b416d867b05ce002401080ff1d9100260048f6d0211028e0978399072e0e6c05883951c1610b436a80a307e20dec09b8d0b005e09441418bb9187e2ca45fd80df0d6a1d3415f874e814704bc1cb80b1072a382c21b842d08721b54298800506ae0dfc01e81a5040a028c2028dd9004104be1cc839b0daa14c400283570a1e076c09780c70b0908163418016825f0e641cb839b01620e5470586d506ae0fe4097813700ae049c41a80ef086e08141738308840b10b4068412f87320e5c1ca842d006e00c409740b19c161b54058839707360e541cc842d016a00e40168033025f04bc068c13701a1062635987d8816302c436a8399018d03fe00283570a1e03fc81b8d65035a108408284ef0956161401e877681ff04846758cb901fd03461288dab05060a040c4401d817e2e4200ac01d0012005400d850d08a5031e068820b003614c4189836080d301a416580c681df1c3c3ad4069803a0bbc004836301a2082c00e85310a1a03bc0348321040a0a82165c0ef0416006c00a801d06c600241d282ef0a1a081420c42318a1a0b2c118414587fe1f8a08ac0510a7503b6212848101d901e608a807881eb05140a180f5190911866ea8e5487cb3fbc499421787ca057425282c3042d1116256849e887f15247cd443d8c56354220bc7430e2e1f02208c7ab06a21ec2204c54b0ce2176485043ff9982203216bc42505ad0ff61cc804687f73584149804e87ef324c0868f3087cf10942ff815d0902375a09ac48103ea056c09a418b83163eda1dcc50908e6174c2a581f302aa17ac81c81d4875718d40ae90aa853b1eb405587a085130a2414e433da1720cf209ec3e502790546056815081330264738436787ba411a033c01b00cd0b1626182c485c31414222409183e202420d2c42d05c1028e0d280a2865b1cec196413b840e04ec2cb4365821a3d821a6c051198d0cfe74181088483090473d42f18382134a15ac42d21720bc4326819721750ac60d182da847f12c474d4059986206a425882b113d610cc2358f4b1bf608fc6c185ef0a9e016432a41f98a6e3dbc0568f8e80ef10b480782b5065601dc03a83fc834f09cc0fc81a6867b04ec0f5433b885e10f219ac15d03ea19e436043298492021a189c2510d850c3e2be87d886070b44689406f9bfa0d64255806f20f50be61f78d4485530d6415440d981b22af2148c5831f9509fe80f845684c3146458d41939d02064c2168583154e07ea0c9c4750325077e2548646832710b40c98261085a3a040ef827f07ce258437283f684ff42e42c1827f00ea0cd213fcee506550986178900684bb409c8384193885a11542168457073a10b412e83fb072a0d7c0c9425d8b0601b46d084d2848309fc833423fa04a3782112c531205908162868f06838b234443e887102be223a0dfc2411192244c0ac8978815b0c940df83eb015906fe1f58273037e0c940e282050ab2009411281d504c61342112c32507d609cc10285591c8e06fc11281c9177d089601284f304e637641dc85c709a108162c1857b09dd06fe1f5873b04c9064e1f383cf1aba360a095c12b20d640c209dc42d05e205940b390bb0652008205bc355091101be0198ef680b3013c1b38592809b0fbc777403584f6118a014cd910c7a176410984e30ca1008e02c83ff1cf606ac1d1850d05f2086c1908087217200d40378051027621ac23080b70326221c1028b6b152e2db465b81bf0b6600842ca8023007201341cb8029015622f20c9c06f00b2021c1d183ff00a221ac23090b9035614c40c98b210c020eaa102c059035601bc0288087043610ec17c807b161a32dc2dc8645092506fe2988145060631e2037c0350356081201ac0591cf642e419085310a1a00d431681d30cda01bc1c7823e816f01641ff8e7b2172050c20b8d1280b306ac0df8059016e08165b7807b165106fe28681bf085639ec0a086af200617bc6fd41bf867a39ea0d5c3131a25063e4d48c34810f3084043808b17d5021e610808715f603c40d5818e80c700241078d6500c506ae0408c2080f30d3403c419f80b620d2070c5a501c1063e67d8b6883173d54743416f82b2404209acdf11d0d046e0289062809314947fb40478092046c204805b2192011c2568e9a808f011c09a87150092169c775818b05220014024811b0812016c0b790c883171a142fc81350e2a01242d3830f031d046e09a87150092169c7968f4d008e10b408d8261219905be1ec8d84826b3cb43418f4c80930f640248d852192014409a829102de) (ReplayFast.packedGroup 6 0x11c0248a13141225444fd89d5015604a406880fb0be626c46528cd3040e09dc69d88fc8193033c02486f710650136067804d0c0e1bda044c505094e3da2026c833009319240248089102d012640b80cf000220c406b80490a3a1f6c3d4848101921a5400284a5009a20a2064c7db019e0004418857f02ba0e64064800f01be1fc2064c74d026e02e425d81ef171502263d480cf0192022410d845d1cfe05d4303808681bf07dc7b040c9800a035a044c7f1019e00043d488310902109428c80d703ae012406780011062055428e86fd094a3a0c0e6857f0f52142c3ed88290192013414a8c99100a20ac41681e704f608041aa863e8027057428c817503fe09f47b080890025035e3d480d71062037c46a80490a3a03b206fc7a9019e0004024851d1062120416b87c281af000406740b38ba207f47d340498fb6012440280cf000220c410087a90a9202cc0ae8ab6809301241ec80cf0a1615fc6a287c28093035c3ed87a9019e00044188e870c7a17647d381fd02b6086424087f1102e062c19a86cf026a09dc06f817300921d3206bc7a9019e035c000883081af15241f3841d1271033e0678831106a016c067883103ae20d4281851d00a2045432f810d0c9207b432384a502ae035c3a687c31052205c0e181b91eae196416d41b98b06132c41a81150cb6318c02884ad0dea192c01a83f3037226b409686c882af20c425281d70f8620d402887db1052205c0ab8805015a0b6c0f38eca82af144c08a865d0ba201446608c97006a02bc0ab85c883db20d441887db218e1ea2086c1150cba014441886790fb5033e41a810d00a207b40da81d703261f6c0fc84eb019d07e60eb8835022a19742e887a91452064c0fc80ad100907e641a81150cba17443d48fa709d210b441b882d091220ba0f6c7db0f8620d408681150cba174421690b90a1a27b422b8155042607f41a0410d8fe207b408688351c5e24e20f6c1d70fe21f6c1fb88370d020d947998eea82ef27b40f582b51a25005e6b4801682db09dc112414b841a10c2098c1550289037613c86b920c619d205dc05b0fc901ee0938f210ff5005614e874080030e8c000842d1d7600542bf80dd001e14941d185af03da40bc6c68469040a075c0bb84d71d92064c1cc804719c604c40f9850d04fe115470480bb05720e3c1218277099612b40a5807b03f2098440d860d063501ee3a0807b0f51052e83f814b02da1ea20bbc50d085605dc23c42058a1a08b4318841508520d020fcc625036e2eca0f6c00d0cda412c2179048802b10b400a41dd89ea013a00ac0dd0326363412281370732115c05c84550b6e09fc4f6801503ba15d419d8dcb173e020c55841dd88aa15fc13f89ed0a1a0e8c6538deb048e1bb400082271cd5076e13d80050771074e78e832c8353045437141a58a323b840d08444833f084c0ff82010fd9065e85c81968337248c0ba888682f3045432e85d10fd605c6660881482db08bc05c8bb281fb10b485d81ad1a06074c6c140dd874e15fc1238dea81b3057c07e407b80f603740a5830d060203645554151815a034a07bc1150cba014428185fb1d4a1c92064c51d040e351413983d90d2a129441481ad193203247bd806a81d31b2c07b875a81af1f6c06b815d0f51035e1ca80d70876075c028815112a6252c2638949097603a44a68101064a02b41c4817882a3035c0288151069a197425d8e5082a3075c4ff80ab1da5053e0e084d0827b0204114412f882e01fc35a411b8fc633fc406410985860574252821709ce13a42278ee7027903f6253865081eb156c0eb885a81b715ec259824081a705ac09340d181560d22040cc451d2602045b740c38252212205ac2b906cd02ce2408f1a803b094405c813701de0072058c02b01c9028e0d68435098215ac250409d8fc6417443b407f813a01fc02d80510eb1027604e84a700b609c43ec80c30fc50276289853f094e016c028827103f101fe03f8305094e06d402d809d014613840aa8151024d028e0da83d9008e3dbc28780ad04ea313204ecf8f051a1f8203fc11b00b50156003839507360154127807f072a0e6c09b8bf701022d8a03fc00700fe0e6c127407f872a0e5c003839b1a4e04dc6958055084e067c418407b8e3e036a03cc24f026e2fec02ac0ef00b61ad2020c0050a1e01041f88c4c808314e41cb80070a220e6c04e840a807f1644288807e8077001c02d4031a06e03d401040099ed605b2003c39b0012082c0038031016900de02f814e8063001c01d803300620fc41a140318732001c01c8127006602cc1ca802d04a204dc0778b6300f62b6a003c009041213f42988357072a0154003800d07f200c401b8399073601047b68397070a049c644909501de094441a8bfb15b60c345fb40378062002427e835700aa0fe4636849d06960034298839708de0bda018c00900aa13f41ab83f9001a0e541cc80b1007e00c40e0803d005e0dfc1cb854f006e41c4195403782aa13f4103849d095a03040eb883500a2079c0514031801213f402a800d06ae0fe4058803f03520e641cd8007072a049c0188d27006e0e5c41a80d1093a14c40f68227072601e4077830881a341d407e403f893e0cbc251403180aa0e6c018837b072e015c01f403187360e5409b805506ae0dfc018839507360fe40938399072e20d4077814a8163)))) (q (q (ReplayFast.packedGroup 6 0x37407b4085874202141cd807f0f8d032e21d8150810b0da4281805b00a2045432e8085024e05541eb80cb0ef603c635285fa8197049c0aa805b00a2418c85487c4810b01ec02d81150cba183c056800f1fba0e74024407b80fe06e402d81150cce17e4332862f02561f02018c4a50e7d007e0eb800f022a197c281847701ee1a6c39883dd218e22ca005c3a100f614c4079800b019604ca005c0f30016075c03d81150cce17e40668051080231c42d085b51ffa413c078801f0bce35ca00fc125070a11c45948c351892311c2ae8827010a0a7a00dc869081a2172005c07b0016006c10380f31965006e0058c710302075c63885b500f603cc7fe400b98e206fc0eb807b0016006c00f8209038a051c0a081350bda00c42da41c580f608246388401038a06fc00281cd01e6359a0e6c1130bc211220e2c1bf000a37620dfc1d700f6034c0df83f30d16003c0e2886907ea21720e2c07f03720fd43e941bf873601ec08a86650c5e04940e2807f037d071602381150cca18bc20d885c837f011c20d87ca837301fc3e541b18662003a0b1c04910123f74407411b8236058c3f141a3815a003a0ccc2d908b5062e61e8c3907762f9a012c0250831060e012834082ff009425e4173804a1ac20adc0250921055e0128602808b0094022414b804a1be20a1c025200504f60128f5c826b00947044105804a351207dc0250a0103d640480ab0fad037e0d18c908143009427d817e813f06f416d81ad0562171c37340818b461faa033c3eb001d00f603d8533007a052412480a10102019a01ec07b085a14cc06f81d71cf603d401e82df0456358468189eb095a335c3368155217203f40e08249013d03d6689807a81bf052403d853301be39ec2168d13080609fc66f806d200e013c12480230d39037e03d8533049210b40eb8e7b029205dc201815503060a4c1fd804f095a340c0e0809f813e028409e40db92aa19e448040cf80861fea057c8690c36212a050c0490142120c37040a19cf60554024886b00a2123c4488e2f1109027e23687b713d217da033c42d059e0124689856105f5017620790070d3a013a011c02300ba0d7c057405d804a008c294854f085a09fc85c801b06e6028473a402380ce10b4011849d009e42e402e8d131cf610b4011849f028617bc16381e9217210b413f83450aa2153c689859303a60414308826b080e361a011c09f00ba15442a7842d04fe344c73d835f004613dc2b58673190a074a04fc0251a260174033854f085a09fc73d90b9009e340c0a183450bde0f541e780a1070e0dca02ec06700ba27b4803804f004a153c03382a9019e0f4402e8ee320ce007c04f80af085a09fc85c811903e2185c14c40cf804a017473d89ed200e019c1548c79013e02bc2a8854f079632140ee405d804a019c154809f0aa2153c216827f1a26188412f805d1a060f542e08da904ce0e1c24b40af8a9e10b413f80af0ad2097a057c0251cf63b8c63c856720cd027e033842d1a26153c13f801b190e027c0e9819900ce0aa4216854f013e0f3c68983d104fe006c0e98407009e0ed41fd409f9cf634c42bd80670552344c64380af00361a1c2a7802500ae10b402784f5013e0a4a057c54f085a0f5405083870469019e216827f1cf642e4217832507660bac0a1834500423574033826280af42e4132833c801f003c02b8858814b0b04024400f804a033c06f881d022a197406d80a503ae216c29f800f08260e2c42a884704e21dc43e4883b07de070c3588857015e202a06fc00f0326037a06dc00f01b6029435c893f03ae216c007805b022a03dc32d8667094e129463185f911b6255c2c183ef021a24b480989f31c7903b633385f907bd00c6139803081b7064c4b740cf8326003a052c395001d015e1cf800f8fc2033c1fe80cf0002215405287af02ba214c40e800f0ea604a407a885b0a7e015c07d848b0432202c25385d101b61f2202bc853103a003c3a98129019e1ebc0008855026e03b41d68049091a012c02b8ae681b717cc14440a581ea003c40e80cf10b6214c3fb875308fa0e64076400f819e000442a80cf0afe003c06d85d10be603d442d881d0fee09f405240db8fee17fc3d740cf903a214c42c80db0fc204d406f880b03ae081c0a580470a62055c42387c91e9209cc0d6846b05b6033c6b287531e26108425f8edf18c20e4c1d282e682af01fc42a414b81be215403f80070f9104d606d880b085a1f8409a8e7b02aa38bc7c187f6826b211c0eb885b1aaa199431786670bf204aa06dc7e1026a055442c8cc10bb2199c129811501be036c314885a826b04d466085d90cce216408a8e7b01bd04d673d82ba821b009417c410ba172101c216835707e2167418840ed8156211a06fc05b10a9035e0ad901c819f049c10382db1aca0326142833e80f7010c02d87fa809b10e400d81b1041a052c1758f0e8087086c02d882103ae086c02d88690086086c02d814910c9010e10d80431eae12b413e8517163607cc740404380b608dc02d827d0a2e14d4732865d0cb61744631885d07ea2154125807b0fc90096085804d004a17d428582490a1a05ac5358043038a075c7f481bf04fa29c2026c4ed09e6142c02681e303c240b2026c02503f50126024839f019d01260248399019d01260eb8049047e033a024c0cf009a0324122874d0f52) (q (ReplayFast.packedGroup 6 0x64c018801f008d00c60938155003619b40eb81a90cba1744307821309d2007c0188d071a2500c60eb842d08aa0ae4169900719be013c8338277095a192c1b8890a803f055400d81d7035219742e8821303fa10b41818e0b0079006e0a4806f0036034c00d801f186212c42c180728037007c00d8209040e009e0e18c310962160c81184d0803f3d2c03781150cba174400d8207003e12c4013800f0062082c10489eb006e0c5c0fe84ff0cb6318c001808b042a25e44a1893107ea38f2045c003014e0fe40574073829e049a00fc01b03fa045432e85d100de049c001815501fd006e00f8433026a003c29780fb06a6045403781d70cb6318c32e86190006006a00fc01f0386007c219806f026a14bc07d8353011a00c404e82c50866035429780fb00e606bc0be808b0472037c1c8409d8962160c0fd84d0811b10cc00781d7022a01bc001848910d1007e2198135037614bc07d8353011a027403781d7001e0454219801f09b21224368409d811a10cc09a800f03ae04f429780fb06a6045432d8c630cba18642e8806f00061dcc4348127081a04c2046c433026a04f429780fb011a1dcc10f81271b4227ac2c18f1f0565023621981350a5e03ec21989eb0b060974159408b886613140be847a81030204400406f88662c1c618827f19be015e5838c31096207042674053872e00f2018c00310b9005e199803100a601bc02b803100de014c00b800f07ea054c25680c480df014c03781a3002e355434486650c5e022c6be406f802e01bc6aa865f07c214fc281879f03be1eaa037c06f00620c0c3d6406f8a7e005c20985030092355432f806f001e023402388b303be21d2046c0311cf600f429883c280df005c20984110d11016e028802e80a7000c3d987a103ae1e9402980511cf6055431485f680a714ec32e85d1023d00ee1f980358cde003a00bc0170063000c3d9402f897200f200bc1930f61000e02d803b00b600c401781150cba005c0aa85d1000600d44aa8cc100de26d201ac05107ae045432e80030a06129485480f0806300bc02881150cba18d400b815503ae000c0188035013a257a01ac1150cba005c0aa80510c6a00bc01880530b06000c04e806f006a24aa037c06f087609cc103808c813b014408a865d0c6a0554018806f0ba2000c21d8cc10426201c0fe8273011b0b6c6b2817f0191014e0018818805f014408a865d0c6a005c0aa8003005e00c440c8003002e055402881150cba18d401780310cce17e4332862f025620f2017c051022a197400b815507ae000c42482a31071005e09380038876005c741805b00de0094001806f0196056c037843b002e003c02981c90382187c017805b0876023400b81c700de3a0c08a865d00a205548568025013a1744660880d087e053402482c10c32030480689eb000e0c5c07540c1813a012402d8051011a045432e90ad0572174466082970d122052029c09d00b610ec0468017022a19740288155215a0ae4618814d05ce012402980c0804b09cc10380ad035a3c4200cc3f120ae0d7200bc0170032009201dc00700dd005e037805b000e005a00cc03b00dd005e04e808d00b6045432d8c630cba183c028806f0a66075c00c809f002e373c0ad810103863d5c0e884ad025a31cc36482b907e60eac37a88c0813f06f423581ad0562027c25f82e7063e12d41a74017808e027402481d7011a016c08a865d0c1e1744037843b002e003c07b8fdd109203d466081628033075c0378e8101e6005c023809d0092075c046806f189e016c08a865d0c1e1744028800f01ee3f7442480f5198203b460988971b56006207ac05b022a1974307809d0092003c7ee81d7011a057422388c1039e01fa079c4b1099d03b60eb800f022a196c631865d0c3217440a281792112084c25684e9051e128204ec3a5013903ae424821309d207f41e08df701f235940b8409d872e009604e81d7011a016c03780250afa06dc06d807f04ee09ec16d80dd81ea1d2206dcea910910096046805b022a197403785331ca2055406d81ad040e126c6b2846b097e094403081bd04e60134132867b18c2009206dc1150cba1744661880d0d22202201ac1150cce17e46688cc500690236037808d01971a0c00b408d80b60274007806f000e075c3f187eb022a199c2fc851307ea1a24046808b1f0a0a7c40d409d839601ba042c45f01d501fe08a865b18c601442318caf1d8212b40d8407b9912003a037c07b082601fc03787bf00f6104c03f81d70fa6016c08a807b082601fc07687c080f706e403d806f04ea056a03dc05b022a19742e8863500a2049c0aa83d700f61294225845109ce0b0c10981250d4a388446c407b80b60144093815507ae045432e85d10c6a01bc21d807b08963644273821311ae2574710852f0d6e19ac352407b894e23b43bd406f8876032c042807f00f601bc2a4809c80df011c1f183db001e370c03787c480f710ec04280cb00b601fc06e814101e6003c25281150cba0144056812700f6036c298866a81e704bc08a86670bf2199431781d71afa23ec079876c8283032c0dc40f39aa202347e040dd80b6045432e80510a06137c2fd8db1057205542a0800f191e049a065c1d7072a032c02d8051010a10ec07980dd094e1f1c3a18f490f7501be18e839706b20bb40374125857e0ea402440f380a2) (ReplayFast.packedGroup 6 0x3a4057804701661524021808b005e0e5c024848d02ba06442f14021857e012200cc4a700fd004e3fd87b302ea2192004c02b035a01ac02080090026015400381768027010461880d5015a0e5c064804900ea027c0aa817701d2109423f80b30df9002601581ad04e6004c14a839707e212fc03a809f014605dc0268019034e09a427f8008803309cc026805f00c20ce40108019012e018a009c02b000e06b461880d50492061404380e702ee03a4252808d00da00dc0098094805700ac03b81eb01d200fc076808500d606b461880d500ee07ac13981d503e63ab4015804704ee0174074804701161204170801a80ef00ac03b803f850e00fa04dc351009101de01581ad00d601dc85c80fc80ef021407480ed00ed021629f803c80ef03a461880d5084a0554023809b0df90176635808c805701740d682730972376403b802b01ca0a1404282b080ef09cc02e84b91bb206b425f80ef00ee13fc27c84fd040e083c04c849f066e052c0f88d1701230924071407784e612e4056867b067e09ba02ec05d01d210bc73d90b9085a065c0a1810680bb0124056800f035a30c406a847f084a017400d807502aa113431d86151fb901d6015809f01c90176160801a80a701dc036805302120172035ce8104e605fc00783ed0b0604340c980ef00d601d4142811d0232048412480910196062c67880bd0c0a038a065c39d01950246139817f0b0604340c9832b029a0872035c0f10b06024403540f1832609cc14582911bb2177a077c11301de04cc20f817280d709cc0bf8583021a064c0358e83043903be07881131972367c1c080ee81e33a04077c113026503b6252808281d7064c07440038006046a074c00310cd039e001819a803b000c00e40e3800603a206fc0030eb5036e00180ee81ab000c43540d380061252067c0031539033600183228197000c2b940c98006136a062c0030d99030600182dc817f000c11040a9800602a205dc003017d02de00180e68167000c7c940af80063de2050c0030d790256001899a811b000c4ee408b80061eda041c00310850206001886080ff000c3e840778006233a039c003121101be001891480db000c511405d800628ba02dc00311dd014e001897c80a3000c41240438006204a01ec00310dd00de00188b68063000c43c402f80061fa2011c0030ffd007e00188bc8037000c427401788fe0122005c20701f5000e0058003217200bc0938017027605da00bc01b002e00f200dc02f0006007c005812702aa045432e85d11982075c0118814802f000c005802f024e05940aa80e32172007c00b8303047a03f400d803105f9006e00190b9060600bc00580fd024e059421680e3047a075c00d83b1002e14cc2038249052606340d581e4805f000c25c802e806319742e88407033d00be0018d131cf6002c4f680e3217208c401e40038006033c005801f00060454003865d0ba200bc018812702aa08641d28e14806300c4005402f801600bc018c1d70006072c42e886900fe09dc16d8cd8805f002c003801f024e0554001852d0092045432e860f0ba2084c274884b0e120dc200fc0030fca002c00f82bd004739ec68989ed0326038c85c80510a66101c00380a1046205ec3268ca71ff60dbc04a401f8006008c018801b003e049c73f8017006e00bc0eb892512f606544a3403782ee002a017c01b002e14cc01740318036007c0938e7f0016005c29980bb006205dc01740318036005c3f38c0f0fa900be1f283288047010c48f401f8016006c00b800303ae007c01789750dd2247c4bc8265181e24c200fc01f0326003c00f842d00a6075c00d80170fc61f9c3f587df016e0bf200fc0030fc9002e001800b0fca39ec00587bb0016064c3f18023085a006c1d881d70a6600c400f82070fd605b403f401f803e002c0eb801b032606a432d8c630fc61fac8078325001e422425683268063007c00581d703263dbc3f5872f1d49008e216801b003e075c0d4865d0ba2005c017827f200e337c027906704ee12b43258080803f002c00d8017090a1f9a005c01b002e000c00f816b004600c40ac803705e6002a01bc0030a6602e470a82191746176412686670229002e00b803102b2007c0b583a500162fa403e8b671d26020c57a4031803e000c3e64023803e000c3e6801f02d60e5c299801b0506005c0ac82a71825007e0118017003e056421681d7032600c401781150cba1744109814509d2103c007848902e100c601190b9024e01dc3368d3100620c0c7b68311007900c60c98047024e42e40118077201e075c00b801f02b210b4018803d08aa013c15c83fb04ee12b40cf85cf18c619a41d281b7024500c608a813501661972011c017003e0564216801b0a66140c0118115040e1974333865f0ba217e410984e309d2075c0c98037024e0ec4018804703be04d4112800f04ee3edc422848913b100de0c981d7003e008c103842d015a003c7c181150cce17e4332862f006e209c428812b10c500de00b8159022a19742e8821309d2086433385f90cc616f40288489103e036c0fa8fb70a62033434b819c80630efc011c533049210b400d802f007a049c22a8d31063201b4011805c803f064c00f805b03ae00bc0188e7b0cda042a018c7c7003606a433385f90cca18bc3e0812b0f95007e00d8017003e12143e7401f824e))) (q (q (ReplayFast.packedGroup 6 0x6400b80ab000a0574240843b0e9600fc77082e301ba1d3c008801e802f00640028011090210940528552800b001c00c80390e8202ac0028549008e00c400b80a51caa18ec30a801b09d20dd2002c01900721d040eb87b9005a0044055803b0a32109400b80a5172e184c31c8641089a11942338161009200147a24039805a00bc3d1401b814a0dd401c8f44803300643d0400f82520de483b860f001d006600d8018808700ec0ba827d1dd6146c34084e70c6d006e15e8007002201dc00187d9006e00bc3a2804b0086006c46c8967008a3a1a00dc043002200dc017874500961f6405287bb00ee006c022ce8501ad010e00187e7006e1f64021827704f60b6c3eb404380761f640fb82608083001c428403f800e0054047403d800e00543e3403b80563afa01cc54906da0dac2308214804f126401340378c12009a017c02f004d00d60138021093100ce1238026805b009c10d8608802b008400a80b9008e04dc00e8033036a0624726802c806706d40b58e4d171500b609b81b502d629745c586b5094e122a00ac30f000608bc00a801d1c2a1204367842500fa04fa013c02d0056009a001c23f000500c61d78002805f0914001402d8a46000a015c57f0005009e29e80028017110c005402580060e8c0254023874e000a000c003040e00042c0810d05b604146b28223050a3a0c81e4021873e000a00fc0251d0601d200ec0010005006e03b8bd48033000c00087e480230e8c001400f810e10f2006c0ab01a20382005c4411b89002640d80c30ea1000e0038002800b080c09c400380a2000c017807f03ae00f4005800c8007075c00480c1005e00dc001804303b600f2001c005000612a403f40038006020a002c009008602840288003001e39ec002400f8006075c0aa8083007a1294074802f085a016464e81a501a9001607680e88007075c01e801b005e08040028253002203a42a48019001e035461889eb03420c5c031800304ae0fd42f485eb0c3a1a1477e83bc8033006c13d8050801f1464002801b0032003c65086850bf2014418a829a801f03e41f9800f07ea020200cc519003600bc100800504b217ac3428081012600ec65040058036094c0eb8005002203a425381cb00e601bc0d9823b00c60d5407480a504a615242a2801d01aa109428c80190de5007601381af0139006e00880e9094e006c005805a803700240214019840200ba002c01101d2129c03f800502b60072008c193003a00644f6842f03ae004402690b9085a015c6898e7b0556035436e8231016e0a4c124818e8033002c01781d7007a014403f800d808605bc045400980122c2c00c8273035a0b6c21a85891a7609b425a84ff09f2083c00d800d003e043c08b8061011a12fc0a58090803f1624585845e801b12d40d6827303aa02c424d8157001a017a00dc00905b634ec00d80b10e39006e0038098801b019400683b68033001c008c02b05b605da005c00b0046075c01781ff00fe014401e827d04aa022a005c02f0042004400380190432175c30a801b0016116c05a804e801700bc0108011085a00bc6e08d310042006410c85d10be6175c30a8011040e14c401b8007001611541a982b9008a0ddc112801f00e61b6440d4019805e01fc0ac808a8023142401b80e901a608642ea8c930c7200445e8801901d1004606982190baa18e40748007005a122c25384410062004403b811101a900b60eb853f0a82014c066806313d500860178037000e01fc05d808b03ae00f429f802101d203641d28076804300bc103807f00a2022c0eb803d004209dc11290b9085a10540c140218a7e142401b82551ed23edc04484dd095202542f880e9010602046318071006a018c1f983c8800f0e6401080e9072e01541cc839b072a00840038078804300841cc805c80430e5c1cc800707360df40c9824f026e036c5f88bfb00da093c09b80db17ed001e01080010042001c1ca839b01be01a40168033026e036c01c803f00820944067804b15b500e6010800700d200e433b403f81b604dc01f4069804201761cd8395072e35d409b80db00ba00fe1288bf6800f008401f8d75072a0e6c1cb8007006e036c0eb805d00fe020c040803d0952193c780405d8106026c040403f8042001c77c8069007e10ac6988458807f3be41cd80c680430e6401f83f1000e02a4074802f00fe020c0af805d0a820f64010807a807f0e6401f4097830e173a01fc097000e0d5c01f807e812f0e5c017800706ae002c2118207012e029c03f80e9094e3df436a8282812f0d5c1cc837f01d23bd415c81d7012e129c01b803f0016108c017815f089e18e4747803c807f00dc01781d7018200fa04bc399000e01fa010c3970041025625380ea811b05341db407b8a0a102202ac0770115013e21680550016013c216845505a200040c9801d874a0072005c5310015013e0bb842d08aa09fc22b81d7200e05a42348cdf00c63efc833804f096e09a4339825b00f5003e0338063001d01261748048810f0c34024404b80960122042c487009101de246804880db0c1c024406b86160122007c3d3001d018e192800e80c3040c007405f878e003a02ec3e9001d01561af800e809b059c0cc404187e2410201fcd5f01d100de01f8395006d00fe05f80371ad2031201bc037016602bc02382d5191d00de05780b3015a) (ReplayFast.packedGroup 3 0x740028756802b001400a4009800a002400ac01d0f650026002801d0f9a0044002801d001207d44104009800e021400a802f003a001400c8009078a2642004c0070032001400a802f010a002401d8159003a327c3fd400983ae00744f383cd1341001600380050032005c0ae8481001220e425280210035005e00380050f59002600380050f5a001c002881b002e00ec28c8019090205740218ee1003e00ac00387f5101200bc082810d00ce2124004855e803f001c002881b002e1204021803d005e1fd200bc005002d006e00380470051005e0eb8040800b006400b81d7006e00bc76a80070076146429f8037005e)) (q (ReplayFast.packedGroup 2 0x11c000884d003208bc05c907f03b2002c5cf40058006208c000c001000a00744104001803a00040178019000a117400987fb03fe00240eb8868801300ec58b4001800e00040238017003a006400a800510961ad4012800c8003001c00e803303ae006400480051c2a21a401d8001101e09ec04b8cc2802f) (ReplayFast.packedGroup 1 0x11003a008c0038001004221740238035000a00644258e150eae02e435a800d173e01ac0074001800e0004001884d014a00840138023000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23226 : (runProg 6 (evenMask 217) (s23226,get4 s23226 0) p23226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h8 h14 h28 h30 h64 h78 h84 h90 h96 h104 h107 h108 h116 h117 h118 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23226 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4965 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1242 57),Z5680,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2433 107),(R Z7463 u104 104),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3645⟩,⟨⟨(R u8 (R u7 Z338 7) 8),(R (R Z5076 u84 84) u90 90),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R (R Z1579 u15 15) u23 23),(R Z6622 u116 116),(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,Z2670,Z3883⟩,⟨⟨Z638,Z5258,Z638,Z638⟩,⟨Z1824,Z6812,Z1824,Z1824⟩,(R (R u121 Z2964 121) u125 125),Z4392⟩,⟨⟨(R Z966 u84 84),Z5420,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7051 u116 116),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,(R u126 Z3302 126),Z4814⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4985 u14 14) u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1363 u28 28),Z5746,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2504 u104 104),(R (R Z7592 u28 28) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3753⟩,⟨⟨(R u65 Z430 65),(R (R Z5121 u84 84) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u1 Z1663 1),Z6733,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4068 u14 14) u78 78)⟩,⟨⟨(R u71 Z751 71),(R Z5322 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1902,(R Z6841 u28 28),Z1902,Z1902⟩,(R u121 Z3046 121),Z4484⟩,⟨⟨Z1023,Z5498,Z1023,Z1023⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7084,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3428,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5007 u14 14) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1392,Z5962,Z1392,Z1392⟩,⟨Z2572,(R (R Z7749 u28 28) u104 104),Z2572,Z2572⟩,Z3789⟩,⟨⟨Z493,(R Z5171 u84 84),Z493,Z493⟩,⟨Z1726,(R Z6759 u104 104),Z1726,Z1726⟩,(R u117 Z2862 117),(R (R Z4120 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R Z5345 u90 90) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1975 u118 118),(R Z6869 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z4733 u14 14) u78 78) u84 84)⟩,⟨⟨Z1103,Z5550,Z1103,Z1103⟩,⟨Z2320,(R Z7156 u116 116),Z2320,Z2320⟩,Z3517,(R (R (R Z4924 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨Z292,(R (R Z5040 u14 14) u78 78),Z292,Z292⟩,⟨Z1481,Z6174,Z1481,Z1481⟩,Z2623,Z3861⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5208,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1761,Z6786,Z1761,Z1761⟩,(R u57 Z2943 57),(R (R Z4264 u90 90) u96 96)⟩,⟨⟨Z884,(R Z5374 u90 90),Z884,Z884⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6919,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R Z3233 u64 64),(R Z4754 u84 84)⟩,⟨⟨(R u71 Z1161 71),(R Z5610 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 Z2360 62),(R Z7305 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3579,(R (R (R Z4944 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4969 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1276 121),Z5688,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2438 107),(R (R Z7481 u104 104) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3663⟩,⟨⟨(R u8 (R u7 Z342 7) 8),(R (R Z5087 u84 84) u90 90),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1594,Z6713,Z1594,Z1594⟩,Z2680,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨(R Z647 u78 78),Z5275,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1831,Z6817,Z1831,Z1831⟩,(R u62 (R u57 Z2972 57) 62),Z4416⟩,⟨⟨Z971,Z5429,Z971,Z971⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7063 u104 104),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3325,(R Z4837 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4991 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1372,Z5773,Z1372,Z1372⟩,⟨(R u57 Z2522 57),Z7602,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3758⟩,⟨⟨Z450,(R Z5128 u84 84),Z450,Z450⟩,⟨(R u65 Z1694 65),Z6740,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 Z2792 62),(R (R Z4076 u14 14) u78 78)⟩,⟨⟨Z777,(R Z5328 u90 90),Z777,Z777⟩,⟨(R u117 Z1914 117),(R (R Z6846 u28 28) u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 (R u107 Z3056 107) 121),Z4508⟩,⟨⟨(R u117 Z1053 117),(R Z5516 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u108 Z2279 108),Z7095,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3439,(R (R (R Z4909 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5014 u14 14) u78 78),Z141,Z141⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5978,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2581,(R (R Z7768 u28 28) u116 116),Z2581,Z2581⟩,Z3823⟩,⟨⟨Z522,(R Z5182 u84 84),Z522,Z522⟩,⟨Z1743,Z6765,Z1743,Z1743⟩,(R u120 Z2913 120),(R (R Z4140 u84 84) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z5352 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),Z6885,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z3191 62),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨Z1108,Z5571,Z1108,Z1108⟩,⟨Z2332,(R Z7192 u28 28),Z2332,Z2332⟩,Z3525,(R (R Z4929 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R (R Z5046 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1495 u125 125),(R Z6342 u116 116),(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2651,Z3866⟩,⟨⟨Z583,Z5221,Z583,Z583⟩,⟨Z1768,Z6793,Z1768,Z1768⟩,(R u57 Z2947 57),(R Z4292 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5380 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2136,(R Z6961 u28 28),Z2136,Z2136⟩,Z3245,(R Z4766 u84 84)⟩,⟨⟨(R u71 Z1169 71),(R Z5645 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2380 126),(R Z7409 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3595,(R (R (R Z4950 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4974 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1296,Z5700,Z1296,Z1296⟩,⟨Z2451,(R Z7520 u116 116),Z2451,Z2451⟩,Z3710⟩,⟨⟨(R u1 Z389 1),(R Z5097 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1600 u96 96),Z6718,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R Z2687 u56 56),(R Z3998 u96 96)⟩,⟨⟨(R u71 Z736 71),Z5301,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u108 Z1853 108),Z6823,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3018,(R Z4448 u96 96)⟩,⟨⟨Z977,(R Z5437 u96 96),Z977,Z977⟩,⟨(R u107 Z2230 107),(R Z7072 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3339,Z4844⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4996 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1378,Z5818,Z1378,Z1378⟩,⟨(R u121 Z2542 121),(R Z7734 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨Z470,(R Z5137 u84 84),Z470,Z470⟩,⟨(R u65 Z1701 65),(R Z6746 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u120 (R u117 Z2852 117) 120),(R (R Z4092 u14 14) u78 78)⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R Z5334 u90 90),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨Z1928,Z6853,Z1928,Z1928⟩,(R u121 (R u107 Z3060 107) 121),Z4654⟩,⟨⟨(R u117 Z1067 117),Z5527,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u108 Z2286 108),(R Z7105 u116 116),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3489,(R (R (R Z4914 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z5020 u14 14) u78 78),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6002,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2586,(R (R Z7810 u104 104) u116 116),Z2586,Z2586⟩,Z3833⟩,⟨⟨(R u107 Z535 107),(R Z5193 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1752,Z6771,Z1752,Z1752⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z4168 u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5358 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2041,Z6890,Z2041,Z2041⟩,(R u126 Z3203 126),(R (R Z4741 u14 14) u78 78)⟩,⟨⟨Z1116,(R Z5588 u96 96),Z1116,Z1116⟩,⟨(R Z2344 u125 125),Z7224,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3564,(R (R Z4935 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5058 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1499 u125 125),(R Z6534 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2658,Z3875⟩,⟨⟨(R u108 Z590 108),Z5234,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z6797,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,(R u121 Z2952 121),Z4316⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5396 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2157 u44 44),Z7037,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R Z3258 u125 125),(R Z4792 u90 90)⟩,⟨⟨(R u71 Z1175 71),Z5656,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2391 126),(R Z7445 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3614,(R (R Z4954 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4980 u14 14) u78 78) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5726,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7575,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3735⟩,⟨⟨(R u65 Z421 65),(R Z5107 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1604 u96 96),Z6722,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u117 Z2761 117),(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z5314 u90 90) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z6834 u104 104),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,(R u57 Z3029 57),Z4472⟩,⟨⟨Z986,Z5449,Z986,Z986⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7076,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3412,Z4857⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5002 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1388,Z5855,Z1388,Z1388⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7742 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3780⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5150 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1712,Z6755,Z1712,Z1712⟩,(R u120 Z2856 120),(R (R Z4104 u14 14) u78 78)⟩,⟨⟨(R u1 Z814 1),(R (R Z5340 u90 90) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,(R Z6861 u116 116),Z1957,Z1957⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4692⟩,⟨⟨Z1079,Z5536,Z1079,Z1079⟩,⟨Z2308,(R (R Z7135 u28 28) u116 116),Z2308,Z2308⟩,Z3506,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5034 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1470 u30 30),(R Z6082 u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R Z2611 u118 118),Z3854⟩,⟨⟨Z547,(R Z5198 u90 90),Z547,Z547⟩,⟨Z1757,Z6779,Z1757,Z1757⟩,(R u57 Z2939 57),Z4208⟩,⟨⟨Z875,(R Z5366 u90 90),Z875,Z875⟩,⟨(R u121 Z2115 121),Z6895,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R Z1126 u118 118),(R Z5601 u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2348,(R Z7290 u116 116),Z2348,Z2348⟩,Z3570,(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z5071 u84 84),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1554,(R Z6558 u28 28),Z1554,Z1554⟩,(R Z2663 u116 116),Z3879⟩,⟨⟨Z599,(R Z5241 u96 96),Z599,Z599⟩,⟨Z1818,Z6807,Z1818,Z1818⟩,(R u121 Z2957 121),(R Z4372 u96 96)⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5407 u90 90),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R Z2162 u44 44),Z7044,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u126 Z3291 126),(R Z4800 u96 96)⟩,⟨⟨(R u120 Z1212 120),Z5665,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R (R Z2427 u15 15) u39 39) u43 43),(R Z7450 u28 28),(R (R (R Z2427 u15 15) u39 39) u43 43),(R (R (R Z2427 u15 15) u39 39) u43 43)⟩,Z3619,(R (R Z4959 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R Z4966 u14 14) u78 78) u96 96),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u57 Z1245 57),Z5682,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2434 107),(R Z7466 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3647⟩,⟨⟨(R u8 (R u7 Z339 7) 8),(R (R Z5082 u84 84) u90 90),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1590,(R Z6634 u104 104),Z1590,Z1590⟩,Z2674,Z3885⟩,⟨⟨Z641,Z5261,Z641,Z641⟩,⟨Z1825,(R Z6813 u104 104),Z1825,Z1825⟩,(R u62 (R u57 Z2966 57) 62),Z4396⟩,⟨⟨(R Z967 u84 84),Z5421,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7053,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,(R u126 (R u120 Z3304 120) 126),Z4815⟩⟩,⟨⟨⟨Z35,(R (R (R Z4986 u14 14) u78 78) u96 96),Z35,Z35⟩,⟨(R Z1364 u28 28),Z5752,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2507,(R (R Z7595 u28 28) u116 116),Z2507,Z2507⟩,Z3754⟩,⟨⟨(R u65 Z431 65),(R (R Z5122 u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),Z6735,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R Z4070 u14 14) u78 78) u96 96)⟩,⟨⟨Z754,(R Z5325 u90 90),Z754,Z754⟩,⟨(R u117 Z1903 117),(R Z6842 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 (R u107 Z3047 107) 121),Z4486⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5502,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7085 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3430,(R (R (R Z4906 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5010 u14 14) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1393,Z5966,Z1393,Z1393⟩,⟨Z2573,(R (R Z7752 u28 28) u116 116),Z2573,Z2573⟩,Z3799⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z5176 u84 84),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1729,Z6761,Z1729,Z1729⟩,(R u117 Z2863 117),(R Z4124 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5346 u90 90) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6871,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4734 u14 14) u78 78)⟩,⟨⟨Z1104,Z5559,Z1104,Z1104⟩,⟨Z2322,(R (R Z7165 u104 104) u116 116),Z2322,Z2322⟩,Z3519,(R (R Z4925 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5041 u14 14) u78 78),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1485,(R Z6194 u28 28),Z1485,Z1485⟩,Z2632,Z3862⟩,⟨⟨Z577,(R Z5209 u96 96),Z577,Z577⟩,⟨Z1762,(R Z6788 u104 104),Z1762,Z1762⟩,(R u57 Z2944 57),(R Z4266 u90 90)⟩,⟨⟨Z887,(R Z5375 u90 90),Z887,Z887⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6936 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R Z3234 u64 64),(R Z4756 u84 84)⟩,⟨⟨(R u71 Z1163 71),(R Z5616 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2362 62),Z7320,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3589,(R (R (R Z4945 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4971 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1277 121),Z5692,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2439 107),Z7490,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3665⟩,⟨⟨(R u8 (R u7 Z343 7) 8),(R Z5088 u84 84),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1595,Z6714,Z1595,Z1595⟩,Z2681,(R Z3980 u84 84)⟩,⟨⟨(R Z649 u78 78),Z5276,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1834,Z6818,Z1834,Z1834⟩,(R u126 (R u121 Z2992 121) 126),Z4420⟩,⟨⟨Z973,Z5430,Z973,Z973⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7068,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3326,Z4839⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4992 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1373,Z5777,Z1373,Z1373⟩,⟨(R u121 Z2535 121),(R Z7603 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3759⟩,⟨⟨Z456,(R Z5132 u84 84),Z456,Z456⟩,⟨(R u65 Z1695 65),Z6741,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2795 u53 53) u56 56),(R (R Z4080 u14 14) u78 78)⟩,⟨⟨(R u8 Z778 8),(R Z5329 u90 90),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨Z1919,Z6848,Z1919,Z1919⟩,(R u121 Z3057 121),Z4510⟩,⟨⟨(R u117 Z1056 117),(R Z5519 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u108 Z2280 108),Z7096,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3443,(R (R (R Z4910 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z161,(R (R Z5015 u14 14) u78 78),Z161,Z161⟩,⟨(R (R Z1443 u90 90) u96 96),Z5982,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2582,(R Z7780 u116 116),Z2582,Z2582⟩,Z3824⟩,⟨⟨Z525,(R Z5185 u84 84),Z525,Z525⟩,⟨Z1744,Z6766,Z1744,Z1744⟩,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z4142 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5353 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2022 71),Z6886,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z4738 u14 14) u78 78) u96 96)⟩,⟨⟨Z1110,Z5579,Z1110,Z1110⟩,⟨Z2336,Z7195,Z2336,Z2336⟩,Z3528,(R (R Z4930 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5049 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1496 u125 125),(R Z6362 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2652,Z3868⟩,⟨⟨(R u108 Z585 108),(R Z5222 u96 96),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),Z6794,(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,(R u57 Z2948 57),(R Z4296 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5381 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2141,(R Z6972 u28 28),Z2141,Z2141⟩,Z3246,(R Z4767 u84 84)⟩,⟨⟨(R u71 Z1171 71),(R Z5646 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2382 126),(R Z7413 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3596,(R (R (R Z4951 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4977 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5701,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2454,(R (R Z7529 u28 28) u116 116),Z2454,Z2454⟩,Z3712⟩,⟨⟨(R u1 Z392 1),(R Z5101 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1601 u96 96),Z6719,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R Z2692 u56 56),Z4002⟩,⟨⟨(R u71 Z739 71),Z5302,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 Z1859 108),(R Z6824 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z3019 57),(R Z4450 u96 96)⟩,⟨⟨Z980,(R Z5438 u96 96),Z980,Z980⟩,⟨(R u107 Z2241 107),Z7073,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3341,Z4847⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4997 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1379,Z5822,Z1379,Z1379⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7736 u28 28) u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3764⟩,⟨⟨Z481,(R Z5138 u84 84),Z481,Z481⟩,⟨(R u65 Z1703 65),Z6748,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 (R u117 Z2853 117) 120),(R (R Z4094 u14 14) u78 78)⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u96 96),(R Z5335 u90 90),(R (R (R Z808 u72 72) u78 78) u96 96),(R (R (R Z808 u72 72) u78 78) u96 96)⟩,⟨Z1931,Z6856,Z1931,Z1931⟩,Z3071,Z4668⟩,⟨⟨Z1070,Z5531,Z1070,Z1070⟩,⟨(R u108 Z2288 108),(R Z7126 u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3498,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5029 u14 14) u78 78),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1447,(R Z6010 u104 104),Z1447,Z1447⟩,⟨Z2596,(R (R Z7825 u104 104) u116 116),Z2596,Z2596⟩,Z3835⟩,⟨⟨(R u107 Z538 107),(R (R Z5195 u90 90) u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1754,Z6773,Z1754,Z1754⟩,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z4172 u84 84)⟩,⟨⟨Z859,(R Z5362 u90 90),Z859,Z859⟩,⟨Z2083,(R Z6891 u28 28),Z2083,Z2083⟩,(R u126 Z3205 126),(R (R Z4743 u14 14) u78 78)⟩,⟨⟨Z1119,(R Z5592 u96 96),Z1119,Z1119⟩,⟨(R Z2345 u125 125),(R Z7248 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3566,(R (R Z4936 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5060 u84 84) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1535 126),(R Z6538 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2659,Z3876⟩,⟨⟨(R u108 Z591 108),(R Z5235 u96 96),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u107 Z1799 107),Z6799,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u121 Z2953 121),Z4340⟩,⟨⟨Z917,(R Z5402 u90 90),Z917,Z917⟩,⟨(R Z2159 u44 44),Z7040,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3259 u125 125),(R Z4793 u90 90)⟩,⟨⟨Z1182,Z5661,Z1182,Z1182⟩,⟨Z2401,(R Z7446 u28 28),Z2401,Z2401⟩,Z3615,(R (R Z4955 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4981 u14 14) u78 78) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1341,Z5732,Z1341,Z1341⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z7578 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3737⟩,⟨⟨(R u65 Z422 65),(R Z5114 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6726 u104 104),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u117 Z2764 117),(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z5317 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1897 u5 5) u39 39) u53 53),(R Z6837 u116 116),(R (R (R Z1897 u5 5) u39 39) u53 53),(R (R (R Z1897 u5 5) u39 39) u53 53)⟩,(R u57 Z3031 57),Z4474⟩,⟨⟨Z989,Z5462,Z989,Z989⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z7077 u104 104),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3424,Z4858⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5004 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,Z5862,Z1389,Z1389⟩,⟨Z2560,(R (R Z7743 u28 28) u104 104),Z2560,Z2560⟩,Z3782⟩,⟨⟨(R Z490 u90 90),(R Z5151 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1714,Z6756,Z1714,Z1714⟩,(R u120 Z2857 120),(R (R Z4114 u14 14) u78 78)⟩,⟨⟨(R u1 Z817 1),(R (R Z5341 u90 90) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6862,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),Z4704⟩,⟨⟨Z1082,Z5540,Z1082,Z1082⟩,⟨Z2310,Z7145,Z2310,Z2310⟩,Z3509,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5035 u14 14) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1476,Z6110,Z1476,Z1476⟩,(R (R Z2612 u116 116) u118 118),Z3858⟩,⟨⟨Z548,(R Z5200 u90 90),Z548,Z548⟩,⟨Z1758,(R Z6783 u28 28),Z1758,Z1758⟩,(R u57 Z2940 57),Z4232⟩,⟨⟨Z877,(R Z5367 u90 90),Z877,Z877⟩,⟨(R u121 Z2117 121),(R Z6896 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3211,(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R Z1127 u118 118),(R Z5602 u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u62 Z2351 62),Z7294,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3572,(R (R (R Z4940 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R Z5072 u84 84),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1557,(R (R Z6562 u28 28) u116 116),Z1557,Z1557⟩,Z2665,Z3880⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),(R Z5246 u96 96),(R (R (R Z620 u5 5) u14 14) u15 15),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨Z1819,(R Z6808 u28 28),Z1819,Z1819⟩,(R u121 Z2961 121),Z4376⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5411 u90 90),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u108 Z2173 108),Z7046,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u126 (R u120 Z3292 120) 126),Z4801⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u96 96),Z5667,(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨(R u107 Z2428 107),(R (R Z7451 u28 28) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3620,(R (R Z4960 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4967 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u57 Z1248 57),Z5686,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2435,(R Z7469 u104 104),Z2435,Z2435⟩,Z3649⟩,⟨⟨(R u8 (R u7 Z340 7) 8),(R (R Z5083 u84 84) u90 90),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1591,(R Z6646 u116 116),Z1591,Z1591⟩,Z2675,Z3886⟩,⟨⟨Z644,Z5266,Z644,Z644⟩,⟨Z1828,Z6815,Z1828,Z1828⟩,(R u62 (R u57 Z2970 57) 62),Z4400⟩,⟨⟨(R Z968 u84 84),Z5424,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7055,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3319,Z4825⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4989 u14 14) u78 78) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1369,Z5762,Z1369,Z1369⟩,⟨(R u57 Z2509 57),Z7598,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3756⟩,⟨⟨Z436,(R (R Z5126 u84 84) u96 96),Z436,Z436⟩,⟨(R u65 Z1689 65),Z6737,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2789 62),(R (R (R Z4072 u14 14) u78 78) u96 96)⟩,⟨⟨Z758,(R Z5326 u90 90),Z758,Z758⟩,⟨(R u117 Z1905 117),(R (R Z6843 u28 28) u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z3048 121),Z4492⟩,⟨⟨(R (R (R Z1046 u5 5) u23 23) u53 53),Z5508,(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z7087,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3433,(R (R (R Z4907 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5011 u14 14) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1430,Z5970,Z1430,Z1430⟩,⟨Z2576,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2576,Z2576⟩,Z3800⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z5178 u84 84),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨Z1735,(R Z6762 u116 116),Z1735,Z1735⟩,(R u117 Z2864 117),(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5350 u90 90) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2016 71),(R (R Z6876 u104 104) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z3181 62),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨⟨Z1105,Z5565,Z1105,Z1105⟩,⟨Z2323,Z7173,Z2323,Z2323⟩,Z3521,(R (R Z4926 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5042 u14 14) u78 78),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1487,(R Z6310 u28 28),Z1487,Z1487⟩,Z2634,Z3863⟩,⟨⟨(R u108 Z581 108),Z5210,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1763,Z6790,Z1763,Z1763⟩,(R u57 Z2945 57),(R Z4284 u90 90)⟩,⟨⟨Z897,(R Z5376 u90 90),Z897,Z897⟩,⟨(R u121 Z2126 121),Z6948,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3235 u64 64),(R Z4757 u84 84)⟩,⟨⟨(R u71 Z1165 71),(R Z5637 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2365 62),Z7329,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3591,(R (R (R Z4946 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4972 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1279 121),Z5693,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2440 107),(R Z7491 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3707⟩,⟨⟨(R u8 (R u7 Z344 7) 8),(R (R Z5089 u84 84) u96 96),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1597,Z6715,Z1597,Z1597⟩,Z2682,Z3984⟩,⟨⟨(R Z650 u78 78),Z5291,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1837,(R Z6819 u28 28),Z1837,Z1837⟩,(R u126 (R u121 Z2996 121) 126),(R Z4422 u96 96)⟩,⟨⟨Z974,(R Z5431 u96 96),Z974,Z974⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7069,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3333,Z4841⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4994 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1375,Z5778,Z1375,Z1375⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7688 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3760⟩,⟨⟨Z460,(R Z5133 u84 84),Z460,Z460⟩,⟨(R u65 Z1698 65),(R Z6743 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2825,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨Z791,(R Z5332 u90 90),Z791,Z791⟩,⟨Z1924,Z6850,Z1924,Z1924⟩,(R u121 (R u107 Z3058 107) 121),Z4512⟩,⟨⟨(R u117 Z1058 117),Z5521,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u108 Z2282 108),Z7098,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3445,(R (R (R Z4911 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R Z5016 u14 14) u78 78),(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5990 u28 28),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2584,(R Z7798 u104 104),Z2584,Z2584⟩,Z3825⟩,⟨⟨(R u107 Z529 107),(R Z5186 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1746,Z6767,Z1746,Z1746⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z4152 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5355 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2023 71),Z6887,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3200 126),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨Z1113,Z5580,Z1113,Z1113⟩,⟨Z2339,(R Z7197 u104 104),Z2339,Z2339⟩,Z3534,(R (R Z4931 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R Z5050 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1497 u125 125),(R Z6382 u104 104),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2655,Z3873⟩,⟨⟨Z586,Z5224,Z586,Z586⟩,⟨(R (R Z1788 u3 3) u39 39),Z6795,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u121 Z2949 121),(R Z4308 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5390 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2143,(R Z6994 u28 28),Z2143,Z2143⟩,Z3255,Z4783⟩,⟨⟨(R u71 Z1172 71),(R Z5652 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2386 126),(R Z7434 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3608,(R (R Z4952 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4978 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5711,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2458,Z7569,Z2458,Z2458⟩,Z3713⟩,⟨⟨(R u1 Z398 1),(R (R Z5102 u84 84) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1602 u96 96),Z6720,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u117 Z2757 117),(R (R (R Z4052 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z740 71),Z5312,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6826,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u57 Z3020 57),(R Z4452 u96 96)⟩,⟨⟨Z982,(R Z5441 u96 96),Z982,Z982⟩,⟨(R u108 (R u107 Z2269 107) 108),Z7074,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3351,Z4848⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5000 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1381,Z5831,Z1381,Z1381⟩,⟨(R u121 Z2548 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5142 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1704 65),Z6752,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u120 (R u117 Z2854 117) 120),(R (R Z4096 u14 14) u78 78)⟩,⟨⟨(R (R Z809 u72 72) u96 96),(R Z5338 u90 90),(R (R Z809 u72 72) u96 96),(R (R Z809 u72 72) u96 96)⟩,⟨Z1937,Z6857,Z1937,Z1937⟩,(R (R Z3092 u44 44) u64 64),Z4676⟩,⟨⟨Z1076,Z5532,Z1076,Z1076⟩,⟨(R u108 Z2294 108),(R Z7128 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,Z3503,(R (R (R Z4916 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5030 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1461,(R Z6022 u116 116),Z1461,Z1461⟩,(R (R Z2607 u116 116) u118 118),Z3837⟩,⟨⟨Z540,(R Z5196 u90 90),Z540,Z540⟩,⟨Z1755,(R Z6774 u104 104),Z1755,Z1755⟩,(R u57 Z2933 57),(R Z4184 u84 84)⟩,⟨⟨Z864,(R Z5363 u90 90),Z864,Z864⟩,⟨(R u57 Z2089 57),Z6893,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3206 126),(R (R Z4744 u14 14) u78 78)⟩,⟨⟨(R Z1124 u118 118),(R Z5593 u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2346 u125 125),Z7275,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3568,(R (R (R Z4937 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5063 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z6542 u28 28),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,(R Z2660 u116 116),Z3877⟩,⟨⟨(R u108 Z592 108),(R Z5237 u96 96),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u107 Z1805 107),(R Z6804 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 Z2955 121),Z4352⟩,⟨⟨Z926,(R Z5403 u90 90),Z926,Z926⟩,⟨(R Z2160 u44 44),Z7041,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R Z3260 u125 125),(R Z4797 u90 90)⟩,⟨⟨Z1193,Z5662,Z1193,Z1193⟩,⟨Z2404,(R Z7447 u28 28),Z2404,Z2404⟩,Z3616,(R (R Z4956 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4983 u14 14) u78 78) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1358,Z5741,Z1358,Z1358⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7586 u116 116),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3739⟩,⟨⟨(R u65 Z424 65),(R (R Z5117 u84 84) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6729 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4062 u14 14) u78 78)⟩,⟨⟨(R u71 Z748 71),(R Z5320 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1899,(R Z6839 u28 28),Z1899,Z1899⟩,(R u57 Z3033 57),Z4476⟩,⟨⟨(R Z992 u28 28),Z5472,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z7079,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3425,Z4867⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5005 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,Z5868,Z1390,Z1390⟩,⟨Z2566,(R Z7745 u28 28),Z2566,Z2566⟩,Z3783⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5155 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1723,Z6757,Z1723,Z1723⟩,(R u120 Z2859 120),(R (R Z4116 u14 14) u78 78)⟩,⟨⟨(R u1 Z821 1),(R (R Z5342 u90 90) u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6864 u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R Z3119 u116 116),Z4708⟩,⟨⟨Z1088,Z5544,Z1088,Z1088⟩,⟨Z2316,(R Z7150 u116 116),Z2316,Z2316⟩,Z3512,(R (R Z4922 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5036 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1478,Z6115,Z1478,Z1478⟩,Z2613,Z3859⟩,⟨⟨Z551,(R Z5206 u90 90),Z551,Z551⟩,⟨Z1759,Z6784,Z1759,Z1759⟩,(R u57 Z2941 57),Z4236⟩,⟨⟨Z879,(R Z5368 u90 90),Z879,Z879⟩,⟨(R u121 Z2119 121),(R Z6899 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3231,(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R Z1128 u118 118),(R Z5606 u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u62 Z2354 62),(R Z7297 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3574,(R (R (R Z4941 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),(R (R Z5073 u84 84) u90 90),(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1560,(R (R Z6563 u28 28) u116 116),Z1560,Z1560⟩,Z2668,Z3881⟩,⟨⟨(R (R (R Z621 u5 5) u14 14) u15 15),Z5253,(R (R (R Z621 u5 5) u14 14) u15 15),(R (R (R Z621 u5 5) u14 14) u15 15)⟩,⟨Z1821,Z6809,Z1821,Z1821⟩,(R u121 Z2962 121),Z4378⟩,⟨⟨Z961,(R Z5417 u90 90),Z961,Z961⟩,⟨(R u108 Z2177 108),(R Z7048 u104 104),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u126 Z3293 126),Z4812⟩,⟨⟨Z1235,Z5670,Z1235,Z1235⟩,⟨Z2429,(R Z7452 u28 28),Z2429,Z2429⟩,Z3633,(R (R Z4961 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4968 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1274 121),Z5687,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2437,(R Z7472 u116 116),Z2437,Z2437⟩,Z3651⟩,⟨⟨(R u8 (R u7 Z341 7) 8),(R (R Z5086 u84 84) u90 90),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1592,(R (R Z6682 u104 104) u116 116),Z1592,Z1592⟩,Z2676,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R Z646 u78 78),Z5267,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1830,(R Z6816 u116 116),Z1830,Z1830⟩,(R u62 (R u57 Z2971 57) 62),Z4404⟩,⟨⟨Z969,Z5426,Z969,Z969⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7059,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3321,(R Z4828 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4990 u14 14) u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1370,Z5767,Z1370,Z1370⟩,⟨(R u57 Z2521 57),Z7599,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3757⟩,⟨⟨Z440,(R Z5127 u84 84),Z440,Z440⟩,⟨(R u65 Z1692 65),(R Z6738 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 Z2790 62),(R (R Z4074 u14 14) u78 78)⟩,⟨⟨(R u8 Z775 8),(R (R Z5327 u90 90) u96 96),(R u8 Z775 8),(R u8 Z775 8)⟩,⟨(R u117 Z1911 117),(R Z6845 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z3055 121),Z4496⟩,⟨⟨Z1051,(R Z5514 u96 96),Z1051,Z1051⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z7093 u116 116),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3437,(R (R (R (R Z4908 u14 14) u78 78) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5013 u14 14) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5974,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2579,(R (R Z7766 u28 28) u116 116),Z2579,Z2579⟩,Z3813⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R Z5181 u84 84),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1741,Z6764,Z1741,Z1741⟩,(R u117 Z2865 117),(R Z4136 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5351 u90 90) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),Z6884,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 Z3182 62),(R (R Z4736 u14 14) u78 78)⟩,⟨⟨Z1107,Z5566,Z1107,Z1107⟩,⟨Z2330,Z7189,Z2330,Z2330⟩,Z3522,(R (R Z4927 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5045 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1490,(R Z6330 u104 104),Z1490,Z1490⟩,Z2635,Z3864⟩,⟨⟨(R u108 Z582 108),Z5216,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1764,(R Z6791 u116 116),Z1764,Z1764⟩,(R u57 Z2946 57),(R Z4288 u90 90)⟩,⟨⟨Z909,(R Z5377 u90 90),Z909,Z909⟩,⟨(R u121 Z2128 121),(R Z6957 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3242,(R Z4763 u84 84)⟩,⟨⟨(R u71 Z1167 71),(R Z5642 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2377 126),(R Z7354 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3593,(R (R (R Z4947 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4973 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1280 121),Z5696,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2446 107),(R Z7499 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3708⟩,⟨⟨Z387,(R Z5096 u84 84),Z387,Z387⟩,⟨Z1598,Z6717,Z1598,Z1598⟩,Z2686,Z3996⟩,⟨⟨(R u71 Z733 71),Z5292,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1848,Z6821,Z1848,Z1848⟩,(R u126 (R u121 Z2997 121) 126),(R Z4440 u96 96)⟩,⟨⟨Z976,(R Z5436 u96 96),Z976,Z976⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7070,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3337,Z4843⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4995 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1376,Z5788,Z1376,Z1376⟩,⟨(R u121 Z2541 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3762⟩,⟨⟨(R Z462 u14 14),(R Z5136 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1700 65),Z6745,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R (R Z2848 u23 23) u39 39) u53 53) u56 56),(R (R Z4084 u14 14) u78 78)⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u96 96),(R Z5333 u90 90),(R (R (R Z805 u72 72) u78 78) u96 96),(R (R (R Z805 u72 72) u78 78) u96 96)⟩,⟨Z1925,(R Z6851 u104 104),Z1925,Z1925⟩,(R u121 Z3059 121),Z4644⟩,⟨⟨(R u117 Z1062 117),Z5526,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u108 Z2285 108),Z7104,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3446,(R (R (R Z4913 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5019 u14 14) u78 78),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5998,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2585,(R Z7801 u116 116),Z2585,Z2585⟩,Z3830⟩,⟨⟨(R u107 Z532 107),(R Z5192 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1750,Z6770,Z1750,Z1750⟩,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z4160 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5357 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2024 u104 104),Z6889,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 Z3202 126),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨Z1114,Z5586,Z1114,Z1114⟩,⟨(R Z2342 u125 125),(R Z7200 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3563,(R (R Z4932 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5056 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1498 u125 125),(R Z6410 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2657,Z3874⟩,⟨⟨(R u108 Z588 108),Z5233,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),(R Z6796 u28 28),(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,(R u121 Z2951 121),(R Z4312 u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5391 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2154,(R (R Z6999 u28 28) u116 116),Z2154,Z2154⟩,Z3257,(R Z4788 u90 90)⟩,⟨⟨(R u71 Z1174 71),Z5653,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2388 126),(R Z7444 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3613,(R (R (R Z4953 u14 14) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4979 u14 14) u78 78) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1312 u28 28),Z5715,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2463,Z7572,Z2463,Z2463⟩,Z3715⟩,⟨⟨(R u65 Z418 65),(R Z5105 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1603 u96 96),(R Z6721 u28 28),(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u117 Z2758 117),(R (R Z4056 u14 14) u78 78)⟩,⟨⟨(R u71 Z742 71),(R Z5313 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,(R Z6829 u28 28),Z1871,Z1871⟩,(R u57 Z3022 57),(R Z4464 u96 96)⟩,⟨⟨Z983,(R Z5442 u96 96),Z983,Z983⟩,⟨(R u108 (R u107 Z2270 107) 108),Z7075,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3355,Z4853⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5001 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1384,Z5837,Z1384,Z1384⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7741 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3778⟩,⟨⟨(R Z488 u78 78),(R Z5146 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1706,(R Z6754 u28 28),Z1706,Z1706⟩,(R u120 (R u117 Z2855 117) 120),(R (R Z4100 u14 14) u78 78)⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u96 96),(R Z5339 u90 90),(R (R (R Z810 u72 72) u78 78) u96 96),(R (R (R Z810 u72 72) u78 78) u96 96)⟩,⟨Z1943,(R Z6858 u104 104),Z1943,Z1943⟩,(R (R Z3093 u28 28) u64 64),Z4688⟩,⟨⟨Z1077,Z5534,Z1077,Z1077⟩,⟨Z2295,(R Z7130 u28 28),Z2295,Z2295⟩,Z3505,(R (R (R Z4919 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z5031 u14 14) u78 78),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1469 u30 30),(R Z6062 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2608 u116 116) u118 118),Z3840⟩,⟨⟨Z546,(R Z5197 u90 90),Z546,Z546⟩,⟨Z1756,Z6776,Z1756,Z1756⟩,(R u57 Z2938 57),(R Z4188 u84 84)⟩,⟨⟨Z873,(R Z5365 u90 90),Z873,Z873⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6894,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3209 126),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R Z1125 u118 118),(R Z5597 u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2347 u125 125),(R (R Z7285 u104 104) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3569,(R (R (R Z4938 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5066 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1553,(R (R Z6550 u28 28) u104 104),Z1553,Z1553⟩,(R Z2661 u116 116),Z3878⟩,⟨⟨Z593,(R Z5239 u96 96),Z593,Z593⟩,⟨Z1814,Z6806,Z1814,Z1814⟩,(R u121 Z2956 121),Z4364⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5406 u90 90),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨Z2161,(R Z7043 u28 28),Z2161,Z2161⟩,(R Z3261 u125 125),Z4799⟩,⟨⟨(R u8 Z1199 8),Z5664,(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R Z7448 u28 28) u104 104),(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,Z3618,(R (R Z4958 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z4984 u14 14) u78 78) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1360,Z5742,Z1360,Z1360⟩,⟨(R u108 Z2493 108),(R Z7588 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3752⟩,⟨⟨(R u65 Z428 65),(R (R Z5120 u84 84) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6732,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4064 u14 14) u78 78)⟩,⟨⟨(R u71 Z749 71),(R Z5321 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u117 Z1900 117),(R Z6840 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z3045 121),Z4482⟩,⟨⟨(R Z996 u28 28),Z5493,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z7080 u116 116),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3427,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z87,(R (R Z5006 u14 14) u78 78),Z87,Z87⟩,⟨Z1391,Z5954,Z1391,Z1391⟩,⟨Z2567,(R (R Z7746 u28 28) u116 116),Z2567,Z2567⟩,Z3787⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5156 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1724,Z6758,Z1724,Z1724⟩,(R u120 Z2860 120),(R (R Z4118 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R Z5344 u90 90) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6867 u116 116),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u62 (R u57 Z3125 57) 62),Z4732⟩,⟨⟨(R Z1102 u30 30),Z5545,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2318,(R Z7153 u104 104),Z2318,Z2318⟩,Z3515,(R (R Z4923 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5037 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1479,(R Z6130 u28 28),Z1479,Z1479⟩,Z2619,Z3860⟩,⟨⟨Z557,(R Z5207 u90 90),Z557,Z557⟩,⟨Z1760,Z6785,Z1760,Z1760⟩,(R u57 Z2942 57),(R Z4260 u90 90)⟩,⟨⟨Z882,(R Z5372 u90 90),Z882,Z882⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6900,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R Z3232 u64 64),(R Z4753 u84 84)⟩,⟨⟨(R u71 Z1158 71),(R Z5609 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2356 62),Z7304,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3575,(R (R (R Z4942 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1566,(R Z6610 u104 104),Z1566,Z1566⟩,Z2669,Z3882⟩,⟨⟨(R (R Z625 u5 5) u15 15),Z5257,(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1822,Z6810,Z1822,Z1822⟩,(R u121 Z2963 121),Z4384⟩,⟨⟨(R Z964 u84 84),Z5419,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2187,Z7050,Z2187,Z2187⟩,(R u126 (R u120 Z3301 120) 126),(R Z4813 u96 96)⟩,⟨⟨(R u57 Z1239 57),Z5671,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2430,Z7461,Z2430,Z2430⟩,Z3644,(R (R Z4964 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23226 ok23226)
