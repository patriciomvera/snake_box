import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s37341 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408215) (lf 1071978769453793374) (lf 90117)) (node (lf 55528894308389) (lf 139646432870440) (lf 55528894308389) (lf 55528894308389)) (node (lf 12101460473106039095364) (lf 963875879145439290) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040911015) (lf 7969759128750899150860) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 85771235573788) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 981879282806980652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298454544) (lf 7896125303430559924288) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203773452495) (lf 1071957876316946452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5704491029) (lf 105562176553024) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957927) (lf 4832313396) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288969) (lf 9150593979034708475980) (lf 6510288969) (lf 6510288969)) (node (lf 2007277) (lf 972859988790345750) (lf 2007277) (lf 2007277))) (node (node (lf 990879889489084564) (lf 918820090991296540) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362477601) (lf 1080987063388209204) (lf 4362477601) (lf 4362477601)) (node (lf 140202699612319) (lf 1103489671851704356) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162407) (lf 891802891542118436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3514795) (lf 1071975465952673872) (lf 1204359)) (node (lf 30239724216359) (lf 125351036928040) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 136347495497786) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355549855972) (lf 7231799298206673846292) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 647199) (lf 136348770959400) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 94562832302124) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522401300) (lf 8855401031261475225664) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 811091) (lf 999880487445594132) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 1080990363466727526) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 1008911876090232884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558295504352788506) (lf 1117015860944044116) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140203706269886) (lf 7305793443383040573466) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805829783) (lf 85767544700956) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 963870381587251254) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457250336) (lf 16443179088) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244337) (lf 7305793449980110340134) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732508196) (lf 1008918473160097832) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1062970472097464516) (lf 139646433132602) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130857051963562) (lf 6125057704176870785044) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 7600842271574581133446) (lf 9328820276) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494649641645491191824) (lf 1144008871808401452) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311441649815) (lf 1035940071326974024) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007269) (lf 7305649325995941199894) (lf 2007269) (lf 2007269))) (node (node (lf 1261056276323024916) (lf 774704901707366428) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 483357) (lf 112155823800372) (lf 483357) (lf 483357)) (node (lf 14832853197) (lf 8486511200076538052698) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 7305793446681575456800) (lf 3293449) (lf 3293449))) (node (node (lf 87046201075363972919820304) (lf 8486466129995403804700) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311429) (lf 1116992771199664182) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876195) (lf 6272559594774731063308) (lf 1876195) (lf 1876195)) (node (lf 3195205) (lf 7231979457584931782704) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598033) (lf 3506553) (lf 598033) (lf 598033)) (node (lf 3288702989) (lf 1008926169741606952) (lf 3288702989) (lf 3288702989)) (node (lf 7449862223) (lf 1144039658134208570) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143398363182) (lf 7969741118750436147220) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1204243) (lf 1080963975187660854) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 9150611975841031946284) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 1035947767908483144) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783975) (lf 882806692101259286) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143888236565) (lf 1008892084880834588) (lf 18143888236565) (lf 18143888236565)) (node (lf 96114251522628260181950494) (lf 139646433132596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105784551419033653416149022) (lf 1103463281961631756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277079) (lf 7969741127546529169444) (lf 3277079) (lf 3277079))) (node (node (lf 2885984291) (lf 1080958476085461032) (lf 2885984291) (lf 2885984291)) (node (lf 127008023109831) (lf 8412679167994082541622) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676901) (lf 7231799293808627335180) (lf 15906676901) (lf 15906676901)) (node (lf 3391821) (lf 909834889216999492) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 972881979022901310) (lf 155659)) (node (lf 88255274378863047984037892) (lf 963870381587218472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175256455500821782538) (lf 1035933474257109050) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 131407143526599) (lf 909828289194442764) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112710479126669) (lf 3489988619) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 1080958476085526572) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 9371864829330008408128) (lf 6107619411) (lf 6107619411)) (node (lf 62129856716849) (lf 7305793440084505690132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 85771907383428) (lf 117656804573256) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802505339063) (lf 119852807700532) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354476007638) (lf 9372026965513663807564) (lf 136354476007638) (lf 136354476007638)) (node (lf 2089087) (lf 828750302701420570) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 1008892084880883740) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 1080989262411497524) (lf 106115288670369) (lf 106115288670369)) (node (lf 8265145767599913156766) (lf 134702523793446) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3309863) (lf 828755801064947750) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 10847144907794660253730) (lf 139646432919592) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1495239061920104516) (lf 981896874993221690) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16644964580) (lf 6051225691885624573972) (lf 16644964580) (lf 16644964580))) (node (node (lf 1302673) (lf 94567328596012) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 1026915279751823404) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 8855419045659984740416) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 7305604289999667413014) (lf 2023669) (lf 2023669))) (node (node (lf 963870385950048390) (lf 85765799608348) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 1116998268757737524) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439179) (lf 1080990361923141716) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 7969732118148251156512) (lf 3195139) (lf 3195139))) (node (node (lf 12819095707) (lf 1035913683047874588) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1116992771199549494) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 1103490773510832196) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506485) (lf 7969885243834116915238) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 10994520702001000833034) (lf 1144026463994478632) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8707854107422429315212) (lf 1080981565829988410) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941677) (lf 7231862348601457147924) (lf 1941677) (lf 1941677))) (node (node (lf 3288473613) (lf 125353654517812) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 9150503889449974857772) (lf 132503030849709) (lf 132503030849709)) (node (lf 118211661586583) (lf 119852807913544) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 828753600967917590) (lf 8121147479) (lf 8121147479))) (node (node (lf 85231410240267290920763402) (lf 774704903452196892) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 434221) (lf 1026932871938015284) (lf 434221) (lf 434221)) (node (lf 14832738461) (lf 9371981937213971415130) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 891800692518862880) (lf 3244301) (lf 3244301))) (node (node (lf 106113677893777) (lf 9150611967044938924060) (lf 106113677893777) (lf 106113677893777)) (node (lf 125357547602052) (lf 8265060179407863906358) (lf 125357547602052) (lf 125357547602052)) (node (lf 1859779) (lf 7231790286609372577804) (lf 1859779) (lf 1859779)) (node (lf 3211591) (lf 7969876242132420296752) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1117015860944044072) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1144050653250650170) (lf 14966972615) (lf 14966972615)) (node (lf 16175194343) (lf 828759098391920660) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 112155286781963) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 100060390408244) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 1035951066443415624) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 999900282413105174) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214830101) (lf 1116978477548339228) (lf 2214830101) (lf 2214830101)) (node (lf 140200686117039) (lf 1035945568885194804) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195735) (lf 134699570298892) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162395) (lf 7010555471708161441828) (lf 3162395) (lf 3162395))) (node (node (lf 11476967587) (lf 3892740136) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865442438) (lf 8265123229802647207990) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 61029808365639) (lf 7969669056758351577100) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211601) (lf 1071964475802632260) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3277151) (lf 7969903274725300846660) (lf 548883)) (node (lf 125355869642914) (lf 1144014369366392872) (lf 125355869642914) (lf 125355869642914)) (node (lf 13758980291) (lf 112155286896698) (lf 13758980291) (lf 13758980291)) (node (lf 131407143297191) (lf 7969876222341210996748) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552966797) (lf 3892641803) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 819749695013699628) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1026926274868314176) (lf 14698569923) (lf 14698569923)) (node (lf 16175194349) (lf 8191237155624174780436) (lf 16175194349) (lf 16175194349))) (node (node (lf 10470203524) (lf 131950455947336) (lf 10470203524) (lf 10470203524)) (node (lf 105015642841255) (lf 131948912001076) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354476007638) (lf 1117010363385823316) (lf 136354476007638) (lf 136354476007638)) (node (lf 1720444884563509310) (lf 7969732114849716273178) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375612447) (lf 1116978477548388380) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 1117019159478976564) (lf 106115624206496) (lf 106115624206496)) (node (lf 9371950412022486253726) (lf 1103489672254357546) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3195179) (lf 855785095410728998) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 112155286896680) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920055308) (lf 1117004865827602490) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040878283) (lf 7969687075554907602964) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433739) (lf 3892740107) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 1144008871808286764) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 9150593972437638709312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023651) (lf 7010483406417541988374) (lf 2023651) (lf 2023651))) (node (node (lf 188437) (lf 981870486713860124) (lf 188437) (lf 188437)) (node (lf 16644513974) (lf 117653516124212) (lf 16644513974) (lf 16644513974)) (node (lf 122610245001371) (lf 9150566962934502342742) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 828759099197227040) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 8265060165114212745244) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 7896071254737473241142) (lf 1613893) (lf 1613893)) (node (lf 123709958095008) (lf 1103500669249847366) (lf 123709958095008) (lf 123709958095008)) (node (lf 3424567) (lf 972878685991010346) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (node (lf 11745452195) (lf 126450682986536) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 1026940568519524410) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 8191093040436098662420) (lf 15906676941) (lf 15906676941))) (node (node (lf 663569) (lf 136347495333899) (lf 663569) (lf 663569)) (node (lf 132503030833297) (lf 1080958476085788716) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804116066455) (lf 136347495596104) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800631) (lf 7969741119849947774998) (lf 8523800631) (lf 8523800631))) (node (node (lf 120407194837147) (lf 819740897712701468) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 1144026463994478644) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 9371972933313251541088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162383) (lf 972865486348484640) (lf 3162383) (lf 3162383))) (node (node (lf 864779649745649808) (lf 94561892663336) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630151028807) (lf 1008906378532257846) (lf 56630151028807) (lf 56630151028807)) (node (lf 195719848542276) (lf 7969660049559096819724) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342663) (lf 999895880608383024) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155211) (lf 3441023) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 1144050653250650152) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192783) (lf 981890277923422272) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 792714903646765076) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 119852807700491) (lf 10403111059) (lf 10403111059)) (node (lf 1387137825643986964) (lf 981884780365135924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120901719) (lf 1080990361923141704) (lf 8120901719) (lf 8120901719)) (node (lf 206716307161176) (lf 7453367393773962166294) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 121506840682651) (lf 819740899725983772) (lf 121506840682651) (lf 121506840682651)) (node (lf 864796144030826654) (lf 1008926169741606964) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202833862871) (lf 1103469879702585366) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293467) (lf 882806693040783396) (lf 3293467) (lf 3293467))) (node (node (lf 12013854883) (lf 5637570600) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 9150593966940080570422) (lf 4899528773) (lf 4899528773)) (node (lf 13208400242012121219110) (lf 7969687071156861091852) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342673) (lf 999907981276201030) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 8781623064364780814404) (lf 1138821)) (node (lf 125355869642884) (lf 5637619752) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698537163) (lf 123151745351738) (lf 14698537163) (lf 14698537163)) (node (lf 16711999717) (lf 6124994653782087483412) (lf 16711999717) (lf 16711999717))) (node (node (lf 7527046286980976582794) (lf 125353654517800) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 8412535047308448284716) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 1144019866924777536) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990128) (lf 8191246162823429537812) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5838725143) (lf 123154362794068) (lf 5838725143) (lf 5838725143)) (node (lf 135802505322647) (lf 918839882200645684) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 1117012562409111636) (lf 52232909840411) (lf 52232909840411)) (node (lf 140203773386943) (lf 891813891624452122) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228112407) (lf 864776895999770652) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 1144050653250650164) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 1103500667773452336) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 101166210482214) (lf 3391789) (lf 3391789)))) (node (node (node (lf 172037) (lf 3244399) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 126450682888232) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793849485) (lf 123151745450042) (lf 121509793849485) (lf 121509793849485)) (node (lf 130857723248842) (lf 7305631310497920057364) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695879) (lf 4832264203) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 918828887084433452) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881991) (lf 112155823800392) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 6125057705276382412822) (lf 1859763) (lf 1859763))) (node (node (lf 270357) (lf 1116978477548240924) (lf 270357) (lf 270357)) (node (lf 34638576050203) (lf 126450682888244) (lf 34638576050203) (lf 34638576050203)) (node (lf 999920078253801626) (lf 8486529212276024311894) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3383707) (lf 891813892027105312) (lf 3383707) (lf 3383707))) (node (node (lf 6509830173) (lf 1035913683047972892) (lf 6509830173) (lf 6509830173)) (node (lf 55531042054213) (lf 100061195862070) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 855785096081817648) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2751602693) (lf 3408249) (lf 2751602693) (lf 2751602693)) (node (lf 26941055131661) (lf 1008923970718318632) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1026943867054456890) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 7231871355800711905300) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10805715085) (lf 100059450884107) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 8486484153190006341676) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076770979996205891734) (lf 1080981565829988424) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114800375) (lf 828759098526138390) (lf 17114800375) (lf 17114800375))) (node (node (lf 981871590655615114) (lf 918820090991247388) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823216705591) (lf 125351037141044) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 9372026976508780085344) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293455) (lf 828753601907441700) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880453079184) (lf 94563637493800) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027736546106405347394) (lf 1116992771199762486) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 195719848296484) (lf 6124994649384040972300) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162443) (lf 104465953325118) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155085) (lf 9060286475) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 94562832252972) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 1080969471201968192) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911055) (lf 891813891221798932) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 136348502523962) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1080963973643681844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865737) (lf 1035940071327039564) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130777) (lf 891795194960723990) (lf 16712130777) (lf 16712130777))) (node (node (lf 121506840682645) (lf 9150404801462079504412) (lf 121506840682645) (lf 121506840682645)) (node (lf 9371810785588483047582) (lf 1117012562409111604) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610245099727) (lf 1103512760656707606) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195173) (lf 999900283352629284) (lf 3195173) (lf 3195173))) (node (node (lf 8338730055520019054755) (lf 125351036878888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 9372062982216054931510) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007367) (lf 7969714092754625363980) (lf 15504007367) (lf 15504007367)) (node (lf 3473749) (lf 122058139484240) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 7305793463174249873470) (lf 155653)) (node (lf 55528894341157) (lf 100059450884136) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 981890277923356730) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 828759097855049740) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017453136398098442) (lf 85767544340491) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062946280693858444) (lf 1008900880973856812) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 8043699256020504772672) (lf 1728595) (lf 1728595)) (node (lf 140203773452463) (lf 7231979442191768993812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704687637) (lf 1144019866924613643) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957911) (lf 112155286782004) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967257) (lf 8486529206778466173004) (lf 8120967257) (lf 8120967257)) (node (lf 2007261) (lf 8191327228716233981974) (lf 2007261) (lf 2007261))) (node (node (lf 990879889489084556) (lf 85767544586268) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691389105) (lf 1117015860944044084) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202699579599) (lf 1103490771363348516) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211559) (lf 7969885242734605287460) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 126450682773544) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921869) (lf 139646433034298) (lf 44535388921869) (lf 44535388921869)) (node (lf 16108011748) (lf 7305586274501646270484) (lf 16108011748) (lf 16108011748))) (node (node (lf 9961593105864873607178) (lf 94561490010123) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11745452199) (lf 918828887084318764) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 9371909865326282195008) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 8191327227616722354196) (lf 811059) (lf 811059))) (node (node (lf 118209782210711) (lf 774704900767809564) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 1026926274868150324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610379350227) (lf 1144037459110920276) (lf 122610379350227) (lf 122610379350227)) (node (lf 1148553160883421374) (lf 6125057710773940551712) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819112095) (lf 981870486714122268) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 1026920777309962294) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 134704671424600) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309873) (lf 882796791798988838) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1026932871938015272) (lf 1400875) (lf 1400875)) (node (lf 990904631520952460) (lf 1008923970718318650) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974509) (lf 6272631656766815633428) (lf 1974509) (lf 1974509))) (node (node (lf 1187857) (lf 117657073008692) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 918828887621337132) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804250415255) (lf 1117004865827602504) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 738672807629848598) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 7084324429206577840156) (lf 1269787) (lf 1269787)) (node (lf 532533) (lf 963882476215304244) (lf 532533) (lf 532533)) (node (lf 14832853149) (lf 9150593986731289870426) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 882793493264105504) (lf 3326217) (lf 3326217))) (node (node (lf 106113677910173) (lf 8412697168098940895260) (lf 106113677910173) (lf 106113677910173)) (node (lf 125358017388738) (lf 1144014369366540342) (lf 125358017388738) (lf 125358017388738)) (node (lf 15369789635) (lf 6493920523659648335884) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 855780691592855600) (lf 3227973) (lf 3227973)))) (node (node (node (lf 598057) (lf 3539321) (lf 598057) (lf 598057)) (node (lf 3020201997) (lf 1144034160575987752) (lf 3020201997) (lf 3020201997)) (node (lf 13893198023) (lf 1117019159478976570) (lf 13893198023) (lf 13893198023)) (node (lf 13503584177088541343790) (lf 8191102047635353419796) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 1543675923) (lf 105557411708939) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 9371972904725949218860) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 1080983764853276744) (lf 48934106603593) (lf 48934106603593)) (node (lf 17114783959) (lf 891813891356016662) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888236557) (lf 1026906483658752028) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 981902372551442484) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658228184424664121374) (lf 134702523580428) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326231) (lf 7010528450110397169700) (lf 3326231) (lf 3326231))) (node (node (lf 6644080675) (lf 1116987273641295912) (lf 6644080675) (lf 6644080675)) (node (lf 963883583311200390) (lf 8855401025763917086774) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369543845) (lf 7305586270103599759372) (lf 15369543845) (lf 15369543845)) (node (lf 3457357) (lf 107764488208452) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286731) (lf 3162463) (lf 8191327250706466537534) (lf 286731)) (node (lf 125905692565667) (lf 1008906378532012072) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500754599946) (lf 1080969471201902650) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 127008828350631) (lf 101164465651724) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552868493) (lf 9328558120) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 1116987273641361452) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 963875879145603136) (lf 14698602707) (lf 14698602707)) (node (lf 202317723713616) (lf 7453367392674450538516) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 10470203538) (lf 123154362794056) (lf 10470203538) (lf 10470203538)) (node (lf 101717107859607) (lf 123151745237044) (lf 101717107859607) (lf 101717107859607)) (node (lf 15034163414) (lf 1008923970718318676) (lf 15034163414) (lf 15034163414)) (node (lf 69826438225983) (lf 7969714100451206758426) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214846491) (lf 1026906483658801180) (lf 2214846491) (lf 2214846491)) (node (lf 869299194036617376) (lf 1117018059967332404) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9371954918371161194654) (lf 134701315129382) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3326247) (lf 828759099599880230) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3506533) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109426215) (lf 105558753935400) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12248998395249496195084) (lf 1008918473160097850) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040960203) (lf 6125012668180596998164) (lf 16040960203) (lf 16040960203))) (node (node (lf 1433745) (lf 1026915279751708683) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 1035922479140782124) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470487) (lf 9150566950839874437184) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007267) (lf 7969687076654419230742) (lf 2007267) (lf 2007267))) (node (node (lf 963870386419851398) (lf 85766739132444) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12886417590) (lf 1144019866924613684) (lf 12886417590) (lf 12886417590)) (node (lf 121510733439131) (lf 1144046255204073556) (lf 121510733439131) (lf 121510733439131)) (node (lf 3252619) (lf 6494001599448057430048) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 1116978477548503068) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 864791188845625398) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961569) (lf 134703328395332) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522869) (lf 972868784883367974) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 117653516222504) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1062970472097415308) (lf 1117010363385823290) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177957) (lf 7305649324896429572116) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 126450682724363) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607919) (lf 9371864818334892130348) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804653068487) (lf 123151745450056) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147447) (lf 7231871356900223533078) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590831888008332066826) (lf 8043555121041219354652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 434205) (lf 1035940071326974004) (lf 434205) (lf 434205)) (node (lf 1008927827197264028) (lf 9150666044325327929434) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3260685) (lf 7969885240535582031904) (lf 3260685) (lf 3260685))) (node (node (lf 123705863938193) (lf 9371972895929856196636) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026932878448541828) (lf 9150503894947532996662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859747) (lf 7305577262904345001996) (lf 1859747) (lf 1859747)) (node (lf 3227975) (lf 891809488611885104) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 1117018059967332392) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714439) (lf 918839882200711232) (lf 16040714439) (lf 16040714439)) (node (lf 17114734831) (lf 7010555462912068419604) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 112159514787898) (lf 10403094675) (lf 10403094675)) (node (lf 100067571941522) (lf 918834384642424884) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769431) (lf 1117015860944044104) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 7305766419586253045782) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214830093) (lf 1144000075715215388) (lf 2214830093) (lf 2214830093)) (node (lf 140200686117023) (lf 1080981565829988404) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195727) (lf 1103464382010146836) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 7305703376888051138596) (lf 3195163) (lf 3195163))) (node (node (lf 12013838499) (lf 105557411659816) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 8855419040162426601526) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 65428391780423) (lf 6051225687487578062860) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244369) (lf 909835988728627270) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3318163) (lf 972885277557784644) (lf 548899)) (node (lf 1026915284114751620) (lf 105557411708968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698520779) (lf 5637734458) (lf 14698520779) (lf 14698520779)) (node (lf 135805189808295) (lf 7969885229540465754124) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 6346382602072256233604) (lf 9060286504) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 819749695819005996) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1035933474257272896) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107185) (lf 7453376399873705295892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 139647037456456) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 136347495383092) (lf 105015642841239) (lf 105015642841239)) (node (lf 16644833497) (lf 1144031961552699476) (lf 16644833497) (lf 16644833497)) (node (lf 140204310388959) (lf 828753601236353050) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2080595991) (lf 1144000075715264540) (lf 2080595991) (lf 2080595991)) (node (lf 106115221553312) (lf 1144040757645852724) (lf 106115221553312) (lf 106115221553312)) (node (lf 1843297) (lf 1103490771766001706) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 882806693175001126) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 5637734440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 1144026463994478650) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040878251) (lf 6051252713483388846100) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695883) (lf 9328607284) (lf 1695883) (lf 1695883)) (node (lf 26941189365801) (lf 864785691287486508) (lf 26941189365801) (lf 26941189365801)) (node (lf 122610110882003) (lf 9371954901322555981888) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 7305631311597431685142) (lf 2023635) (lf 2023635))) (node (node (lf 270359) (lf 1008892084880736284) (lf 270359) (lf 270359)) (node (lf 136352328261814) (lf 119852807815220) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 8412724221582542372950) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 7969786161343779700768) (lf 3482023) (lf 3482023))) (node (node (lf 8191210140627843104918) (lf 9150503880653881835548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 55531042021443) (lf 8043645207327418089526) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709958062240) (lf 1103512763877933126) (lf 123709958062240) (lf 123709958062240)) (node (lf 3522871) (lf 7305793452179133595690) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 136347495596072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 1080983764853276730) (lf 6376005711) (lf 6376005711)) (node (lf 15906676909) (lf 6494001592850987663380) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 136348770959412) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607889) (lf 1116987273641623596) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571270) (lf 139646433132616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986798679) (lf 6494019608349008805910) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407060603027) (lf 85765799706652) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956091) (lf 117653516222516) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 9150621011627589025888) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211535) (lf 999887084515360800) (lf 3211535) (lf 3211535))) (node (node (lf 1008894837821505680) (lf 864785690750451752) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630687899719) (lf 1026920777310175286) (lf 56630687899719) (lf 56630687899719)) (node (lf 195719848542244) (lf 8191020978444014092300) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408201) (lf 8191327243009885143088) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1269899) (lf 3473791) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 819749693805723692) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 1008911876090298432) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735759) (lf 7969786154746709934100) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013723795) (lf 125351036928011) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1008906378532012084) (lf 1499191) (lf 1499191)) (node (lf 53332287332425) (lf 1144040757645852744) (lf 53332287332425) (lf 53332287332425)) (node (lf 25233924214) (lf 882787995705966614) (lf 25233924214) (lf 25233924214))) (node (node (lf 86322065875085) (lf 7896026204447548293148) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019871287656622) (lf 1026940568519524404) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025162911) (lf 134702523662358) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326235) (lf 891813892295540772) (lf 3326235) (lf 3326235))) (node (node (lf 15235080355) (lf 117653515960360) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 9371954895824997842998) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400238163494748198) (lf 6051252709085342334988) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375445) (lf 111063023091786) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 972886377069412422) (lf 1204357)) (node (lf 1368103) (lf 117653516009512) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 125351037042746) (lf 14698504387) (lf 14698504387)) (node (lf 16712081639) (lf 6493929535256949604372) (lf 16712081639) (lf 16712081639))) (node (node (lf 7527046286980775231620) (lf 126453166161960) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 8855256905078282829868) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522516036) (lf 8043744292016778559552) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 974947) (lf 8781541973183208931348) (lf 974947) (lf 974947))) (node (node (lf 5838921751) (lf 123151745449995) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 105558753935412) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224275530) (lf 1026943867054456916) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204243271902) (lf 101165405175834) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375596055) (lf 8412580074508629049372) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 864791188308705334) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 134702926594110) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 972878685722574886) (lf 3440941) (lf 3440941)))) (node (node (node (lf 303109) (lf 3260783) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 136347495497768) (lf 2751782949) (lf 2751782949)) (node (lf 130305886871693) (lf 126450682986554) (lf 130305886871693) (lf 130305886871693)) (node (lf 130857723248810) (lf 720657309608706068) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1433759) (lf 9328721972) (lf 1433759) (lf 1433759)) (node (lf 62126769446953) (lf 94563637723180) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804653084887) (lf 963882476215304264) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 6272631657866327261206) (lf 1728691) (lf 1728691))) (node (node (lf 5972959253) (lf 1144000075715117084) (lf 5972959253) (lf 5972959253)) (node (lf 532539) (lf 131948912115764) (lf 532539) (lf 532539)) (node (lf 990912328639266970) (lf 9371972927815693402198) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178761) (lf 101165807829024) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293661) (lf 1080949679992766492) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 981884780365283382) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 5903624713299868942348) (lf 6913024067) (lf 6913024067)) (node (lf 3350935) (lf 101166881570864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 335877) (lf 3424633) (lf 335877) (lf 335877)) (node (lf 24741897609229) (lf 1026938369496236072) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1117015860944044090) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897071) (lf 7305658332095684329492) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879456909) (lf 100064886734902) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 8855419034664868462636) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798002144061472918) (lf 1117010363385823304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130791) (lf 7305703369191469744150) (lf 16712130791) (lf 16712130791))) (node (node (lf 981870491076804746) (lf 85767544537116) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823216705567) (lf 126450682986548) (lf 69823216705567) (lf 69823216705567)) (node (lf 52232909938767) (lf 9371981942711529554020) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 7010510435711887654948) (lf 3326223) (lf 3326223))) (node (node (lf 1008911880453062800) (lf 963864884028997672) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736550504854519879) (lf 1144014369366638646) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15369789637) (lf 6272568601973985820684) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 972881985465417790) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217805837) (lf 85765396856843) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 918828887084269612) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 1116998268757803072) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911023) (lf 101165002522644) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 136347495383051) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 1116992771199516724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385289) (lf 1117004865827668044) (lf 5973385289) (lf 5973385289)) (node (lf 16712130745) (lf 7969885235038023893014) (lf 16712130745) (lf 16712130745))) (node (node (lf 121506840682637) (lf 9371765730346996776988) (lf 121506840682637) (lf 121506840682637)) (node (lf 1144019320927797406) (lf 1144034160575987764) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612375) (lf 134702523695130) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227941) (lf 7969849213937586257956) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 126450682724392) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 105557948629050) (lf 5436416069) (lf 5436416069)) (node (lf 15504007335) (lf 828752500785184780) (lf 15504007335) (lf 15504007335)) (node (lf 3490133) (lf 130854232637520) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 7969876249829001691198) (lf 286725)) (node (lf 55528894275589) (lf 918834384642424872) (lf 55528894275589) (lf 55528894275589)) (node (lf 99739700883462732043010058) (lf 1008911876090232890) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781927) (lf 7969786150348663422988) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 981870486713761803) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 1026915279751774252) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 8265060184905422045248) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762097385646) (lf 7305766418486741418004) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801187861) (lf 112159514787912) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 5637619764) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 9150611993433217990732) (lf 8120901705) (lf 8120901705)) (node (lf 1941725) (lf 6051252716781923729434) (lf 1941725) (lf 1941725))) (node (node (lf 990878240020267148) (lf 963856087936090140) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691389089) (lf 1144037459110920244) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699579551) (lf 134701180911652) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227943) (lf 972867685371740196) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 131948912001064) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 112155823800378) (lf 42336231399437) (lf 42336231399437)) (node (lf 16644882660) (lf 675621313334919188) (lf 16644882660) (lf 16644882660))) (node (node (lf 1187979) (lf 94567328546860) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 94563637608492) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 8265123235300205346880) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 8781623037976501747732) (lf 679987) (lf 679987))) (node (node (lf 819742003734659206) (lf 85765396955164) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 1035933474257109044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350219) (lf 1035953265466703956) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 6493992592248802672672) (lf 3162371) (lf 3162371))) (node (node (lf 14966595743) (lf 1008892084880998428) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 1035927976698921014) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212121) (lf 134705074077790) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391797) (lf 7969876236634862157862) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1035940071326973992) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062962225558880396) (lf 1026938369496236090) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1941733) (lf 6493992585651732906004) (lf 1941733) (lf 1941733))) (node (node (lf 139277) (lf 119852807651339) (lf 139277) (lf 139277)) (node (lf 91882494649641645356941328) (lf 8043699245025388494892) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122609976631495) (lf 1144026463994478664) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817079) (lf 7969732112650693017622) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 774704902646890524) (lf 50031738724379) (lf 50031738724379)) (node (lf 532525) (lf 981896874993221684) (lf 532525) (lf 532525)) (node (lf 15101305037) (lf 8486529214475047567450) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 7969876233336327274528) (lf 3178765) (lf 3178765))) (node (node (lf 123705863954589) (lf 9150566931048665137180) (lf 123705863954589) (lf 123705863954589)) (node (lf 112163408068740) (lf 918834385179476022) (lf 112163408068740) (lf 112163408068740)) (node (lf 15369789603) (lf 828743704692031500) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 7305793455477668479024) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188989886728896516) (lf 3187075) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11068262641749675245580) (lf 1026943867054456872) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972619) (lf 1117024657037197370) (lf 14966972619) (lf 14966972619)) (node (lf 110621361578709332299202606) (lf 6494019607249497178132) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1812111379) (lf 9060286522) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 100059450884148) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1144034160575987784) (lf 66526426882133) (lf 66526426882133)) (node (lf 17114783927) (lf 101165136740374) (lf 17114783927) (lf 17114783927))) (node (node (lf 15944730714125) (lf 1035913683047710748) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 1008923970718318644) (lf 106115691372703) (lf 106115691372703)) (node (lf 105785658228184424395685918) (lf 1103489670241091596) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424537) (lf 7969759141945038684196) (lf 3424537) (lf 3424537))) (node (node (lf 2886000675) (lf 1144008871808172072) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 9150548930943806783542) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003074083391570215076) (lf 7453160222693544607756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490125) (lf 972885284000301124) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548875) (lf 3211615) (lf 891820483728162884) (lf 548875)) (node (lf 125905692565637) (lf 1026920777309929512) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 1116998268757737530) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941383) (lf 972878683977744396) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293049477) (lf 100064618266664) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 1144008871808237612) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 981890277923520576) (lf 14430134467) (lf 14430134467)) (node (lf 202317723713584) (lf 882786896194338836) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 10000416900) (lf 125353386082376) (lf 10000416900) (lf 10000416900)) (node (lf 135802102669479) (lf 125351036928052) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354476007638) (lf 1026938369496236116) (lf 136354476007638) (lf 136354476007638)) (node (lf 1720444884563640414) (lf 6272631660065350516762) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214846487) (lf 1035913683047759900) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272048) (lf 1144039658134208564) (lf 106115624272048) (lf 106115624272048)) (node (lf 9371954918371161129118) (lf 1103500667102363686) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522857) (lf 7305703377987562766374) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109418018) (lf 1026926274868150312) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1495239061920104460) (lf 1026932871938015290) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16040960171) (lf 828747003763834900) (lf 16040960171) (lf 16040960171))) (node (node (lf 1695889) (lf 100059182432267) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 1080958476085575724) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 9371927879724791709760) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 6051252714582900473878) (lf 2007251) (lf 2007251))) (node (node (lf 7896026205551422750854) (lf 918820090991149084) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136352328261814) (lf 112155286896692) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 8412697199984778100822) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 828753601639006240) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 1144000075715379228) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 7527136373262611120182) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095064) (lf 1103500669115629636) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359031) (lf 8191327237512327004198) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 123151745450024) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1144031961552699450) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 738671708118220820) (lf 16175177933) (lf 16175177933))) (node (node (lf 270353) (lf 131948911951883) (lf 270353) (lf 270353)) (node (lf 106114751766673) (lf 1008900880974118956) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976533143) (lf 126450682986568) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523800679) (lf 7305658333195195957270) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590957989897477251082) (lf 8412490002516081475612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 368669) (lf 1080976068271767604) (lf 368669) (lf 368669)) (node (lf 1826911) (lf 9372063002007264231514) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 7969903254934091546656) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454621) (lf 94561490010152) (lf 123708011454621) (lf 123708011454621)) (node (lf 125358017388676) (lf 9371864823832450269238) (lf 125358017388676) (lf 125358017388676)) (node (lf 1876069) (lf 7453151215494289850380) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 7969885249331675054128) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 3383707) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 1144039658134208552) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 105558754000960) (lf 16040845519) (lf 16040845519)) (node (lf 16175194319) (lf 7231916391796985692180) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 5637619723) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 100061195714612) (lf 3557187605) (lf 3557187605)) (node (lf 6510288983) (lf 1144037459110920264) (lf 6510288983) (lf 6510288983)) (node (lf 9372063017957162926262) (lf 7969849206241004863510) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88521223397525) (lf 819740897981153308) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551833775) (lf 1117010363385823284) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862875) (lf 1103469879568367636) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 7969786163542802956324) (lf 3244315) (lf 3244315))) (node (node (lf 15235063971) (lf 4832264232) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 8412724203990356328502) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 6125012663782550487052) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260753) (lf 108863999836230) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 9518817198302440800260) (lf 3342687) (lf 999906875724660804) (lf 9518817198302440800260)) (node (lf 125355399856260) (lf 4832313384) (lf 125355399856260) (lf 125355399856260)) (node (lf 120410416439491) (lf 117653516124218) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076870067985174806694) (lf 972854491232206860) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7526974222789667537028) (lf 117656804573224) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 7896026213243641315372) (lf 4228243495) (lf 4228243495)) (node (lf 981902380672499858) (lf 1080969471202066496) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16175194289) (lf 891794095449096212) (lf 16175194289) (lf 16175194289))) (node (node (lf 3691175955) (lf 1080976069815566412) (lf 3691175955) (lf 3691175955)) (node (lf 105015642742935) (lf 139646432919604) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 1008926169741606996) (lf 1794139) (lf 1794139)) (node (lf 140204310388927) (lf 792718202181648410) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112411) (lf 864776895194464284) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 1117024657037197364) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 134701583564842) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309867) (lf 891813892429758502) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 123151745351720) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130305886871749) (lf 117653516222522) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040681643) (lf 6125039689778361270292) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302663) (lf 105557411659787) (lf 1302663) (lf 1302663)) (node (lf 62125695688745) (lf 864785692092792876) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441748167) (lf 9371981922920320254016) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023603) (lf 720658409120333846) (lf 2023603) (lf 2023603))) (node (node (lf 5972959255) (lf 1026906483658653724) (lf 5972959255) (lf 5972959255)) (node (lf 16644571321) (lf 123151745351732) (lf 16644571321) (lf 16644571321)) (node (lf 999920078253867210) (lf 8486511197877514797142) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3514795) (lf 855785095008075808) (lf 3514795) (lf 3514795))) (node (node (lf 1318945) (lf 1008892084881096732) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 9150449851752004452406) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709823844512) (lf 134704670638160) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211583) (lf 882798990822244394) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 139646433132584) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 1117012562409111610) (lf 7449747535) (lf 7449747535)) (node (lf 15906480301) (lf 828753600833699860) (lf 15906480301) (lf 15906480301))) (node (node (lf 5436088337) (lf 139646432870411) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 8486466138791496826924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8191327264458147414166) (lf 981902372551442504) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 7305676347593705472022) (lf 7986798647) (lf 7986798647))) (node (node (lf 711654513434574986) (lf 864776894657495068) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956087) (lf 119852807913524) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690001951) (lf 9371981940512506298464) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244303) (lf 8191327234213792120864) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880453079196) (lf 94562832187432) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56630687883331) (lf 1035927976699134006) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603336999258325028) (lf 8781316788803793485836) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 882809992917844030) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1400971) (lf 3506559) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 94561892728876) (lf 130304007577765) (lf 130304007577765)) (node (lf 62127843418185) (lf 1026926274868215872) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735727) (lf 855785094202769428) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 126450682773515) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 1026920777309929524) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769429) (lf 1117024657037197384) (lf 66526963769429) (lf 66526963769429)) (node (lf 206716307161176) (lf 7969876227838769135638) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 121506572230797) (lf 8264961085922410414108) (lf 121506572230797) (lf 121506572230797)) (node (lf 1144019871287656606) (lf 1035947767908483124) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202833862863) (lf 1103486372377247766) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178785) (lf 101166076264484) (lf 3178785) (lf 3178785))) (node (node (lf 12013887651) (lf 119852807651368) (lf 12013887651) (lf 12013887651)) (node (lf 5436416071) (lf 9371972910223507357750) (lf 5436416071) (lf 5436416071)) (node (lf 13208400242012120989734) (lf 6125039685380314759180) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391829) (lf 972888582535184458) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 8191327255104513048646) (lf 1335429)) (node (lf 30239321546787) (lf 119852807700520) (lf 30239321546787) (lf 30239321546787)) (node (lf 8043708269824413548682) (lf 126450682888250) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712081637) (lf 828744804740546580) (lf 16712081637) (lf 16712081637))) (node (node (lf 253969) (lf 131950455947304) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 9150404810258172526636) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522515988) (lf 8265105220901695832128) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 974931) (lf 909808493958610964) (lf 974931) (lf 974931))) (node (node (lf 10256777044239291965458) (lf 1008923973335646294) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 7010591510958326464662) (lf 963875879145439284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 1035951066443415636) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204243271870) (lf 972878684917268506) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375858207) (lf 9150449837458353291292) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 100060390441014) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 134703329247300) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178801) (lf 999900283486847014) (lf 3178801) (lf 3178801)))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 3288670247) (lf 139646433034280) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 131948912214074) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857723052202) (lf 7969714097152671875092) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1695903) (lf 112155286732811) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 981879282807144492) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881943) (lf 981896874993221704) (lf 122610110881943) (lf 122610110881943)) (node (lf 1108019663920054450) (lf 6493992586751244533782) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 729109) (lf 774704901304713244) (lf 729109) (lf 729109)) (node (lf 483381) (lf 136347495497780) (lf 483381) (lf 483381)) (node (lf 999919527894007962) (lf 9371981935014948159574) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211529) (lf 972878685319921696) (lf 3211529) (lf 3211529))) (node (node (lf 6509830161) (lf 1116978477548601372) (lf 6509830161) (lf 6509830161)) (node (lf 97926090784102505085681668) (lf 1008906378532159542) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024035) (lf 6051198665889813790732) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 972878686393663536) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598021) (lf 3449251) (lf 598021) (lf 598021)) (node (lf 3020251149) (lf 1035945568885194792) (lf 3020251149) (lf 3020251149)) (node (lf 6375989319) (lf 1144037459110920250) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574767) (lf 7453232284685629177876) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879587985) (lf 100064618414134) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564863632) (lf 8412724198492798189612) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798001593970114710) (lf 1144031961552699464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 792716003158392854) (lf 16712130775) (lf 16712130775))) (node (node (lf 981871590588432522) (lf 963856087936040988) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96111964126363120197550110) (lf 131948912214068) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364451415) (lf 9372026979807314968678) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162391) (lf 7305658340891777351716) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 1008900880973791272) (lf 1335331) (lf 1335331)) (node (lf 12027736550504854511682) (lf 8043744286519220420662) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15369789605) (lf 6493929530858903093260) (lf 15369789605) (lf 15369789605)) (node (lf 3244363) (lf 999903583229689918) (lf 3244363) (lf 3244363)))) (node (node (node (lf 80999653353768227677749252) (lf 85771235524636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 94563637559340) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901283135817486237712) (lf 1144019866924679232) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114718415) (lf 972878684514615316) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 136348770959418) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 1144014369366392884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901717) (lf 8265123241897275113548) (lf 8120901717) (lf 8120901717)) (node (lf 16711884985) (lf 8191246163922941165590) (lf 16711884985) (lf 16711884985))) (node (node (lf 121506572181645) (lf 864776894657544220) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 1026943867054456884) (lf 1581121) (lf 1581121)) (node (lf 122610245099679) (lf 134702523744288) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260709) (lf 7305793448880598712356) (lf 3260709) (lf 3260709))) (node (node (lf 29140078370853) (lf 131948911951912) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973286981) (lf 918839882200645690) (lf 5973286981) (lf 5973286981)) (node (lf 16577847527) (lf 7969732107153134878732) (lf 16577847527) (lf 16577847527)) (node (lf 3539285) (lf 999917876880851032) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 7969885257028256448574) (lf 548869)) (node (lf 88253503491431971867082756) (lf 100061195714600) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12175202411205714526218) (lf 1026926274868150330) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15503777959) (lf 882806691430170636) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293082253) (lf 94567328481320) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 1035922479140732972) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 9150503900445091135552) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 7969849205141493235732) (lf 1974385) (lf 1974385))) (node (node (lf 85771907383428) (lf 9060384840) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091735) (lf 117653516009524) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930391) (lf 9150666036628746534988) (lf 136904298930391) (lf 136904298930391)) (node (lf 16376496348) (lf 6125039693076896153626) (lf 16376496348) (lf 16376496348))) (node (node (lf 990879889489035404) (lf 981870486714007580) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691323553) (lf 1035953265466703924) (lf 106115691323553) (lf 106115691323553)) (node (lf 9371954918371161194702) (lf 1103500666968145956) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260711) (lf 8191327236412815376420) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 10846928735012546469922) (lf 136347495383080) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 44535388872717) (lf 963882476215304250) (lf 44535388872717) (lf 44535388872717)) (node (lf 16644964582) (lf 7969669061156398088212) (lf 16644964582) (lf 16644964582))) (node (node (lf 1187975) (lf 94561892663307) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 1008900880973905964) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 8412697187890150195264) (lf 52232775720983) (lf 52232775720983)) (node (lf 1666396739890462770) (lf 828747003898052630) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 963857191810515078) (lf 819740897712603164) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653868811560468630) (lf 1080969471201902644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 1117018059967332436) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 828752502127362080) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 1026906483658915868) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 1080963973643714614) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 134706147819630) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473717) (lf 891803991053746214) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 1117004865827602472) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1062970472097464460) (lf 1035945568885194810) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1941709) (lf 828752501322055700) (lf 1941709) (lf 1941709))) (node (node (lf 2214731789) (lf 125351036878859) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 8265060173910305767468) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976631447) (lf 117653516222536) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 6494001593950499291158) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 7527046286976412385308) (lf 50031738740763) (lf 50031738740763)) (node (lf 532509) (lf 1008918473160097844) (lf 532509) (lf 532509)) (node (lf 15101304989) (lf 9371972930014716657754) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 8191237162221244547104) (lf 3195149) (lf 3195149))) (node (node (lf 123708011454623) (lf 8486511165991677591580) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026932878448541828) (lf 7896125297933001785398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892579) (lf 7010429357724455305228) (lf 1892579) (lf 1892579)) (node (lf 3162439) (lf 882802289357127728) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1035951066443415592) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1144046255204073530) (lf 16040714443) (lf 16040714443)) (node (lf 13503584176538181550126) (lf 7969759133148945661972) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812127763) (lf 9328721978) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 864791188308672564) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 1026943867054456904) (lf 5973401685) (lf 5973401685)) (node (lf 16577781975) (lf 972878684648833046) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888187405) (lf 1080949679992504348) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117047) (lf 1026938369496236084) (lf 140200686117047) (lf 140200686117047)) (node (lf 105785658223678075989245982) (lf 1103490769752735756) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522841) (lf 828759099465662500) (lf 3522841) (lf 3522841))) (node (node (lf 11208532131) (lf 100059182432296) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 9371909859828724056118) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 675616915288408076) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 999906881764573252) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3244383) (lf 7969885260326791331908) (lf 286739)) (node (lf 94569074278532) (lf 1035927976698888232) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893214411) (lf 1144019866924613690) (lf 13893214411) (lf 13893214411)) (node (lf 135805726941351) (lf 7305793435686459179020) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479093893) (lf 100059182333963) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 819749694074175532) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1008911876090396736) (lf 14430134419) (lf 14430134419)) (node (lf 202317723467824) (lf 7969876226739257507860) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 85771907383428) (lf 126452897726536) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669463) (lf 126450682773556) (lf 135802102669463) (lf 135802102669463)) (node (lf 16644776150) (lf 1035945568885194836) (lf 16644776150) (lf 16644776150)) (node (lf 1720444884563640382) (lf 6493992588950267789338) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228128799) (lf 1080949679992553500) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272032) (lf 1080990361923141684) (lf 106115624272032) (lf 106115624272032)) (node (lf 9371954918370892693662) (lf 134702523826218) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3162411) (lf 7969786164642314584102) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 1116998268757737512) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495237412451287052) (lf 1080976068271767610) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906463915) (lf 7305604288900155785236) (lf 15906463915) (lf 15906463915))) (node (node (lf 1302667) (lf 100064886702132) (lf 1302667) (lf 1302667)) (node (lf 8781505959783715651750) (lf 1116987273641410604) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511432038939215151174) (lf 8412724209487914467392) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 828750302432985110) (lf 2007219) (lf 2007219))) (node (node (lf 2214780949) (lf 85767544438812) (lf 2214780949) (lf 2214780949)) (node (lf 136352328261814) (lf 5637734452) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066907) (lf 8486484176279750525014) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 7969741125347505913888) (lf 3350935) (lf 3350935))) (node (node (lf 14966579351) (lf 918820091528314908) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 864791189650931766) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764448) (lf 134703462613062) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408183) (lf 7969786166841337839658) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (node (lf 11611234467) (lf 125351037141032) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 1008926169741606970) (lf 5436465227) (lf 5436465227)) (node (lf 16175177901) (lf 7969732111551181389844) (lf 16175177901) (lf 16175177901))) (node (node (lf 401425) (lf 136348502523956) (lf 401425) (lf 401425)) (node (lf 132504104607917) (lf 1026915279752036396) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653068439) (lf 131948912214088) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800663) (lf 747680006884605974) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590957989897410068490) (lf 9150359765465805717532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 1117004865827602484) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 8486529217773582450784) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 8191264183819008819232) (lf 3326221) (lf 3326221))) (node (node (lf 123708011454609) (lf 819749693805658152) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 963870381587464246) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 666609716033650700) (lf 55531981545509) (lf 55531981545509)) (node (lf 3293511) (lf 972874282441506864) (lf 3293511) (lf 3293511)))) (node (node (node (lf 614411) (lf 3408255) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 1144040757645852712) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 963875879145504832) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194287) (lf 7305703368091958116372) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161191059) (lf 9328820282) (lf 14161191059) (lf 14161191059)) (node (lf 3557072917) (lf 963870381587218484) (lf 3557072917) (lf 3557072917)) (node (lf 5973401673) (lf 1117018059967332424) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 7305793441184017317910) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 819740898920677404) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551833759) (lf 1144031961552699444) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025162959) (lf 134702523645972) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277083) (lf 855785095276511268) (lf 3277083) (lf 3277083))) (node (node (lf 11476983971) (lf 112155286732840) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 8855446061760190873654) (lf 48933166964805) (lf 48933166964805)) (node (lf 13208400242012121219142) (lf 828747003226963980) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293521) (lf 972886383511928902) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 8191327254005001420868) (lf 1106053)) (node (lf 1026915284114751620) (lf 112155286781992) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198019) (lf 119852807815226) (lf 13893198019) (lf 13893198019)) (node (lf 16175128805) (lf 5903633724897170210836) (lf 16175128805) (lf 16175128805))) (node (node (lf 7527046280383705464964) (lf 123154362794024) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 8264961094718503436332) (lf 7449468967) (lf 7449468967)) (node (lf 46734814781461) (lf 1116998268757901376) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175177905) (lf 7969885233938512265236) (lf 16175177905) (lf 16175177905))) (node (node (lf 3691241495) (lf 117656804573268) (lf 3691241495) (lf 3691241495)) (node (lf 135802505322663) (lf 105557948629044) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909905947) (lf 1026940568519524436) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310257855) (lf 882806692369694746) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6375596059) (lf 7527136358968959959068) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 1144046255204073524) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1103500667370799146) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326251) (lf 909828290939273254) (lf 3326251) (lf 3326251)))) (node (node (node (lf 106501) (lf 3162479) (lf 106501) (lf 106501)) (node (lf 8486322024707295297670) (lf 125351037042728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 119852807913530) (lf 112713566560397) (lf 112713566560397)) (node (lf 15235375275) (lf 828750302298767380) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433735) (lf 9060286516) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 8412580083304722071596) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 9372062987713613070400) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 7969714098252183502870) (lf 1859795) (lf 1859795))) (node (node (lf 729111) (lf 1080949679992406044) (lf 729111) (lf 729111)) (node (lf 4228341787) (lf 125351037042740) (lf 4228341787) (lf 4228341787)) (node (lf 999920078253867162) (lf 9150593984532266614870) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3547567) (lf 882806692772347936) (lf 3547567) (lf 3547567))) (node (node (lf 4362346525) (lf 1026906483659014172) (lf 4362346525) (lf 4362346525)) (node (lf 55530505183301) (lf 918834384642572342) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 5534689831825006821388) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 891806190077001770) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 981902372551442472) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1144034160575987770) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 7010510426915794632724) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 139647305891892) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564880044) (lf 8265123224305089069100) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798002144061571222) (lf 1008923970718318664) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 7969759134248457289750) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043492070650799079562) (lf 85766739230748) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956079) (lf 123151745450036) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701903) (lf 9150666047623862812768) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260687) (lf 6272640672762163413028) (lf 3260687) (lf 3260687))) (node (node (lf 8265006124671624773776) (lf 918828887084204072) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12027664488512367419458) (lf 1080963973643927606) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1603336999258325028) (lf 6051207673089068548108) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 891817192172601406) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1663115) (lf 9060024331) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 864785690750517292) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 1035933474257174592) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 882806691967041556) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013756563) (lf 131948912001035) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1035927976698888244) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288981) (lf 1144046255204073544) (lf 6510288981) (lf 6510288981)) (node (lf 25233924184) (lf 7453376400973216923670) (lf 25233924184) (lf 25233924184))) (node (node (lf 88521223348365) (lf 8855256896282189807644) (lf 88521223348365) (lf 88521223348365)) (node (lf 1144019871287591070) (lf 1080983764853276724) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202833862815) (lf 1103490770423824406) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277089) (lf 972878685588357156) (lf 3277089) (lf 3277089))) (node (node (lf 15235113123) (lf 123151745187880) (lf 15235113123) (lf 15235113123)) (node (lf 5973286983) (lf 9150666024534118629430) (lf 5973286983) (lf 5973286983)) (node (lf 16040911075) (lf 828750301761896460) (lf 16040911075) (lf 16040911075)) (node (lf 3424597) (lf 118759604551760) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 8191327257303536304202) (lf 1597573)) (node (lf 56627600613411) (lf 123151745237032) (lf 56627600613411) (lf 56627600613411)) (node (lf 1679437) (lf 131948912115770) (lf 1679437) (lf 1679437)) (node (lf 136355549855972) (lf 7010438369321756573716) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 385055) (lf 136348502523944) (lf 385055) (lf 385055)) (node (lf 12819243183) (lf 864785690750566444) (lf 12819243183) (lf 12819243183)) (node (lf 1531270608053633044) (lf 8412679173491640680512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 974899) (lf 972858889278717972) (lf 974899) (lf 974899))) (node (node (lf 118208171532435) (lf 1035951068658057312) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 981890277923356724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224209946) (lf 1080987063388209236) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140204243140798) (lf 999900282681540634) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805829787) (lf 918820090991411228) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 100061195747382) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315872) (lf 134703463465030) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211569) (lf 1071957877524906022) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 3288670245) (lf 112155823800360) (lf 3288670245) (lf 3288670245)) (node (lf 130305886822541) (lf 136347495596090) (lf 130305886822541) (lf 130305886822541)) (node (lf 129757540335786) (lf 8191075026037589147668) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695919) (lf 5637570571) (lf 1695919) (lf 1695919)) (node (lf 91882494582086001678942224) (lf 1008900880974020652) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 1008918473160097864) (lf 135804250415303) (lf 135804250415303)) (node (lf 2040053) (lf 828752501456273430) (lf 2040053) (lf 2040053))) (node (node (lf 729121) (lf 6715389547731715719196) (lf 729121) (lf 729121)) (node (lf 483373) (lf 139646433034292) (lf 483373) (lf 483373)) (node (lf 15101305051) (lf 8412724223781565628506) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 7969849211738563002400) (lf 3227913) (lf 3227913))) (node (node (lf 6510092321) (lf 1144000075715477532) (lf 6510092321) (lf 6510092321)) (node (lf 97926681079912863791333380) (lf 1035927976699035702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 6124985642184786214924) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 999900284157935664) (lf 3178821) (lf 3178821)))) (node (node (node (lf 335889) (lf 3473785) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 1117010363385823272) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1117018059967332410) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291503) (lf 747678907372978196) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96767761850508) (lf 1008906381149601846) (lf 96767761850508) (lf 96767761850508)) (node (lf 1466419) (lf 8486511174787770613804) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1008926169741606984) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 7969786155846221561878) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 981870486713958428) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608588390430) (lf 136347495596084) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364418639) (lf 9372063008604333998182) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 747687703466000420) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 1026915279751708712) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 8265105215404137693238) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676933) (lf 828744804203675660) (lf 15906676933) (lf 15906676933)) (node (lf 3342667) (lf 891820490707484740) (lf 3342667) (lf 3342667)))) (node (node (node (lf 81000833945388945089052676) (lf 85765799510027) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 963864884029063212) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298487312) (lf 918839882737614912) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114718383) (lf 999900282278887444) (lf 17114718383) (lf 17114718383))) (node (node (lf 3557007381) (lf 139646432919563) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091763) (lf 105557411708980) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526963769417) (lf 9150566957436944203852) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521802424) (lf 909809593470238742) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 720662262378037388) (lf 85766739279900) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 1035951066443415604) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612367) (lf 134702523777060) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309861) (lf 7969876235535350530084) (lf 3309861) (lf 3309861))) (node (node (lf 55528357437477) (lf 136347495333928) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352521) (lf 105558753935418) (lf 5973352521) (lf 5973352521)) (node (lf 16040911047) (lf 828753600296828940) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 1071975470918910040) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p37341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c8ac8360a34b06942d481d2a34716a40ea43eb80ae0faa8d0c58d0b1e467e245853aa33b19ac39047b990261ee23efc7bb0fbd1da63a288650ed1466e03480c904be010403e5199805e0f2a8cbc1e7232b0aac8c5c0552315464e0d080c0a22b4454125475788d21852051c757014546463c08080a29b0a848a6518f87ea4636344847ca3171804118518980da43f28c3c7c70e751cbe037872f22d546161cd840a845708ac05150df851e437a8c1c7c90fb7219c3ed518180ea0a6c060475181461d44432873b00ca00148b0517f85a203028bec0dd03a545ee18a837aa2f3015414e80c0a2ef0fec23d5175832a01ac07382f721f945ce05682daa2e30bcc1bd516f8b9a084a8b6c037010145ae227839b22d30fd41ec47558eaa028a8b3c7e708f9439687280a28eab1d548b2c73f00c91d6e3ad80a2a093166482451638ea2028a8b0c219045145668ac80a290a31bf4197478990d22144353474d8e9a1e228afc73f0f41457619d8c56a2b70dfc16150fb8b321202115d0fb045545663ab87b7907a1eda8abc25505a945563af876ca1df005405190ef0e511e564098794a2a7014c0d784bd024d452e0ca806b22951f0e42a87c2a2a307a413f514f8d2a41323e8c7bb0fa1453634a82daa2970d740a487b910261dc28a4c33d12fd1e063c080a2a28f0124136914583d2083a3a9c753014543c619c80a321e20522824c0a3090241243a851438dde0cc28a0c0e900a606b4092513f8e7e1d22122c339048944f659f833d184544ee244854f0a3944e62a78d50a26f0a7c1bb5135890e126a899c06d048944c61a18b00a25f1bf419a512d8fe21eec3a7512b8f2a1d36409874ca21301c406d827322111cb639687f0a2530a741175127890e13f486647358e6a1fea892d07f0b3d448e36286f2a24321bc403c869100d447e2cf907f0de9216e42e885a8eb31d64051511d9006208443a47f590d21fd288dc1cd0721446636785530e2143660d4837aa183036486c486b90da21ac860511788da16324a0c33d1281438602981ad21c1445605190ef0f211e3e432878ea2270cf4546511183ca17b4116478590aa1e1239fc8550e7d43f605190fd0239443e05e837a8e8f219c3a3510da1b60afa885d02d1045439e35390e7104544260248092a20f219c3c850fba1f61e1287bc1cd07251e063a888650e891cbe3e8872d81461cbc3ad47278f021e24393872d0e761f3c87b47cb8eaa028a395c0a30ea21d54393872b0e761f2c87bd0f700c9441642a87caa2071e2440987cea203079411450f9a1f2028a87fc07d057a1d1c3cfc8670f3d1d7e42a875ea1fb1d7c87dc8550ea943e63ac82c10f471cb43d150f7800e0f6286cc07102ee43623aec8650eb91dbe41e876ea1d343a43c050f590ca1e023b5c8670ed51f1e43287c6a1e7028c878c76b21df219c3a950ed870e0dda872d0e50eb105660398158a1d702a416a478781d204923b0c761107a1e1a874c8650e75439e436884ea1cb089c871c72d0f114386183812484331e24051872d0eb10846108801d04310576039815ca1bf0794113415d81e2057286ec2bd21b7028c3ce88650ea143660238092a1af02ac1bd487380aa0aa40f3822e909321cc34687338e66212286ac6c50e721c3a869c01f0062083a817c07302b90dd6362902e86e70dd405d8372a1a319c438e47b389fe11e484147378e6e1eca867c1f103e61af2847c549211d433624e90cb8ff61bd439ac73510c1432685987398e7221aa863c1b90b3d4316044844aa1871b1c37850c18d8a1c4285fc8590f4b21a43d247398e72215c37a50bd8dbe1afc19486fea1771b1437a50b9a0c600ca85bc7f7093942d60f48049042542ce36887108f5b21b43d650b18b3a42be3fa8869103142b61a18a84a157121c24e50a98a821c1a853c11b05f5429611182f88fef21743fb50a38db21c72850c7f3100b21b4402509f900a21b442b509d81ba0b5284dc1cd0b691cc639887b105f542662a38182a12f1fcc3ffc86d0ffd42561c8909385a60b2c06050918d221c1a847c1c90112060a846c6d709da046c258508b8d5640ea844c2a504a5421e323854108261102842c70d0d1621ac4368842a1071bc4840c59d20ff216c42e881aa0fb138c83dc485093541e600d802f078941de26684c501f5410e1d29042a0eb03a408350738bf21af2838c0ad017a074a833d05520ce1362837c05707ca1b9c1f1506d907a1d82835c3e520d317e430186bca0cf069482a86e30b19419605980b90065418e0f581ed0d79135637384d500ae118c1f2506180ae118c1f1505f8db21b742c3505d8dfa144a82dc46d018141662a28446a0af1ac435b84d6a0ab06942c4480b8342074a0edc865101507560ed80a903a9414e32a8706a0a31afc36c86fea09f18a431186db0dfd413606e838905b5412e23d87c7209321943f350478db21b8430f504585421a12821c07708c6107226dc4db0d661352820c1a503a6169c383458b80ae0e741f245878b1602f42c3503f8caa40f6356903b8a921c1a81cc1ef04a540de37985d310b220964348824a06b1954819c5450e0d40c636286150cae40be379870f10ae40b6436886aa0571b2427886f4a05313fc37b502783de0a8c11b50258a9e122428d502389d211cc811424184460902680c47508f23402811c3d30801) (ReplayFast.packedGroup 6 0x9e2864c35921914b5e2a48091030d4b5614f837aa5a74b142a987f325a340b43864ab1962a0d2455852cf88ee4212966c983068e2ffa965d2bb09c2154c962834f0fea0e3c40c92c9836a167a963c5b90ba54b1624284e109394b0e2f892c1905e208a95dc48525754afe2cf92bd903e21d295dc4e12232127495cc7f710e14ade2458536a56b03ac0aa410b8222006c08552b38c861c1a958c3a507c90f36327862287870f0c00f83cca55f1ccc34752ad809610dc955c39f07894aa62a8859ea54f1fd441285d10d42126a217c3bb085d4a963608706a53f150436285c1082614d494f8638a5471bac26e52a18dd60c8294fc6570a9a1c3294ec5c10c714a6e0e6838ea53315042098534a52f1fd42a9929590321672949c5510a3d4a4643086f4a16f01ac0379275090e42dc404528f854a0dda946c7c10fd14a2e42c86f4a5131504943c6c123554a160df85a2a50713d424d83b1089545fe164917ea50319d433981c50b6149fe33a80c0838b072c0e280c0a4fb18ac38348f5859e0e42465c8cb067a23d293dc2cf0d3149e60378069085b11dc216527790b61bd293ac4870a41436615290d8a4e71b8c39152718f9e441487187cb001608a2937c06f08b62082936c07101b20302935c01b041d49a62a0853aa4cf0e741f15265809602521b0c33906c1498e0268214a4c31d1c3e4518787b2461c032525f82ce01f292ec6c10429496e2e38638a4b30a2c1bf87590f720d7292bc0c9084a010c43452558a8e061a929c0f1235149462bc848b0a69493e0d380f102a9493632a8448a4971b8c38e5249834e0492923c48b0a7e15a429a524581d6067c0b68154a487032c0218427010147be32291eea48305540ac80f90a6943960358295032a439291fc1a1070e076291ec5ab0e0d46b62e591ac8c1b182430686bca47705dc0238110a4731b9438d52378ae216b291ac303061e0e9e1d483a70d7948ce0368291222a1d6c00992318fa20f5a878c06d052243c288ac06d05220ce488a50e9a1d208a2917c3a3078948b6339871aa4570a8438e5229a1d2089a913c46907d548962298820a447014c0d680c0a4431b8c2b8871ea43f1d0c3f88480a43b06bc092521b8c8e18fa90cc67d0e35485e1c18370a42b06b414f8383060e0dc2909c643242319ac31e51cb851e079403687cb0f0a472a907c2a10d2a0b628c9c053232548360d88370a41719343835209867206540a452078c9e0a0282dc1b120b5481634285c70c7d480e1cb83d6a40319b406051ff8946049a8fec649050147ee3dd878aa3f301441e251f78bce0f928fac127005e0f8a8f9c3a30791475e23691d6a3e30c6418986bca0b70ab482d51ef8b8218fa8f6c6430c7d47ae23483e2a3af1c648eb51e98bba1af28f3c6870c454796213807ea3c70bcc19651e1842e00c41e351df90421d6c39d87d100ca477600383d6a3b71afc38351d9895a04728b3c82122cd475e1568684a3ab057c08351d39026198a8e2d1c506e1474625e812aa39f0e741f551cd8046083a8e5c22705e60dc213cc2790e0d47268318216a38f11ac2c551c5855a1c6a8e1c2f3065547061cb83d8a37f0e1419551bd8dc61c6a8ddc64904f946e610781ed0c7d46de3238706a36b05f438351b3873a0f228c8c17b0e0d463e2a281d687470e8c1d086bca30b012413c843f012d45de0cb8820a2eb1b8c2b8871aa2db0a2411c91698192010412f886ca2c70c94093515b890e440e1da849aa1ff13041f450fb8dfa189a192c6eb063d0c7618e86b5064941ae88183d890db01a487f486980d24642433c05720d5219606b918e8e5f115c39744d589aa135a122c06d04892176068917690ab114c87d48538516456a427c06f2309212e14a9174908311448b4483f80d245b241ec04d041d05260358148810301a4040424780da091a0a5c06b0295053e035814e80fb01a403e440780de101a0a6c06b029910160378404881301bc204407f80d201fa041c069010520de23b8428849701b4125440b80de102a124c06d049120ce42e88328f6321743d8476590ba1d92413c85d104d1f8643487e08f3321a43cc477b90aa1dea410c86522c51c9643287248fb3219441b47bd90ca1f623d5c7bd0f551e363de878c8ecf1ef43b3481f9042207a401c82110051fee41087fa8fcb20843f247d790421f5a41ac84b10691f8e42587e28fab212c3ea4829909620a2394c86d0e5120be436882e8f771eec42048158f7620523f8c7bb0fe11f163dd87c49027204c41f477f90261dfa408c83d10211dde41e8776802b219c00a47c190ce1f023bcc8670ef11a9e42986a68e53213c35340158e520052392c725002946c619c819505220d72894c0552251422603a9088883b01dc20e409b80e2026a04bc071012d08be02a822e846f015411b423380aa08ca118c055046108d602a823484a701d4129503980ea40e21f2c05707c9049602981248257014c095412d80a604b204ac0710129024e0388092813301c404c412980a604a2093c053024d179636085e48dff1afc37f415780e6055a0aac07302a9056e039815a87cf015c1f343e980ae0fa21f1c05707c541861d29060a04f015481351af83421e1e0298786a35b172401951ab8ca21c1a8d4c053034204923cfc65504f91e463cf8790a34f19542205159804200bc1f2455b8aba)) (q (ReplayFast.packedGroup 6 0x506648581bf1201505e09981391c49505613382d4a827150c3834f67847a08ec7b3541191ba088c487540f802e008c10a540d8ffe205aa05c05500a60d9c18e5409890a501c84bd0972119501e08192c4a80b0a248b047278e4e08a29f4c1a70982049a3b4c0cb032e059428c91e50ed24fa2a01c543030d50061cb83ef07ad4ffe0ef93fd852e08a29fdc47b22cb45943f553f9889e108420283bd27ef1f0c3ee53f588d60f929f9c5c70c814fc63039350a7df02f405681d8a2f70aa48bd53ed886e4fae1cf841ca7d303940b2814aa7cf1b9438e53e5851a03243e5452f8a5e40ba895d0cf045d000e19c825927ca0524001800f22554f963b8876f0f2a1d2c122800500f94f8e28c814ea2570a1c89553e18326039c08e53df83361d629eec3ad0d794f6e05380a5073e013c01952b5851e08b20b9c17325694f660cc811c9eb73d6c33053d786862c429eac1cf0b614f4e0c1925501d640ba4dbd3d301fe040c4db53d392c604045ac53d180aa08c401480c0a79f216441285d0a79b19c49e5c6e10e354f2637586bca78f1a8c17853c58a8e16c29e1c6e506ce1c7a9e0c48b0a6a4ac426e50bf876e174234fc69f1052174c34d86a30de642fc178469f8f4e217c178869f0de54efe0d19302a77b080417887a70f5220a43fd85d30d4212729ddc4f327730ee495353b7830606040238096a76b104c22453b38b82093431d53b18dd6134a9d7c5510a354eb632a809104fd466600d9198a757012c04d53a9871a4e9e158868ca74b3e4c1f88f94a1d3209c42348b3916601dc00c8075005247bc10a48b3914a01c403a91fc915343a403248a5914a22cc45453a38fe61ffc25850d18dc243429d0c1ff0bb14e7e23a868aa73b01dc03985430a7137869ce8de7084237829cec423084a3bca9cdc029045d4e6617586bca72f141c9b548a5867e2292786c5451e194e56816870ea70701dc03a91ef00e200ac00c8647270548463219210a7271a9c9c8c7fb09354e3e0388027003201cc0868184a71b192c383538b8a92111a716ce371c5a058c6e248db8a7e236a43ec87d06613c363268f0ca7070f2422448a5867a22929bcc071003201d4014821505014db6038807504fe09ec3299374a6cf20a43d352db80e201d416793789ed31c1413f488180e201cc44048b3869222ca7b1c6651eb7204c3ac4f579c66058c6de48c986b20dd244cc8c903fa080c44c48c9911607fc4644f0d80ee01c422348db80ee01cc2b685389103151c0e6818290fb4db40588077003201d401486bf045e21f47878389070a220446d88b311163d5c10788a51e1a07fc8f788c89e1b01d47864f57871201d47ab92da91b73c3c1c488da9eaf006401493830ca60852786cf0d1eae0ce47ad823d1ed13d5e7b18ebb05ee3d5a46dc071004e006403a8073021a0614382827f067a0d2445448af89ee42aa440c8af11b521f69b3887d11014d9e1a09366a7134e2409b82f71cc14e2609b8e86a14f1b5c8535387890a139c24e53858dae046c27381010962425c24e4f0f80e2009c00c8073021a05fa786c07100ea01cc6f58f0d04b23c3a9c1c07100ea01cc13d828107124e063828182a6ff0064014820e8bef17dc35e537d80e2006403a80290e0e4dee92e8280a6f3193c13f5377905217429bac019005208529b9c2fb0e6e1bca9b8c48b0af614f2908c07700ea4842398c73110e14dbe17d87378e6e218a43ec33d10f922be19e88aea6db009c0578124a6d71b7437f53698cd61a629b3c34b11654d960b28df8a6c739f478e81651c194d8615181ef04614d7e14e9350a6bb012c04b535b949e28fc1db8a32a6b31a6c35084aea6af07d40fb86bca6ab20642cf535380da0a1c3ac535183ce08c29a7c45707360f748c1840aa69b0e841e2534b8b52163a9a4c0dd07120b529a3c5ed07b54d162a092b6a68701bc22c8820a6830a540ce87ca840f08ec0ef8206a03f16542b24f47a03e16542cd8f46a03f405c2cc8f449e9f3d3c80f85991e993d3e2ca859b1e9d4cfe0d48154a67b1b34387533b81ba4ce60d180c0a66f151421a8706a66b0374999c1a501814cc67f283fb1fed4cbe73d83fb1ced4cb623583e8a6570a6c995516f8f7e1d142139243077e09548b7532b84ce4ca60f48252a64f068c14f9325870e0dc2435c86b10ad0ea624684cb07521af298ac053262947ce02891f2a647108c2108dc8a6334c6419953218d1a4c7e399885ea6331b740d19318a63b374409b8db6a243448428e531b8c82191c20e531983b2141c98bc32b0dfd4c5602b84daa62711ac38d531181b2373a304c4b907521c6c30483e4a3870e148e1530f806e108c03f530d8a321012895c25922554c2e1ff83fb1de91e5e3dd8796a613013408651338e8a01f2895c07d225644ca983c19301ce0522982c29f06e149be22d82930196108c03f87450f1e1ef42038409002649bc0a3824aa60701d415280c0a603191c31d52ff855208ba97ec0e301ce36e297dc0f7205d4be600a873ca5ef014497ac5e304294bce0288032a5e31ba435e52ef859a1954045827e8f230a1c15e879122654bb614381e104ae091a975c68905854ba626092e7834e03c409652e589724b8e23483e8a563118c95852e183520a941b852df84ee0b7606d809685af0b7405582d6a5bb0e3c0bc8706a5b709f413f92d982f6) (q (ReplayFast.packedGroup 6 0x5bc21b80949cdf015402b8e5b05120a5414b8e6f1d0a3a6c1c186952845384e05c805700d201bc6e593ed1d2517be32c85ee923f39e41fa8e7a923b4a1c02b891d283a39e248ec025002e0f142a4802107ea043c73d49178d761ad426e48e187ee0ff47ef489f8d921bd244bc7350935225644b821d0a9a4c5402b8023288a227c47088951f4e245c80d8f4b07f616647d4900e922f015c029891d07fe3be42538916912b153444f9315112a24742528916912b153498a805500a6008c1f883f520263eac7809263095a3e1411d889491c302d4053817903a5227e01080170a8e042244bc21d123e51142a6931500ae014c44f8fa7112e0ffc77c8fcb094e511a44bc0571f4e1534029802320363f3477d83fb201e498c44b85ad1c26238244fc54d00460fc41fb83f520263f3c9318f850b5a227aa23c23d1129511602b94451d2e0ffc74a544587ee510e1fa8e9e923f247c02b9441a8820fdc1fa8ff6a8833fbca17c3ff1fd9247e48f821c924336bc1fd8da8923f1534a2085af123e014c1fa83f7285e3d4248fc54d262a015c48f89212035510605a80a7071216b40ec543f83ca4582880c28f220150f6158823d1f1950ee4359122a873009400b8545078950de12f910ca86b193c38343d18512077c12f886901020f443a48785045150b633b871ca84f009400b86c10791508e05b80a705b523e63268628919f233c19e88f8843b507410e4f399e760fd479c54219e820fd47a15287804a005c1e492870789506e11d8f74a8230fd48095187a01e0fec80d4e13816a029c02b81d303b2057c0bb837d22da384a7d4d2632822225a7d3c05700aa3ea474cc3ff1f4d225e7c183ff1f01087674c821d112d3a668c380571d2a0ffc74b8e9900a6388c2d49419826638e28c3c21d230e0fc41fa94191d19225e0318896a83350648018e4ca833015472f94118476225a8c3c3f707ea3a840298e9f0b52505c71d421d8b2608728b7c6b70d621362840c9150e0d385631486270b7e179248ac0b7014e1a5c314865305b10456144875921c60454113490d8a6240ba10ec90d122a461c1fb90810439227e02a8fab051208ec0298f01016a029c0998f5103a607640af817706fa45a470a421da30e0fdc1f8916f122a087402a80232026227c931c5e324c5227e44f940f9f0a08ec7d5540b8bda3eaa8c3c501122a015c80d516f922a015c74a891507e20fdc746918722de503c726516f80aa397c11d821d22dd4d5605a80a703b1461e02a8e5f043a178c726823b22df227c840d0810ded3b8677081331e6d43be1f88fe29dc704c477150038bc6503a7f8c43f0e0d24561fd83ff07ea11cc23c821d21de24542898920922b087405a80a703a605e448a8ff09e43400c4258f20922b1b0438386510c962452877c3ff07ea087402b805321de04c42898efaa1df0fd41ff821d00ae144c74b4eb380ae014c75981311c713fc602b8025002e144c1e4900e9d7f1b143864ddf882618e2488c6550122112a487c5e70c4d243610e8512920f449437b48dd87361012446c025002e19342ef83c690f3207c2cf421d911a087437e80b5014e008400b81d9021a21e244ec013000a461a449c5b90ba111c6167839287670fec777421d911a506c35f80b9016a029c02b805500a6008400b86fd0df20874a0583230d76043423884dd0b1a0ecc43c81d30a861c1c7f8889307f604c4770489380ae0fd41fd8e8890f3014ca0f44718a1622321d9c8b704430cf4472421d911a142ca0d9411113a223437e84df004a005c25183c92832242c483890d11ba21e406880b7014e015c02980170046224c1118221043a016c11e823b121e186c488847126aa0ecc08a8ee31db23afc1ed82d90f8e09cc8b78dde822b045c08a90eea6ab3b84953813326a9506602b88df87ea0fec7ef489d91be227444b5411911a1bf402a80530042005c7648131021a39529c4c73b0f8e0f5a803d26100fd3fc601280170bbe0f2248cc3f51fe12236a089007217a223448c941b00aa014c010801711ba508ca0c88df284e3b441c28131021a4e22a0cd411200e246402a80170046508c10a9419284e3d841c4823f1f1d506611d823d285a0e247b65411911a224a80ec1030941401e4468919112602d405381d9016e005c0119427047608f4a1682150c3a506416d8f32911b2464a0d901d2842504485e805700aa014c1fa89211df63ea41c2900700c60bdc4465411816a029c0ec8920a03b015c1fa901c9243015c02983f51df623860998f4a913b187444984791139237e30c861d2822237c23c88e104462482a19c2e128493ae62548eb89f1b015c02a8f5d9eba08fc7c6491d923a13842798908923b242c271891ca8231864a085431a2be0afaa17c1331e0150b6029942b9d8a04cc7945429847a04f4722542780aa014c797ced102663cbaa12c5b9258e1b54873541b9232506a48fc91f123a1404484491f89da13bc4854919923213ec27b890a92332464280890691bf237c111891ea837506c0298021002e3c0408681311d3d508605c80b52841508e05c80b500a6508c09b94211dd1508e05c80b51ffa508637f936b0db2163aa0fd41f026604e470e541f9c6e04c4757411d845a1d8408e541d8042005c086541b8042005c37e941b021a39eaa0dc05325a304c47724817a5a2205aa06d40d2119) (ReplayFast.packedGroup 6 0x24462a48910a29f0a848a7531b8c924eca98cc54527054b460d5852ea59b0684093517b835a45ea94ec0f127d149260789248907f031441f50398c8a4a7277ec1ab1df91f062fd87c09f6f0a8c81c4fb59f6e0fc47da52c38bda1c9a95ac46d25230a9c060528d88d212e4933528788ee1672931c343067a238a91ec79b0c920cf41a488a6a057233439a902a9157192432288aaa47307349e251e383ce08ba466c103270d209e10085d28f37190c466879b0c92228c15b88888fcb1f94426479b91121924322864723c6228c46388bd0f3607fc41385d9076e22e28f1c06900da192432288a3118e07fc13251cd8cae463e1b393e6a30f2114346512f83fe4b1a840c29d04694036016801b0429400e00d802f07913fc618082329fbf19341e14fcd83ce08ca7e5c821001a0f5a7e2c41d23dd3ece98d863a9f531a3c98f86f69f4f033c3934fa1870a4c62393c89d0e4d3e3623681b10e3216327bec1e525693dae371848b0af6134a785c04d021d2666966833b06822662237c46f26ca3c2a7aec0dd0b653d061dd83b914613c86874868c9dfb03e42974ef983be0a541134ef784ce3bce2f181e904253bbe5c58c5f867a317a39cc6c50e713bae1cc842108093b8e2ff93f49c273d7411e8e129dbb0ddc91c83709db703c4870494d8c8e17242088638926b24d476d893d0402253276dc1fd03fe258a49ac923126a080c4924ed585aa193c16d4ec381ba07440ec82d505b63b062a394349d6b007c0864ea9835a0de26f3c6590e1e21c43d8883305f21a8c2f8488d8b724b1c32c92c28f831ac435586b7219e1d3614e823087f309a41dec04b0125081e1fc84270086032c2288397040e50043e491050f821fac1de84f708f5081e1fc84270086032c27384ed077a4a3423d411589ce13b405cc4f11a4102de36385b9279e1bca011c5ed27f9005e02980230172005c1fb83f51e01005e103801720b901562a48186802f008c05c8ea900a6081c08a80fd00720fd400b94171d69005e37e805300aa3b3ca1c9427004a005c8018ec30476077c05b8edd019e0a24383888d0bbe0f1c30f841f087e179c6f382290e9a20f2754c05307e20fd47794e958ca21b048194e858fea20642d147398e721c3271cc6fd0c51388e29881569be30c2417f86bc9bc7083c2f2490f85e64b8244bc6f70ee3121c44b43b3892a1af205bc0b7076511be0b381611be10ece4878706865f1acc35d8326840f0454011805307ea4b4205cc131022902d621987068047045402980571dc6008c08a813100ae014c77d83ff1df1008e1d99427022a38e474a803900ae014c37e90031c4604c40308ef91db63b041978eeb0172378c05a802302de039475440b980a6015c02a81311d9a00e4053806904be02e40af80ff234a081c77e877b08a64d0205cc1df051245a4777837d0e921e148f182268047014c02b80551d9a0a24a138ef9014e005c05a816f00463aa43b8876f00d606543d180a308de113c15f8ef704aa10dc04b40b5816a029c00b81d3012a16ac7f8402380a6015c02a8ecd051202e405b802302be05bc754806b032a48240a58ed50a2a4fb41298ef704aa09c422790dd06fa3a12197c05300ae015476690031d82077c14486fd284e02d40538025002e0e1419781d105e6057c11387830e8e3bbc6f18e850bbe10fc1e34eef84be01f2197c385065d0ece08a813107653ace17988508767015c02983b31df13a5602b8eb31d2a509c4904eb3816e243a74ace95071244bc02b8025002e0f1474dd18707fe0ff48064e9587121c1c05a80a70a92463a742d23d26a939be383869705b138e608a8e3901fa3aca71cc139022938be2a1902e9c4b1b2425788032521388ea1e80571f1a384e11d8f6a9c1f005c8e6491d82ce24726d4c06d03ca005248ec0c700fd1da637e850e808b01143b449158a8a482a487c69720990f4698f868a822b04541fd83d100ae507474a48958a8e144a41ec25f01010876322861e822b0f4408a8895043a015c0298fdf1d1236a4777819b201a034422986fd123a384c7a085ab0e0e20f402b80551f4224547e2823d0512383c321890f045120f602b80551f42008c0f281df1f663df4137883c9c1f015c02a8fa105121e1487187cb26a601a47d98e0f04e24302709c05700a604cc777491d80ae403437e845301a2014c7778511094624740999420923b015c02a8fa100a63bbc05a80a703b2074c1c2816d1e410f461fa83f1022a50747464115802e00941e28021002e043444a891d0dfa08747098e231c5e3894256819b0a8a1174a13805521020f446e784371cbe39c474e806f073604521e8d42708ba107c2a28e2503361bf484083d11ce138960298e249c5f247482e8894844b10f47f84115851208f406787cb00ba441408a83dd001e089487e43d1818a00dc02a8e5f002e008c11e828907a221a472682550bc6084a711c3f51c251cb6396847e9c27247444a821d00ae507474a8e130b264172709c0571cde1bf40298e230336114c06880551cb6009400b8e2f1c261f2c3ad87850fe238e41e3841f08fe1a1c3144e398bc6392c11d81df0266089c71c82f305ee0cbc1c28e849c5f015c0298e232832145402b8e6f0dfa014c711819b08a60344717875b102a1584251850e9d27077c1134e2f814e015c00b806900de01ac6e58e931c5e)))) (q (q (ReplayFast.packedGroup 6 0x1c9639287bf077d52b62a894ad275d432e36590cb226955860c0818501b2025aaafc01d00620f12aaecc7d076a3222aa8cc71076a320a978c6c10b7e4bc2a6bd4d72aa1556e36586c717a9543ea878b5ea84f1524328808f284d556627b84fb19d5555e7aa8ea29bcf1b446f3555597e213cc5e0554baa96323aaa9c6c71725554653e834516355536aa28b3d170613cc5af5545aa8a13dc27f8b2eaa9713fc63653f997a213e45de4d3788ca163a08ad54b116d02e605c93f90a06045468840b98172553469b554f8aa6502205cc0b91a15553627284f919ad552e1a189009a6f33ac2718d36aa93049c18e4de38062007c2e18de2aa8f11dc23c8b2caa8b141459a513ba276153ca56554388ca119ca7054f5a9ea29eaaa0ca7f068a2c72a9fc50109da2cc2a9ed53d16f6153c5b7553d8aa615445b143d188ea0f42a9dc477204954e614d953781b60b62a9ac46d20a954ce05685889eab04e47aa5531817e02b416c552f817e16229c6c6c1271940962a794ad2049338e23b847319c554b60e483909937154c64d47e58fca1a2aa95c55d1d7d54a69909122aa4f1964345552588d60f8a290c1430a41548e328903aaa4319348ed4ad986922b6256fc34915bd52d62a894b4aa3f080c10089dcaa3b080c10089e2aa3715742a88d36aa3311cc2ce4d338aba34caa8bc1ff1401545637386bcaa2707f4532551183fe27daa69c64b29a5543e1a48ad2aa1b080c527550b8c9e49eaa6ac65723794e469c8882a92ab12146984943928625524e9c2030402274a4aad4d512a9250e1a1834b128543162a490c4aa1308bc30a550782061272a82c4f30772126aa81c051079154061a48ad6a9ff0eec9534cb3868632caa7ec0d9012553ee36e86bca9f315142d64a4f83fa293a4adca7d069a256aa66d4cd1055279610089e4a9ef0d344a854f5868a2c62a79c5530e1953c6359871ea9df20bc42b50378b721b1c81b48038d8e2bda257c81f10061fec36784850aa612baa76c6e9064553ae24593b0a9d3037416a94e781760742a72c34312c5538e1a48ab6a9c31b6438d49438692250a4aac93d068a2552a6fc6c70de5537632b8698a7bb0eac9ee54db89ca13d469954d38062007ca6954d5868e5352a6cc3491291535e1a18349156953561a68a76a9a70eb41cf8de2a9a30f142f254cf80920252a66c7fb09415076953941ca9972d7c1a589bca9931b9438f54c7877641eaa62c487090a34b2a61c8bf067a23b2a60d4c106960cf443f54c190f60d0445848838696220a481c37f0e16240aa5fc6e30d7952f636d8614a9771b9c30a5149a79e0d2c8a454b98682255aa39c55d0a3526764ce947299cf140c2828ce6a96f02f41bc54b58aa634b29f1d4b527c549de3629276a96b0d0c19e8bfaa967005c4894901802e2402a58c0bd0249302e19e8c0aa95f07349d954ad900e4a52a2ac33d28a952ae27a92830ded52a619d8b0ea94f2c2c19d8b20a94b0cf461f54a38686528619e8c04a93b0d0ca4e549f867a3032a4ec33d181d526e1a1833d18055266584833b163d525e1a18ca8a92b040ca49c2e105e15246246803299230d0c648548f8206449aa46c3431931522e1a18cb6a9130d0c6555487866a35fa75ac02f1d694a0e2a488590fea4a0aa42d17f0d31520e2a291daa903141c36e84d2a8ff1fec415547d8dc21852a3dd46b10b7216c43854798cb24352a3bc1a701e2055aa3ac6a5093926761a58343133951ce4b48347165151c642c86f2a8df216437b546d88f21a2aa35c6cd0cb21c32740ce810d1239eaa34cfbb1e6216647df5467890e4ebaa32cb1f16362c845948b2b213f121c9d786c5213d12be24d84af07da1672a31c48f0d79428624392752142126a69ac55d1a6951861dc945fa54e2162a2ec0510429516e06b9166a8b3007c10a509fa13e1bcaa2bc4670d3151561a18c0ca8a70b341415451a8a20cf41a18bfea8a32c1419d8b1aa89f168ca26d07f0ded21ae43586f4a8971b245b75449877241f2a23c3e30c295116028844aa87b0f0410685e490b7216c891533d8cb24cf2a1cc19f0181509e1e0844aa83b216485d48b7802e22da9f2c97d27c9506673d8e370b3239faa0bc331071d500619e8c4aa7fb2c441a08966a7f71b6438f53f989e613d42708cda83af067c0eb498983d208524b0c96106960cf44c4496196160d044b050159c7e3d0e19e834b130538fe4ad8341160938ee71e8e9f0b323a8a4bec34306960cf44be45978aa61ce224cc4df0b2e16542cd8f47093238fa2cbce3b202a165c7a153e9961a0d044b153e5a7ca0d1c19d8952a7cb25541a08afe9c77126475085971c754f8e58b93d386762c029e7c95706822c029dac0d127f54ece2a393d280070a2c0014609897e1822864c6d121914a7e323929ea1e306548785115832a4452436c0c910d93f7e3258fdea6f71c049bd45ef8d9a17ba9c3c39927f14bae03493e4a5a7035c975523f8d9e4b4a80fc453203d0d86148836090cb1154432472f81a21cba41ec0dd247d0106020883ca70b065c9f153838a824ed29a3c45f268d479606591e4a6770a7c99d5365890a4e129a5c1a52695497e01f925e848b0a44122485581aa2152429c0d310a54d5622b884ea2230a4c8884ff183e23fc277bc0511ded3bae2278eea9c4706ac71143f981b60fe248ec03f1239) (ReplayFast.packedGroup 6 0x82c2f184990c32185c33d85fd0bfe1c1c2a18549083a00bc1d586bd05d61bb43f2854d0b1a161c0d784d909be32cca2a83430e7257046988c7d24be32223f2c6c10c921c1c2a485c10c7e150c20e802f04160eac35e82eb0fca0ddc18982ff0152068c95182db0a1202e413f817d2ba91f9636086490e0e15242e0863f0a861074017820b07561af4175802500ee150c3f2864904fe021c0ba817b02fa03040d983030246575a376c6572a9a1bb42a68ca88ddb5194aa687e504fe57dc376808716420d3c9118cbd21aa4a8ca4547e584e60b6c05480dd205e54ea376c27f00f21f9224cc5e3041645742e086490c7e119c03b84030cae1b0424c86850462187434a92b10e0e244413f854302ea05ec0be8087083a009401783ab01821bb41b981b124464a8c60746ed8dda15342c381af18f21bac26c84df195232cc602885b0686321e6438cab192e497c63d4c058686301465b4cb39966216c19e8c5a995332a4684885b167a2d7c5a7925f16f1342659f8b7b16a2497c5b04ca997061ce45c24c79865a507a376c1b30dda048c607c5090172298619a95d48ddb06cc2e086c105d60cb435e86ed098629846078c790686320e63d8c871ea6325a63ccbf114d2354c69082232ab23e6a530d54d2ba912668ae85c10c9218fc23386570d8202ec33782a1055a504c24c4a4981e6136224cc649275a170431f841d0b1a00bc81784988fcb57dc58f8b21197a3f043f295470aa227bc15d8fd0946b29345308a59146a121c2ae84e30e1912662e086490c7e4eb4821827f00f2178c20186c12aa63a84383817b02fa2924a518c790fca0d0c6358c7f190611e42438499295931e663c833d185d31e61a18c79192a57e46544cf7867a30aa524cc5d19ee1f946448a491866331415d84791f6a3f0c19c8f148fcb11dc3f2842c99ef33dc6958d091ab20ed423995f58dfa3f8aae9c1e52229317619e8c5c9ab3356467b8d2b1a123d4e23995d29d431c1c0bd817d2bee2c7c5908cbd1f82551c2a88f5302723a827e0cb0b13ee2d5c5a38b3506a60aec1da8fc0997b2dc45a28b3313ea2d5465e95f496432ddc5c08b3b16ba57e45a64b1f96422c5c58f8b19163657e62a8925eabef2e1459f8b5114022cac5cb8b612a8e57d615d83b51f8d57965c28b3f16a22d84a9e925eaaa757dcaa94c05867a3012aa9d5531a962c4c6a68b29169e2e545c1835308ee3f0aaa9d5e52aa657d499088590576201c4fb89f51402519c4f855f7981e515284fca690446354a607c33d068630166028c0317fe427c60755f596422cac58f909f163557ce36095ceabe3021c0c155ef838a030404393b2abdb124c29b544ba6421bcc891944aabd715cc09184dcabcf57ac15d89f313ea579c50055eb9656216c58f855d163957a619a9548aaa71bcc8919552abcf157442d55e596222e5c59395e386a60dd2af0c28104fa021c15082daabbf0cf463255dd867a289a509c33d1425576e1118ae491932c445cb88c915f1576619e82f105c20d0c5cd55d78a1202e4aeacf3d027239f2671cb4d08e62cea5bfc9f716fe2cd45ab8af3168e57545c04cbd88f2338c65e55d584460ed423a8fa2aba70ed42799012aa774c240bf548b969e2db45ca953b17054b3e3248706a2bb1b04ae84d4d96522e5415d89fe9a97522c5cc485b90b63afa6a1c5730b6534c68ae8cac99ff350c6988cff1a9a352c2a986cf259d574632495cf8a8e1c1a688d5cf09f63442ae7cd1309de334a645cc8b09f6573a645cc8b09de31b2ae7c4e718dd34462738cdc99b7344427d84e719b557362828b2eab9713f42828aba9a2334442778cd0ab93136490e84d2ab8f16b42da8575038957161ce83e6ab870a7c1bc55b9877656e288ec571223a4882ae0cc9906862d8288ec5470a0e4e5c2d781cb1f411c36367911d0e1956fe2a69238ab7b1f6c3f451218d9e157424491210e1956ee0568590ab730ee466155b7876e4e82adac5750e414a062a392810e3556ce24384891a2134362758d0ca29703948a555b1a1260e4a93bc34913b93296647948f1949478602891e0a23b4474258486b8d8a21aa438d11924ee21c2a44d48916f156be896847aab5b51fc89a55ab8f7a1d12ad4c5830e35569e06b8689051a4432a96c1bf02623ada3c6d52d01810906416878d04814e5656e834916f9210e9ca8842aa2f028c4088560aa23080ca885501aa022dc23ebc7d710554afe95f871093cb27941a4951693cb279454655a589c2531aad1c5492a411e262dc8788ab4304c476f4817902e167aacfc6cf0da22bba64dc5511935567615390a2ab37088c2f85599a14611b49fd559788ca1622acac0310929538e59b834318e942b685694e31645564e1dc8b2ca15b0d148565591874e0faaac7c3bb226a5636a3f85d8ab17135c26c84690b19562623a8428ab0f011c08653a3890a4e8aac2c50109da331aac1c4fb09ce335aac0c0ad0b1d55fe2808cd0aafb13ec59a557b8cae1534a70557981ea04a2abbd56d0b395036a06859caaeb1b8438e5573891a52fa70ac3b11c2955c624686bca52f13cc94b907ca4bf0ed423984f3216244d2063c0c70e8e497aab7c8090fee44d2ab6c81f1099333e23b8473199d55aeab0804b03094236244854f211955a61d89134aacf0ed483e556590be20d42f855638cae1c6a3dfc103115d)) (q (ReplayFast.packedGroup 6 0xf12652c23f1a11126624c863a99370ba40194c99855608c2606c4fd0a06332a5dacc0d06b22ed264bc4730b453226aac957f1a41321e0a9853a99073fec3858fd8963f024458f92ad20712c7e32586c12826020a08ac6eb091e0ba435e4083822a18740414a1394260cec1a189e89427284c4f54a619842225619e8b3c8107045433484990c6a057c360864904aa1a543838547112a298414185e3191a020a3b8c54d10b5020e19a8657190e1dc40418b1f19061b1439c8ca51c1a3fd47fb855100864cc4aa893868107020c1a18b8281071ce47068fbd1fea032421284590732020a641cc831961321e70890131f9240440648423089e020c1ca839b27ea403a3b8cc891c22404c80887710846321a530c54702fa05ec5308c8d946a0d0caa648958d82192444a870697072e0c5bc85511951322ea528b5e99135704aae8c87068657041da8b3e990f0d0c5a84ba1a7621bac35d831e96570d4c1aa8ba0964355545ec4a35946a31ec64b84f3196128d6aa584f909ea31ca3b8ccb7196a326465687712185218e27c8c1482eb04c47764115893218d4127824d0cae170432481150bca24040ba86190d0a08c405680bd08da11ac16d928f0506023483c906510c60e845d94863975a1b0483291b5017a218c9f781250656507a431c3a1017a40bc22686c10dbe0e8c9f782f310c6321c51a8b211656322473a81391e692cae73481391e612c8658f94a1283215440818c8c946b321c5958c5d28d2506467f81031931218e37e83032762218c6458c9b1a56352cac18a35197a34c459082bb13ed352e685855d1a2932f651a8d31197a04c47434cbd86a60dfc65e81031c7934c60998f32946b3b44762823b146934ae5bf952d1c75326e58f8c9b2941322eaab8c8b06762dfcac18c3896ff13dcac248639a22218c71d952d16fd34267b38f8a90c731744314cff99123f642cc8f3499130dfc7938f3b1e5a32247844cab85d60e8a0bac649093218d408a85c11202179483c817496532ca41a1833b16252ca6a4f8b28990f3f747ce8f1f1f7e3de40678f67190d322611e80d1190f077c872490181224e2a0bac6490b8204542f2817511cb013c086435786aa0d4c5d441758d82126408a8075049a093c32485c10bca189c33c8c89011a021c2fe86010bfe18d447280c100660e840ba854302a214ea0bac6c10932045403a824d049e19242e085e50c4e19e464489010bfa02342ff860111ca00cc1d183a1010e030404885e70c6a195c0ba8d090e0e05ec6958c8719560d5c8188d310a1233fca8d80b91ffa0bfc8054d3182464a8a1abc189069e0d5c0d983030246142405c8ff51fee1cbc7f74cab8a9a161c0d784d909be0d0c6544c87963e321c6988cab0aa232c2698c54d20621b141a781b30246326c6524d2b9a9634ac09184d909ba137c2a686f71952218462e881f0b3a0cf46118c3308ea319a695d49d10c534262a381c5030105d63608499022a192464481750e0d32f661a855d186d3226126864905060b6c05480dd0e0e38bc0bf4901822a19242e0849900ea093c2f286270bfa18042ff86c1011a2402643c85b190e32c262ad13518a9240617583a3006623964678017120252cc818835311c9303e36f8cb2975b151c8ed48c981da03bc35e47e58c92476a08ac115093209b412685c10d821f9446482e90dbe1af407c80ef02fe06142a393ef1759232619587e5022a1264136824f049a17043608c0f11920ba436f86bd191203d41188322981f11ac5d6c6190d0923263f2861909320934127822f06e61f9408a826d265618d432b85c10d821924342846d0bc631e45d68bb3181e1b744648706975b0dcc24980f9091e03bc5d64c0f86e61af45d980ed01e603dc26e8bad830a23262a388c9175a303a3f2c3350fca19e43134cb385d20c7a3f2c499049a1a142fe8499049a09b408a86851912178c24c824d049e08bc3428115004209b499581fb0c6a01d432b82550bfe32cc24980f9091e03bc0c2817f0fca151c0d2858e9967126412686850b8217fc31a826d049e08bc08a8021265607ec03a86570d82095435e80ed01e603dc0c2817f0a86151c28984d920ce1f92644c2e925e203e407a80ef064205fc376c1a306ed045624c826d265618d4127824d00ea1704376867902292cae5958b85172e551c7dd4b2b94022cac15d8b9690c757945bd4083880e56ac0414115841a195c2f186190c0217f42ff8863022a00ca63cc5492499218e1d78491091a218c35d802503f609543f28c0506ee06a40d1953a980b0cd418f4c03a05e05fa431d2d10b0e16440d290988fcb0dcc3f2832d10c6142405c8fef1f363f947fa8fdb1ffa3ef47068457052a067492b48638a8e07142d981870306137c07e81432bb20cf43d588630dee352ca44912118951bb624c826d041a18d4127824d0b821a14832846b0dd92ece2a185348ddb02f410685e3075e124481786ed18092eb61a194a11936300c5d683591fb92eb65d58bad175e497c5d94c0397f6300c5fe925f17fd303e62e834316fd301605e80ad021a07640bf4b7f994631f46448cad1932153c92f48c9abee2dfcacf8b212a7a551c84247e5865a1f946a58b131a9a2ca41a98fb88fcb2324af3944a8ddb40bc2a3930903091266324849904fa1a54af04499a2ba1704324863f08ce01dc20186570d82) (q (ReplayFast.packedGroup 6 0xe6c1eb41f784a607dc31c4e2381e2388a8ecc19b23b1579e2e0863aabcb19ac31d47d38fea1f4aaf0c367066157660998ec4a233033c03247318d9e1cc488c48b7880618e2110c2e505f1005e45b80170441575e27a911eab97122c2bd84dca74f1ccc9d3531fa63e1bca97cd2f900c9570633590388c23184464c488d8d9a2232969c28d25a50d860ca8360a36b190c8da4c79812231e2a1ec655287901060648040a707191c9c153878a7e4e1a8a5c543229550a607492cca46706549195259831e4962222c23b2851110e2228705088541ae2f6906b004556ee16682c70181552e29f954a8213013c83c8108ab671b6438d82ad27f5567e2878da2ab0b41e4472557f904a1762341c6e10d061c72ab8c04f07893d462108f50aadf15dc2d8555d839e554a93fc67324fd55662068534aaaf554c38e871f071e0e34aaac2a12669554e1b58369018155460e78390aa9715b42d8553b8aa242caa29c08728a554b6025804f02fd546e31d8fb70c2945b67de8f771c1a45b47cd54b397320b62224c07100ee1122a56c07300ee14eaa31c1210645342664d8d089e671acc35a80fa800703240014b218a862c82798c353160134ae0e692549807121c24f4b21976614ec92881ab0181242e7988b208e1f0cf450140259a56192c36080250e0d12660cf902e8107061c0c180eb26110096012890b0e1e150c2a38c030c96170424c80831be34cac34c4c039be241e44728c0327d6518a601c0bd27de300a65bcf33196d528e11d8f90a943305ca4fc33d166552762e28faea91712341d75489a8325532a34c6eb2ae151965ab913516e1518e0419038a89755bca335419867a3842187c30f0d794f263378b990d314ec619d8a74a70f15a495b531593e227b41da89eea36b19a431d50a58dce518a7d7c64b2149381603b91b49c0338047d78e0504b63db2700d31504ae097c70053159bfa09647b2527b993643aa8f2c33d180146861a1833b068a29d28a5c1532bd943ae24593c89f83468429c4909817e24226f1c51327612e6614d82a10c75242e485938c97070a6c129490b8a92150c012890b1f622e645c1914a995b069c0934913817643aa485d3870b82192c2f28695207218ec1cf829b083a242605682d4804b192c36095cf0049165e02191e4804b192c36087070e1e192c2a180250392070c2898cad059e165c13f48cf854e542a2cbc64b059e4b6c1268b990b1a030493d805300ae4c5446780170cae378c48489130b2e242a656cfc10a92150c6568fb19f7e2e645c14cad804a3f040b881790386057c1c48387195a0df492b932b0a2650641798f1d1f6239f47ec8fdaa83304949fcce7d02623b9a5ccc64b0cda515c81c40258a861c3c32586c117320b3c238827f07221704289833106120bfc1b286bd2a1619b47c680df26060084012931509294e1e995936f8c961704968c6950c7549ae0d4902e97333f0492b93091f82495c2a485430e1e05fc81781a907224cac5cc5257805a49aa7e0c64b0d823f0438351b5873e00ca8b1c39f28ae1072708ce11183213e461c4e1189ea38428a5d14b207132c61a48cb0a2270cfc8894fc18c961c3c5bd85430a923f048a5864b0e1e2dec2a185491f8240e28a5c64b0b8233fc852c01d006253427e0c64b29a617045cc94d1083a007405f825298af2c7c71e81331c4d315652682231a392e662e0864b0c7618fc3368b83a9a610725bdc2cf05052c7e09881391d6d29c619884708e1f2c7c038864b0d822e6430b938d0a86151c2a4817b1be20ec402592ad078a41e401880250b860e741d08ca5010e0b3c13e8391054a40e41a786570cda3e34981922306ca378c17586bd0d861c3c53887f518ae0cf45bd470f86ea1c3c5c1886f0fea0cf462a8c3e9be3192c6afc5c10bc932b6aa6834919592fe619e833f15052e6658f86c122964e342a1854902f63f041678471072217746f8833094e31ebc42c86f118d22e645388d5f17f20b8c8524c579882315c611915b18653f06024864b041e17147e0514b8c961b0481e87070a86451c35b864b0c7647bc3369121875610727e0d1470092083c0188fc10c7d43961bd8390a1870c8c18f81ad024d42662e084989e634fe427f8f30a0cf31ec1a18b3ca02311cc805c3b508613fd605495ba9fb30a447ec4fdd855208c269bcd370a753f6619c914a9fa311a41f24b1f963e192c7e1c6c128253cce634835117f1378e26f84db01712c7e6f18f33163e192c36085c10bca01247df903b1f83025c056841c9f7f170432590390c7e07a467f4de39e662c7c3258de29f6b458c18e4f338b82192c7994d199fb63ff43858ffe92ab56cc4aa8d189e6b054429b4f33963e179413684989e632ee45de84f517813c9e2568cd69d0f1b149b790ba976b28ec5348473148d05d60ba8e8686af0d5c5da4f1586a62e72750cc5b0aa6312a717c33f144d2dee5b0913516f532963258cff20712ffe6528f671eb12c6e58d833d17fd384627f8c129ab32d5c6a9c33d187135361918d4b81ea1af2531ca55226a298a698c0ab01520dda641cc831ff134ae2a4938c9a131baca314cff8c7e19bc1294ad7a26a2b5a58fd2ad163d326e1738c9a997b0c0c35e4cb5817a0f92658c33d154d32a62458bb2963f176c58f864b0d8240e431f866f207632a2656d5cb191132a612980310096) (ReplayFast.packedGroup 6 0x567c74e84251b9d567e21384211b99459606891651df13ebe01881f31f5e0f2a968c7030d7e16c42894d7b8aea48b26b1cd6304d2193c35592d09ac75b940688d7b0c9e584c01d86bf05a20b3c12a83351ac65b4403e8749220a1cfc032823b1b121a54b6986071b4e179c6cf84552db60f6c25184f12b3d5b4635f833502be5b4408596d902ce04c46be81a11ae535ee35f82cf2dc61afc6bd82cf07f60ffc1fa83351b3a368c6cf88e50a1e5b6426081311ae5584e32796130d2a5b726cec6bf1b39358e35f83351ac55b9616796e49b3b0cd46ce56e58d7e5b8e19a8da0821f011c08756e188423be4b6fc7e90fb6101ab6ec6ab04ce18eab6bc2f32221584e16794878d7e521a77cc4212c25363e19e8a229af71afc16783351af603446d04d7b8042009c6c7917f1af603a46b986c1201a35fc01d82d1059e095477c9281826635f277cc02f003611343608687021648ec0ec815f1ac6164c03e8da10e9e1fc424083fb079236726c7c6c1201a35fc01d8d7b01d235cc0108027005a1aa435782c904aa02f4099810b1afa057c99d81770642366c6b1822f018a01f46c4874904760bdc3c28ef89af70b3c35f83352db25b5c6d18da101a2038401080270e061aa416882c9026204e46b98d7d01e2464c0d08d7b089a4fbc0e885a902be4a040c282691b1e0ddc8788d9aadb71b0435f8cef1476080459e56d98d7e0cd46b756d7859e1afc19a813d1add5b56896847cada74d849af8280ad2b012cb4a56d18216074419a8d7d027235ba008c01107ad26e64dc810312c95b3e081810112d55b360fb863c9f8316347e080c09e2b03dc0aa4ca386aa3c52626cc4d17ce0d446514a2d93d6274c51656cb868e0cec4bf52b9a57244d2b64c4330a4a592a10bc3c90062085a9bcc64f26f15b1e03b807523d95b1623b85a2acbb1214272849c88df11bcb2e520780e201d490356c38a9a4f0a7e0c0b3015e01dc0398fc0ad83096c12c8e44a7e7195481d520580ee01d49f94f57a40a18f2782c03710d938a67ab8e289be737cc78281651c6537d60b28df4ad7f122c29e56bd806200bc17556bb8c9e476a206c40d0ad614d2b5cc65325495ade03a807723dd5ad606d8094ad6715ec8de56b1a6c21f0431d56af881e18e2b56c6c10d7e18a2b55d2db11495aa65b5847916615a9e0af969aa6f700a403a801900e24dec452551f8a6241524e5c9cb040224eaa89c9f716fa07fc5414addaa3e544c56e550daa1a1b04b5389d8aa1b1b04a8656a784022b3ab52c20116ad5a8e02896a1842a00c41e4478dab761e32b4fc1cd0b5d439e87385d0ad3b022c141569b819657b42119006993b2d941a18c9cad3307a4aff569380565a4ab4bc58324595a5636091b2937b26f40818968ad271c0c3608701003201dc22383caa95b1c0c35680b3295a162286dc0d721b55a463748326ad1f19242e3863aab371b54acd568d833e45f2b45c08705055a2625c9060ad0f0dbc09355f5abea404ab42d2a725155a0e1898124ad031af430a967fa19e59fa7c0c3f71f0159fe1548311045d59f633b918eacf70fec7e44d099a1200caaaac46d2aa959e633b94e08e6f1b8c2c2871e84430d6436582210e6e448aa0ec3b5283959de236846524b559d624591208443088c1104cfd8a92151c2a18cfcace71b048c8843f0ca64d72b38c599038159be0678287014559b625b912a9d7f154475f56678d92153c84153f78732101c9fb83bea36b013c83a4f098b8e46d26f7d6671e1237bab35c6590d9a4212b34c66924b5599e0b38dee9bdb059c0b08deca587117c9615665818a0192b31c18f01aa1d6ab30d5530e3d597e6fb8dbeacbb374471881631c7937de71581631c6937be6fb81611bdd3c260b28f08acb729ac4ff820313c559660fe81ff17154c7e98f868e9533596457a81fd1531596610081ff14e54e6e9cd80c0acaf04fc0998ee6abb304fcaec5655805a041ab29c8c9020d5946073814aac9f4d5c129564d83524902b25c46527d559260278106a2bf4d5c84442bda2be0af2b23c6ef0c5159162fd86bcac87178c71c5641867a2ab2969c1af0255436e14690db25a51e460f082570f2132ae018802f195558fe22a825f2b4d58f60978dc4ac7701b4143825721b91f163e2874eac7319245d65637935a26942a889a2938f25d44998223138d58d60f782a3045d58ceafc823501ea02ec09256318db61b7411a80bb025558be0d08180995b03c4656562d88c60e941f5562ba4e20f6499ec00d00264582424c659267a0aec42456298f824d7c2f2562788c211542ce55e78c8a579ab12c4610ccd588e327827cac43104c934561f8a7e15b429b561d81d204a2b0dc2ab046958660d6812aac2f1fd4466561585621a3aa18c0cf28620192b09c44f08f9085e028821690e313ac438561182021282b07c54323b55836371871b0af6582e232841cac13140c27e8acca753191c8ed510b8cb24b1c8858825069e21149d450e98d1643a42e8455f8abe028aa2bd4570cda18e2b03c3650715581620d8534ac07123c26c510ba67a442c963560181ae114c86e55ff80a23812afec57b19513e9e1448fa685df20943fa85d905de127aafdd03303a546360cf8154a1db035c8c644cb834643b2262c4cb098a4d5aafcd0cf046557de303858a9fe33fc41f5959100620c3411955ed88ae))))) (q (q (q (ReplayFast.packedGroup 6 0x36dc0d68dc7052a06240d38db900d6373c0d08dbb01aa06bc6e983f520921a1c22887cb220a1edcb2185ed2eb63752b21c72707b208ec1cb8dbd1b8a590c6e4575b9b9e5d5c6db81a11b7603540d38db900d6062412b8dbf035a371c14a81af1ba60fd48248687017a02ec2f3868527f6189abacc3ed24051ede6e897570f6e36dababd71d1b9e114412b8dbf033e06940d18db91ba6371c06884ad10955cee6ea8dcd074a3b8ab36c1a3035a18446dd460f8c6a373212bc257017635840308a3d1baa371418582352e76183cb36575388a6373aba6d6f11b8d4bf6303823084af095c8fec0611ba9095eba982570c2304cc6db425783ce07bc6e086111b76067c0d18db91b8e0ce48fe8dc11b7a370c13d825713a118463088db7017601846ea8dc52e9a0c2c8f1461181765d5c17980610266018c6ea8dbb2e9a067c0d281e726a24bf46e986110bce372c8ec84ad08ba1d8c3e883daaeaf02ec11781e700c25d346ea575583561c7aba9c0bb23155d366de823f23fa370a87fc13f1b7501860308a3d9ba24c743dbc13f034236ea030c7b700c236ea3dbc0bb1ac204cc6db8dc50f6e36fc18582352e7608bc30284b7219d1ede05e87b7026636dc0668189035a371c14c81a71b7201ac3ac8813035e374c38596250bce17b487f8dca80c31edc0d0819f034a068c6db8db91ba6371c0308dc51b7e5d3451e975181a2373a51ec2990e1601ac0c480bd0eb6212c3dd84a3095a19946e585e707d11ede23087b71ba606bc98e47b788be118422d8dcb1ba65a246e64061826636ec0d18dc7034a374c3858dc50cae1edc030872100be28f2ba7c4ad07b51ede0d18dc7053206946e9870b08c2067c6dc806b031202ec051875b0f6e1eecba686650bce08d49b082f306c23702ba6c0bb0d0e41346e1974b8d12373a8fec0a90c02483c9b091fcae9300346e083dd0bce4d82ba3d63500da3702ba2c26705b15d0e179822eae8303443aa573f8a5a3ecab9ed34b01bd4bd623583ea8a5f06b4096431b88ca374a0f8c7c108a20a7406883f503e25cf401a803b007a36f46e481e725e907c66b0873b0e7e1f1c1ec85e726c208c411a8dc1005a07c418a831b0d7a371cb848189033a06546e9852f1b715cf61fa80d108a20a74b798cad1b7201acb9c85e70c020f646ea91052e760c546e38299032a1f2ab9dc22f005a04a2b9cc29d26be08d4b838dbcae6f03748c95735889e0e64203573389724d2ab98c5e71eb7373c1518dc100da0a746e182ab1baa0a1406b84550d123d6a41dcdd50d12115406b85e7050a02fc251883b1b6e0664b968dbf054637049a9972f90261982b96c19905ee04743e590fd0f0a003c116411d8012002c08e572b85525ca6b768dbe90770f7c41d545b8d12516ab93d6e31ba95c966db83151b8d5c8e0798d4aae43373c227845108a611546e68dcb1ba637541d284cd2a495c7e06e971d826636eab8dc1332e3304946db5717894612b4b7d52538336065c0c88db71b72494c6dd5715ade218048135713899a374a824c45320915c462f386950d095c3e0af8154ae1b063c1458820ae1705546dc570980da0a443e5570784765c166e2830b1b7d4bce1d192f2ae0706bc09357019b8608fc06b828d0d124d8415f82571b8108a61148480adff4c441fa823f00765bcab7ec3831b895bee0968db6adf341346e256f783463b0ab7ac3891b895bce06880649073095c11c82be8fb35ba46df81e701ae1f643f38839220a204c22f83f5090208a42f3936126a2370415493531b8e06646db8233260f0c2c6e2422987ea117c420916b07b64c1c6e685550452374a3cbc293048e1e5c33056ef8c6a37546e9846105360b6c16a82672dde36f46df81df052e1a1c33088390f0a08b4179832b1b895bc61828dc4addf0a6c16d93610c360cd46e2543f80da50fab76d6e91b9d5bae2f6845f220a1e141ec801300455ba606b8297047a4b0e1fa92c2adcf11446e756e581ae373ab71c4551b9d44361449161221a07740f2825521123702454c001001622a28fdcd610e0d08a622891fb10721f6488287e707b243b41ca8013072e107c1148dc8a3f70a3434484510cc108a6146868908a2592c2988db923f206540c98dbd1b8e36dcb718dbf0bda08e433091fb04515b8e18a96dd9b523712983c3971b9200341ca828d0d12035c228875b0eb2459c3dd8795083e19842f385ed1b7e47e46de92ed26c237028aac1ad025612f46e883f31b9d41ae38c837a9b5306246d48dbb235203c40958db9032a371c1c28fa101560dc26d4c18b249236e202cc45f0bda0794036829720d60f6411e87c90f9e44146e190e322220bcc02c91550f95016606680591b7636a407091a8a2ab49246dc8189031606540958dbb1b8e03747d0483b853211541f183e50946133426085e71ba63744385819d0cca407c408883a8bfb4f848aa93068bef17f42fb5511810e061aa08d27f0d3138b61f8941099133224606c50518190d1654f833f068a2bfa6f7cdef1c592996a888a649d5f29541a98a189c2f12fc25a86bc996f3cf409b8eae86af0d5c65b4ddd826e04f409f8e169baf375c12d82571bb9375e6eb82591d795b6e26886bcadb3048cb68c6eb09ad2526b688949020624f2b68c0ff020229f279ac5431e692a7e1a18349067a2a7ab09c5490881567e9918e8c9d3b) (ReplayFast.packedGroup 6 0x4b0c98841219b52009c01080610812030406184d11b8e132c6df80f11b7201ac07a80f306ee00bc6b085672ba63734306901f2c4a1af4319837b1b820bcc09081e521be1e0c3c291070fb61f2c12581472429407e03084d1203e371a306cd6100c203cc07a84d11b8e574c6e685670bce18348aa8dcaaba718c480f86bca2ab36a4013802100c2102406080c309a2371c2658dbf01e236e41bb84572ba6374c8aa818b1b764c441fa8726a2ab01ac115962b05e64552ae9c06b032e45c68b8822a8acf009c01080610812030406184d11b8e03c46dc806b01ea03cc1bb802f1ac21c2438a87190d7a374c0cb86311b9a116428c80a30eb620443ef8567094648562e3840b25ea0e6c6e551fd847a370a80fc71506320dea6d4c4cb1b7e13446e3823d1b8a48546e14409aea213446e384091b8a0c1c6d44409889a02b42688dc7099636fc0788db900d60ddc3ac875b10261f7c4278dd50812118c6e585ed2dda370c33086872dfa0b6a204c0f11b7201ac1bb844d099636fc3ad87df109e37346ea844d00d60ddc3ad87df0f9644143ac88132072102428c8dd308d2372c6e785ed073619841ec8475080d1026226802f0036102c2048399083e0f1c6e4484f889a11ac23684671b96374c4278dcc89a303c46dc806b06ee065480f975109a21134235846d08ce1d6c6e58dd31b9a1f7c427c519109d134680f80f501e635842fb901f2ea203c46dc84cb1b7e03d4079802f2c4a1344b218dcc89a300bc80f84d1244e372cba880f11b7201ac1bb8195099636fc07980f52c4a1d6c3ef839b00c23584205851523fa1af431995d2a3fb1c4c267859089a3407cba880f11b7201ac1bb8195099636fc01780f301ea58943ad87df23fa1dbc0708d611ba659146e68519270a0ce46e086330d7a102c1cd8dcb09a24bd2b22cdb92c8718d4ae9d5d31b8158966b096251ba6117422c8dcb1b9a58f697a86312db55896913935fadce372a913c4cd25e947f680f975101e236e40ca806b01ea03cc1bb802f1ac2028c8fe8dd31b9e11442278dcb1b9a1334306962ca3fb358422e8dcb0c1a4fd280fd7511baa03c46dc8195099636fc03583770c2641dc05187cb102244148fe84a3203e372c2f6934707ba004c0319160a03f128c0788db9032a13342608dd31ba21c2c80f8dcea3fb03c46dc806b06ee06542658dbf20ee1d64409802f23fa374c91385ed07ce372a913c70b06ee58928fed077005e489c6e592d3099636fc2f680f11b7201ac1bb81950eb2438c1798f7d045a37040ef96ed1b7a4cac6e1507781e603c4230845f08b6374c6e58dcd20ee58b2309c0610c261b9c374812a8c2703d40798d610b8e1af2265d3070995182e30586130d79462e6b0806102561b9cb225167805a08c2265c02d045d0dde1bb8285005a08bc1bb84cb1baa0a64ba644cb86ee0a14016918a86ef36fc1448dc300c2009c1428377052a371c010933b1b7603041478dc1052e37540168d6121120b341b8928f05d2459c07a861086ef36fc1478dc10512370c14a8dc7052e375414280611ac247f41bd84cb06ee0ba46dd83830c66353418c963d1b6d47f614b867d1ba9459e38a86330d793b6e38d86b10c713aa614284530a9a01846b08edb060e43846dc812b01e6123c25184c10986372c35e83f51d52373428c95ed0f9a20442b391198e120dea754c307050a44646e183831d5218c4199d4e10665446614682871baa445631a8dc0a1f706746d483071b8d38e60308126947b049c6db47b783e607bc01883e508c619023a8c19120911cae22a82990f950d6e6e3819d031e374c6dd80dd1b8e06646db81951b7203c40c78dbb00c20e2409381d90ad240ba187c23d223107c61cb845107b204cc3e88dc51b6e12f40f892d3195a36fc1838db9052e371c035966285270ba407a830e802300440ce81911b8e36ecb7e829f00c23584761401187ea034422f829300da028c410875b20da1cec3e8835b0e5617b46df935f210236f4179803b00ca5ce46db84ad00224762395c06d0526117c1ad80d10eb2438c3ad87d107ea0184395974f07b636dc25197391b7e5b5c095435b81a21d6c3e883f500c2179c395974f07b636dc251812702560ba407a970725e240346de4249853a0b6412a86570f8211441e78d6108ca095c6e6916b0f921f3c88387db10261d4430287b71b820a4c9aa872f0cce09241ad81471b8e36e477e96808f6f0a7412a84651b9a45ac3e491070ea209acb3b4751a6c208c46e081dd048f0a4c12342578bce095c6df829d21020b6c16c96d30ca618841948dc484af179c22880d100c217b46ea846d0542475c6e38257230203046e0807303ca44546dc425780a636dc6e2914f2e3901860308dcf0f6e372c05e83fb1b92162c2ff91fc80c3373c030844f1b9a114c6e987b71b96095cb448dd084af373c03084531ba606bc6db81a5026a36ea030d1671b7601840358db9034e1842030c2571b7e590c3db8dcb00c237542ff8dcf01a238e412b8dbf03121d4411e8dc31b8a28f434a90faa2cf373c0688e3904ae36fc0c4819f034636e46e3806b052a1d4411e8dc500c2370c8a78dd49c73179c3db8dcb1b9e062405e966d07ca4ac41ca839d1b9a37240379323007a28f43e591670f861a1c1df8dc50b9a38e2b36c2571b7e590e14a966d1b8d1ede12b8dbf2eae)) (q (ReplayFast.packedGroup 6 0x372c0118db701c20a6c14f8dc11b8e0bdc2b391d88997053c6e180231b6e066c2538dcb095a0ddc070806105425d441ae90fd03160bcc17b8dbb264a371a0c5c0230c21053eb7280231b6e066c2538dcb095a0ddc11e814f0bda37540c5835d80da01bc3078dc08317008c6db8377033637142538dcb095a038487e8133263a0bcc17b8dbb1b8e0e14428414fa4e24cf41ee405f80be062c6ea80231b6e0084013806105425d440a7971f0181053e0c58dd5004636dc0c9806b094e372c1bb844d08ce11b43ad8dcd1ba6373c3e8839b095a0fd41eb405f9b865b940118db703260ddc03584cb0eb6205402f8dbf029e371417b8dc705e60d740c58dd500c241ac6e9837b094e372c0118db7095a064c03087090aca0dc41c28dbb0b32373a265c0231b6e017c6df814f05ee371c1798dc306ba062c6ea84a71b96018422e906b1ba5053e2538dcb2dce370c0a78dc72dca062c6ea80231b6e064c03584a71b960ddc0708021004e43f425184ad0952374c6e8846d20b61c64b9e414f86ba5b940c58dd500be36fc0118db7032601ac2538dcb06ee00840138061029e1d4c3ac884b09961f6c3dc84a3095a12a46e08dd31ba2213c06086351b9a0e6c20585151fea162438485a906be0dfc6dd435dadca062c6ea805f1b7e008c6db84a71b960ab41538dc71b820bdcb7384ca8317017c6df84a71b96184c0c5805f1b7e008c6db829f1b8e0bdcba8835c83175d442538dcb00be36fc0c58613adda370a0c5c0231b6e017c6df835d1b8a0bdc6e3818b00c2485a305d16b1b990d762538dcb08be008c6db819306ee01ac3ad87d10eb2438c02f8dbf0bda05260a4822a8317129c6e5845f00be36fc2f680231b6e064c035837705e65d443ac875b0456438c3e88149845a004c03183d880bf00b40a4805f2dca1d346e1405f8292053c016818b05460aa414e8dc11b8e370c02f84ca831705248b3414f894e4d7a0a4c02d02920aa4b78822e82935d446e385fb0c02053c2538dcb1baa117c01181431e6636dc0c9806b06ee038401690fd094612a46e881491b8644a41748769064105260118db70bce371c3008dd50bf6053c2538dcb08be064c1bb806b0eb2062c409802d099637040a4825304aa199c2538dcb08be008c6db819300d60ddc1a9974b21f105262538dcb004636dc035819301c20ddc87e84a91ba212b46e987590f721d4c3b5925906ba05246dd837d02be468a265c4a71b96008c6db806b032603841bb90fd095237442568dd30eb21ee43a9876b24120ce48d8815f24b20df48d18dba8317064c7ad414f894e372c6ea845f004636dc0c9806b06ee0384017802d05e6062c6e196e5045e58d43a980bf1b821dac19c814f0a2a3eca253c0231b6e00bc6b084a70336064c6e98db908d2132a253cda91b7e008c6db84a71b8a0bdc6e3860b070a5c72305c60b06ee184c2f380231b6e129c17b8dc71f420bcc03083709f430a7c1528dc31b825b9411e943e9b53181c30546138c1617fcb93460b805e0f9425382f3004636dc017802d017e02b411b8dbf05ee371c6e283e71f425c72253c60b08d2374c0118db7089a066c6e780d101c20ddc2318dcd00de43f42538dd109461da46e2460b9b9e00bc1f1860b0c26374a305c0d1005e0f942f383e3091e128c0118db706ee03846b0819b08a643f4035811d1b7236fc07b860a8ec31d840324783847a0c3c3b0c005044d184e011860d89724c722b3c7611ef9132e07b80f910cd062e14e802d2e85048687e805f85e608ca011c37701c200bc6b080f101e603d46dc806b0242062c0118dd505420ab41538dc31b8e3704b7283390c26017c6e592271ba658f46e6938508b243ca204c1d91b75017e09080231baa0a846e183772dca062c0788db900d6017cb73875280bf04840118dd5055a03c41538db91b8e370419c82ab0995008e0c580f11b7201ac07a80f306ee35842b3802300be41a46e5405f88be5d443a940238ace1e0c09084091b860a746df80f11b720a6c6e081e5031601ac1bb90770ea618346e5805f0045183609080bf22b1159e0788db9024210246e1829f1b8e0a6c6e08339053a132e6df81e506ee441c1254409881236fc6e280f301ea00b4185918b0465102611e96e50812374c230818b01e236e403583770f9644143ac90e300c2132c6e585ed004608ac00982f307ba128c09544cb824202fc07a80f3005e35844334409adc65b940c580f11b7201ac1bb87cb024202fc01780610996372c2f696eb04560fdc17991d11ba1062e09080bf015603c46dc80f501e600bc0108027032e062c0ca8dd31b76371c82d933b055237546e18dbf08121346b768dca88133584266906907d504860788db9005e10242b38dcb0242065c6e984cb899a0f8a090c0270042018420480c10c1a36ec98881211baa5cdc6e1868908aa36a406184d11b8e132c6df80f11b7201ac80f910c8c1b04846ea96e301e236e40c5901f02423754013802100c2102406080c300d60ddc3ac88130c1a199a80fc5671b96102401791f68c1b03c46dc818b0812159c6e5802f0e1247dc2658dbf01e236e40358377004e008403084090182030c6d484d122e2371a2b3c1211baa36a4013802100c2102406080c309a2371c2658dbf01e236e403583770bda117c2b38dbb03161d64115881305e6446433345678186) (q (ReplayFast.packedGroup 6 0x9d46e08dbd00da07846e2904d070636ec0c38dc7019a063c14887590f2a0914b8544d187ea5bca22dc4d11b8d095e6e78257229a37543078dbf0bda372c2f392b11b9a116c0378057052e00540308d6101a218dc14d91811daa0b5416d846904ce1a1c6e98dbd0e0e08ec0ef803b0e9a37443b087cb0f0a089c76182f30ec75c6c6dd4761832236ec2d593ee8e9b0ffc2ca921f2de518de0688257229a37543078dbf0bda372c2f392b11b9a18446e4858b017e3b5431e461188b600f41fd8e9d07324fdcb7085cd23cd095e3078dbf0bce095c3438695059637546e782970bda372c06880612dc6184495884691b9a374c03796fd1b8e1c2c0ce875b0f76198a12bc60f1b7e179c12b920f05b2375414d85ed1b96188c95891ee84af183c6df82c71b9e09542f386270c46173431b8dcb0bda0fd412b8dd50e9a36f413396fd27f6411423391ee8e9b08ec0ef803b2de608243bf87408c6f179c311806125621844309846b1ba9184e32b90388c23015c060802b07c9183e6e785e726c2370403086111baa0a749e8860f1b961f040088dd304ae11948f64611a41e1924b69460f853a0f522b3d0cf046113461c38dba89975c4c6db431b863637321f6c0151c71075e22883ed238100866e58dbf05120344226801500c25ba46ea846708da37346e9806f07360fd4010875910421f2c871873b220a0f5cb8b82f30ec1008600a8061033636dc01095ed0f9e1f44871874303ae1d82253cdd508ce37342368dd300de034422681e703de36f46e08287094e1d643ca92ec894f494c0cd819d2e490f561ea846b07bb1edc97e43d586f201849e84379a1020dde06e835d9b760cce6e2831786161842116c03b018604fc0328dbb047e03746e1421f802a4c748708dc484330a2400a80610e7e1e143c1931d03af0bcc092418b873a5b9424086891dc637520a4c23d05125b942f388a9104211542ff8dd482433f34185931c81f301bc6e6405f824e049425b84c31979016e155860127a1008e1ce8ee28043005403091fe802b129c6e596e71b9e00540c58dba802b052402d8dd506ba03e46e99751002a04846df84a71b96008c6db83770042009caaa83f51b86477c02f87cf0fa2438c3a181170f05017e2538dcb024236fc1fa80270042016c6ea80f91ba655546e181491f4e179c0118db706ee0054ba8835d23be06646e391d70d2211b402f8db9005e57b41eb8dcd072e14c420e8dc9086647ea0a4c05b1baa04846df80f91ba60084013818b1b7655548fe405b804636dcb8e805b0292370c6e78015004636dc0908dbf2ea20ddc2538dcb0bda5cb46e3838701ba0fd416d93470d0e5cbc3e74149894e372c090972880b700540908dbf094e372c0118db706ee5d4402d8dd50bda5cb46e3829f2e56370a02dc015024236fc0118db706ee038415682a71b8e37040cc82f723110056ba884a71b96008c6db84a91ba2128c0908dbf01f2374c02f8db90042009c00a818d033236ec6e385a9062e375402d8dcf2dd2370c99a838727dd016e2d480ab017e4d2c82a836902a6075a00ac0231b6e046c00a8dc7094e372c0118db70952374425180f91ba600840138219045a37541ae846d062e1c6482d81492e22037a00ac4a71b96008c6db84a3024236fc1bb82f7045a37541ae87cb0ea61cfc3c2814907a60f543b081211b7e038410f805b002905261bb87cb0f0a44140908dbf094e05246e5422d843204846df84a71b960ddc2f683330f9644143c2822d00260f641afc3f51b9d0cce2538dcb024236fc2f6865701f2374c02f8db90042009c030806d00de232c6e08dcd08ca14c40608ff50c6e51f210cc1211b7e03e46e9805f1b72129c6e58061017e0864036806f1b82373415385311baa164431b85ed28fa232a10cc2191b8604846df83770f961e141998dd5054e370411e90de8667129c2684219824236fc2538dcb06ee0a8414d8dd51b8217b403682191ef9048609080231b6e0ccc1548dc703325cc2090c0f91ba60ccc1518dc100da0ddc14e8dc32dca008c6db82a91b8e06643ad87df07ba1d643dc80bf01c200b403083791b760dfc090819909461644384811b06bd0f7602f8db9094e372c28a853126aa37321bcc333054637040368377053a370cb7280231b6e0aa46e381990eb61f7c05f80f91ba6017c6dc84a71b960de425184a91ba216a40a790551b9a14549aa437986660a746e196e5004636dc1548dc703320a8c6e0806d06ee0384016812086670ccc6e784a71b96008c6db80e1005a0fd48b385e707b61f34836822f05e64f64ba643339b9e03e46e9805f1b72129c6e580231b6e0ddc01684a30952374408c81331b7616a40a78dcd06f21cba18bc46d0e324d2a0a7c4652a3d03e6016814f1b7e0ccc1549743029e36fc19982a9004636dc0cd84a71b9612b402f8db901f203dc1bb80e1005a35848ec87630fa25d4487e806d00de00346e08dcd07ba179c11b8637062e1af21bcc5e704610cce6e384a71b9603840118db7066647643b187d10ebe053c6df819b095a0ddcba890fd2e125d22199c14f1b7e0bcc0118db7033600b41199731045d053e0118db706660bdc0a78dc68667129c6e584cb1baa17b40118db7033612b41bb80e12ea2047487e414f829e370c2538dcb099637542f685670a9a01841798dc507060ccc1bc4567894e) (ReplayFast.packedGroup 6 0x4d4c3e585e70f2a204c39f81471b920e749fa83e51baa02fc34490db0496198c1be83532396371a0a3c03d07f65bca090c0a10022016c6df8289047a5b9400a806104560bcc1244119802a018409283031b890286090931d023200846e5928d097237246e7803d014200846e5801100b636fc11e844f07f65bcc6e6873b029258b2090c0211b9600540308127099a0466ba98dd2822f0bcc00a8061022e5c62029c01500c2128c08c8a3c8043373c1e7801100b636fc144823d2dca0184b74802107ea11446ea87270bce04846e08075054e03040298db7028e21dc0f8c7cb0eaa477c3c280050236089a0a3c1990426371a090c05b1b7e004411e828908a25b941fa87270bce5ba46ea83cf004200540f281211b8e0ab40f882131b6e488c03980771b7237340cb839b1ba6454c10c87930fba092c0a3840a842700540308d610326066c0c68db91ba636ec8eb86910e0e05c4293815683e3016c6df81e500da11441fa8011051208f4b72801500c21f2c8ef87850946089c08d8a3c8243016c6df81e500da11441fa8011051208f4b72801500c204843e591df0f0a128c18d8226824311441fa801100b636fc144823d002a01840cc8db70242089c3c590f50e760c3c0038127094648c2090c1990485016e00896e500b60a1415582a31baa37046e784550d12084c6e583f503e236f43ec81210bce1982090c0112dca016c15582a31b82373c1098dcb07ea07c46de82b11b8a048437e86250c4e08a632586988427373c02d82ab1baa02fc00896e52bee181c6e492b10c2237320f8c03b047e019439d878f25d9016e02d8dce83c307c46e2405b8022016c6e5845103c2179c3008dd5051a1a241148213047e36f43ec866084275b942688035000e00f401d88411b9236f43e785e303ce1e8c1098255057d08a6344845107ea5b9439d87430f8e1fc411441e180b6372c00882b100c24d446de803b047e13443a087a32e0208c425393d080b7181c1ee860700c211ac9e840119b86004402d8dbf053a181c1ea405b9b9e370c008805700c2091402d8455089e37546e682a100ee030202dc247048a016c6e0828f00da37146e780d11b86004402b825700c21f2c3c28f7d05e607846ea82a1229a21f406042759b8e092617b971883c3370c12b805b1b820a3c6e780d1048e01b43e587851efa1d643ca875b0f7607940f0829f0cce092c1ac8dc6848f016c6e081e51b8a370c12b80a106b60a7c1c1914d05b60b546ea868704aa1e5a122c05b1b8207941478dc51b9e03446e1801104ae02fc226846908d6374c6ea81e103e343ec0cd8db683c301b43ad87590f761e5433082470d0e095416c405b80b6371411d8dbd1b9e03446e1801100ae01848c08059048a3bdc234846308d61a1c1c483831b92374c6e68dd51b76371c1fd806f052e063c824405b9b9e03446e1801100ae095c0308dc503c2460402d844d08d2118c2358dbd1ba637346ea81df00de4ffc14b90e3049245820f0cdc51b9e03446e1801100ae095c0308dc100da0a3c880878521c607c40f080c1089a11a43ac8dd3049343ec9ef8db683c301dc0f0889a83e3370403680d105420a7c6ea8dc706b61caa0f0c5f90bfe190202dcdcf1b86004402b80612302016477b84630d0e37246e6803d07f64592008c1e11b96095c0308dcf01a20fd422880111b9a45ac88287eb00b6370403a918122f236fc0f882750d0e1a5423e8dd526460a5c18b8ef7047636f20f8c0531b6e07c4397829506b907c60c6819908b5016e6e582571b9e00446e6916b0f9e438c0f8805b1b7e0a3c7be82490e5e090e17996dd1b6d016e121801103c2018402d41f1848600446e68dcb1b9e078403081f11b7e016e3e0805b0c8107c612b916b0f92441c0f2828f0e5e45346e28dd506b6091c14f91568023372c6e7845107ea03440f08257002a018403b91791b7e00440f882751b820b6c8a68dc5053e37546e3835b2e1244143c283db2222128c18dc2f305ee5bea13ac061284646020f8c1e100c201dc8bc8dbf1b96095c0f88dd5054203040298db7222a092622880d11b8a0e0c6e3835b05ee5c243c28f7c83e31144068801500c20a5c18b823b1b7a37141c483831b76371c0c780591b825c243c2911105e65c6a02cc29b2e8900460f0806100ee45e46df8dcf1b961a546ea8297062e08ec6de8011059e383c84940118d2a37546e786971ac21c1c14b8317047636f41228dc10022374c6e283f504ae0184b648dc9072e016498e85a503e21022122c29b282907866e58257017e11340f08705048a09248a682db1baa373c34382751b7e5b4c30b831b1b9a11946e980112dde370218dc3f501a245ac88287eb1df211f46e4841f078509d612a844d052e0c5c11d8dbd04ce37040f28796849309142268257049236fcb7a8dbb019a373c18d8dd508da119c13a8dd31b9a4414037934106bb5bf46e3431b852e0c5c11d8dbd1b8a099c1c18dc106b60044397831a862f0344961427588ce182c6e74249848a0b3c38296d30c0237546e780bf0492374c0088dc12c6a5be41ae424584ae02fc90782d91baa373c3438909002a01841228dbf1b8a0e246dd83172e3509161fa844d052e37141c483831b76371c0c7872f1b9a11946e988550e161fbc409866483c302fc6b08e6f089a02fc00a806104aa47ec34b8ed504d6)))) (q (q (ReplayFast.packedGroup 6 0x36fc00080131b6e04cc6e28dbb060a46fa002c0131b6e00146de81df0012003c39d90f5044e37140008011018604cc08b8dbb10420e14005400f800a36f40ef803b001200040098db70022030c0568065026637146dd931101ba051c2688dc31b92372c00792670b16128c2f3940523860472002c009002636dc00880a7002a04cc6dd931100421cec0a38dc9000a1e2c3c290e30fa2014c036806f1b825a646e640538022004c6db81331b764c440a38dc9263a030c3e593df00a6374c9468dcb07ea47742684005801200440098db7026636ec98880210e76051c6e48051000a00046e28385263a3acc1134005828e372400880a7014a00540ee8005006613441ce8dca804300040098db71b8a04cc6dd83850012004406180151ac243d40058821022e064c11390df1b7207746e0933f211205c41378706801701b4035800b1b8236e44878226801f00440098db7031a36ec988819b1ba60fec1ff8dc9251a3742004c0131b6e004411e80f88003004c6db801101f20004004823f047a016c6de81e71b7d002600880c3002636dc6e3819900121f2c3c2875f10421cec00080ad0042372402f8dbf05ee08ac3c180a11b9e179c02e800f09a24f646e584a3239d017e00080131b6e371c0cc801101860024410873b00423724055801500c25c6c6dd91e300be36f2004c0011b8e004c6db80110156029c00a806d00de002c6e08dcd001236f40f495ff1b92016c010873b21ea02848f18dbe81430bdc113405b802202ac11e822f1b7d0086008801500c2051c9888762801300040098db71b8e08fc0048dbf05ee223a004d7470003371c0008dbf00b602846e4801500da37040f7806f1b9a004405395ff1b7a01ac6dc800905e6004c6db80ad0042370c06f931d00be1cec3ae93d90946499c6e591d91ba616a40a7405f802202b402f40a1802636dc00880a101f35c7c6e140a180b601ac6dc806f1b9a01b46e080131b6e004405093112e39028607c87c703de0044055936125fa028207cc3fb002202b46b087e726c2371430085fb0dd20c046ea86bd21da14cc20f912080b7004c6db81990022030c05588210f961cec8828dcf0042016c6e18dc9028e08fc6de93f126a202866e585e703ad016e0098db70332004406188210e7602b405380a5002a35840108dc301be3714180830d00b636f402fd6ff2bee372a02dc1e725e500861bb801080030bcc0098db71b8e066400880c3015a04cc6dd931101ba370c11e802100b637249338dcb07ea07c4000800b24520c3a02dc03d028e0fec3aa873b001643d411340218022004c6db81331b764c7410d8dc70332030c00a806109461bac425972d064e36e42f386bb02aa40bc2a1802109724f02010c01101ba370c11e9311002636dc0618dcb25460fd40f8853101f1004e00880c3002a01841f684a3002603746e78dbb00421f1cb90971b027e0ccc6e28dd11b7e0c1c2608dc71b96063c14a83f51f95015e2cc85648043004400983ed1ac200846df83790dce015c6e884b7219e44a4010970480af004400980dd21fd00863f3873b0022004c06e8dbb004208ec6de8dc500ae04fc6e840578022004c06e8dbb1b9e0fb400a80611ac2130425e86fd00be372c6e985dd07ea215434385c70c410086008801301ba36ec6e783ed094604fc6e884c1097a372c6e984510322008414a8dc51d52371a009c3ed0026372c2608dd100ae0ffc6e7405787da004c6e584cd1ba613046e88dc300ae36fc00880c304321fac6e784530b2a11ec240818b26461a24b9d401387da128c02d873b0f8e0d7c6e180571b7e0a24008823d21ea00546e780df08a20f5c009822705e646a202dc01500c204946e180571b7e08f41f684a30022030c05380a5002a358417986eb00b6374c26384bd1ba20fdc11680651b7a00f408c906325e6372202dc289047a004422e8021032236ec98883f509a21e0c00392310f15008600880c31b9e0fd40104057802a018498381248043477c00084d0802300846e580a1002211a40f08dd2802300846e5801100b636fc11e80a103ca36dc0cc8dc700c2064c6dc807300ae066c6e9905b1baa373c34493031b82048414496e502921cec3a090f50f46440415f88390bce09546de90d307d5079609083ec829304846e780211b96004402d8dbf047a051c9338dc8824300846e581211b8e0524260821e829300846e580a11b6e066c3068dd2824302840108dcb0332067426540a19b9e02840108dcb00ae004402d8dbf051208f4b72801500c205246e081211b9200f41fd81470eaa1cec037800b21ea3734113846305e64c0c13a41218042372c1ce81491b8201d46e780211b96015c008806102420f9498180c107c6371c153883a8243373c05080211b96004402d8dbf047a5b9423584631baa3734344806f03ca0f9c2f38121221a371a0f2c0112dca016c6df82890042372c2318dcd047a11a46e993430f3a373c2358dd50d120b0c1be81491b82018425181e51b8e084c384928e8427004402d8dbf05125b9405080211b96118c6e6806f0eb61eec6e7846b1baa1a2433141e58022016c6df82892dca02840108dcb08c63734037875b102a08f42348dd326861e746e7846b1baa1a24161837d0e16214c2b28dbb0b264fba0a4cdcf014200846e5801100b636fc144823d2dca018403681e5287e) (q (ReplayFast.packedGroup 6 0x1084b9a424b8a8a092a6e9c4512eb1374613495389b9f09b485a4dcd88d25cca1a2c2550689103629f840c9b970b3cb114dc9815e52b26e3c0372cc9371632195e496f7193c5bd4dc38a8a4f5216ac17705a90bde0b682f69b831b8cb4b4dbf8c8659a26dec0712d252c862458b209a9b0ba46a64cff8c8633fa6ddc4552b4d36e632594d09b6f1b6ca234da98c864f2266fc6eb2bd5336e3dc8cda99ab3354672855319bd358683084469abf18e431f846b2521350606c9264831714c40c54d2f809a42e268ac5450b69344e06494369a1706743858f6299fb3a6c1fb8e2c998f237c7f64cbd855208d2258c5b909ca12c265bc3bb09ea5a1263ec503289a431a62ec51b0806584a1c0c381289d310ea2f86f69857121494147d78fae408a5fcc7f90cae1ccc11547258e4a168a40ec6d707a616e411185f28e4b4abc40e45bd8b7216f43924be983920e4a5e4c35928f12ec6338918e972f046c398489fa24a227a5bfc57f2459240632782cf0cca2dea3e0c6590f8112c6480907a825f121436484f50dea575c42c88570fea1ffcb2e812f09612c2e2a09520955f1bf479d4149834a0522398c35905ca1cc2553d3210de5290e2a3909a947b046c2738e26946f04048664a258a8e5a7a510d615072526e62dc959a929b06a40ac490f89f63a3a484c3bb298e2406a3f85d0915315142d8489b89f25072447c56d29c121e608284a090ef0f0c1e4804b20b121d637384d890a73ed4092484f8b02213c29c853503521acc3914851818215fc33e884b109f1c1476d484ba48214e2421c83b01821604b30483b8afe486241ccb210832030440bc57d1e69090e15b8242902719dc92d86410c923eda3efc6e5063e5a1c19147d981e60baa3e7c4fd1a251f3631f8639054e1a123e0c8430d151eee32c80f88f73141427884fd198d1ede5bf9583199613bc685479d809e0f2222cc4591bae376a3cbc5bf2a291e4606e81d88f1f5af41d3478b89b203a4ae4478394f21dfe19e8aa08ee7088c08d82fc8ed33cb43b1c1331d911d862ef86228ebb16e410944a7894e1c7a39cc6451abd1c9e19e8aae8e1b15ec367c48b25311a4e42388332b351a463d582f08d03040c567466789d6227a332c211042a193c8a84663867a2892330c33d144118de71789e28c23577c5ca460f972e0cf4633460d983e0cf459d460b8d261c1a302c4bd25a5163e06e95fa8acb554c39b927e8a671804b0d44cb8dc215d4340871a894f0e3c1c695550e390f566f08ef086f30de41ea8a4288b7013c75a83c888b301e46eb8ebb04be3b4a21bc0cb006e401c8b5440b874e0f8a204c0ab29cd0fb659b83eb965a0f761dd8b2e87ab4d6c1bc83b5146d0de67a0935a86ef26e408080ff16b50d7e06c809886bb19ac8c7435ba38a1c7a1a9c35106b231f2199c3390f210c6e22c930c862f13442289388861f01340248184861b03bca4843058ade16ca0abc0eb02ad0bde075819f02ad0b5606c82c3808e025215fc3a707cd0aae30a86570e710a8e5958bb0852f154440b428f817e0a8414d8fb284eb5aa45b2426f8c7e0a0423393ec84af191c6ef424b8d52414a124c03104a60a9c4a642478826484a122c245047e08ec79542459e4a08f479142438cb23c84897422d8d9e53cc386923f10ea04bc43c422b88ee1a2a113c8250f4a4f1c2e9421f8cd61c7210cc66f2401084e1dd85d083e3195414141ef86ce48820f2c02f003e041a0f0c1e10202040c4b341e1937603fc5ae41df80ee119499941dd9dca04c473d418d9a5e154c6a0418b8356565a0aec1ab205d053e9fc8137027a38720a4d0710b1d051e64c863a8243069c0ae4119859e0e3207cc5b921d1029eb2b8cb680c3194c2f2405f814e04649ca86b300be018407c81490242051c08c912317f2215c81688590fea306461c9567253e30aa090c6e70dc214542c3812082931b9c36d80b88243448c42b87ff0c0a1b9c36d86c30a1204820a3c1192a010486244855d10d612c417b8fac8233017c89188590fea03e4053806102320d64a1d855d02420cf45be41218d52194c383854319fa3454ab38cde8233017c89188590fea03e40538c3918b23064ab38121185503e637380f91885029e361947100c2017c0538147014e03e6373833d16c9029e37381191ab2310c3fa80a7154e13943fa80f9100e017c2428c4f1856157489a851b0762100c63c40a78dce310c07c80a71855051e1ac82e5023613c4743411986920282030c6e900c2045a07cc4e5298d0186374811917da017c8918859100e1fd43738bdf17a21394a638bc90dd22f44324806101f255a45f440f98c921ba43738bdf17a2121403080f918f1046608c86530dd22ef4373805f224621643fa8bdf0d522f44ab3903b179104862a48653023b1aa438341198dd2045e54b834915e503e65f4840328e5029e32380618dce1b8435996212532054403040a1867e2c2a030d6770b1d017e3708b850dc2317202ec4132435016e32a890080a7114c0ce882080430ab499c40158216507a003c4530196108c28c814b0ee61dbc3ef874b080a001c03f401381aa4892008c04b1c09003e34284670c7d002e6448e7c8013191c92d4005886e4d72000c0131b6e5c74000801101ba370c1458dc7050e37041468dd505125c546df400180025b9c6e58dcf08aa113cb9d4001800a) (ReplayFast.packedGroup 6 0x19ac321821f29c231d4a85851c828b05149884805802e35eca42451d854a07dc316915e828b4abc63783ad29c60eec36c866b0c8619c410f94e118ea0a9463b851d028a527a28ec3bb1126176451c82011671051624394e10a9a208c41588050ff6146c28e833d226a100c0a281f712ae58e481d4c77982e3074243889310561fec24f8103160131d690992271b8931be63793068ce3005c9e690d1036219c437086430b8e36fc784967720864c0ca8d82d10d3131be1d68c6f0cd60d7431286e10b8e4f346df90d12c16410c1b480312a1131be667930d075a19ac63a83c3077631bc37085c71b7e4344821862d1b3a5a02637cc7507760eb43358db718f631dc36384b118de32dc8ba8c729b6f0cec6674c7598ea333e1d68c1b1826305c61083bb27c6304c335835d2432432c5ce4be9802e129c1b595572b762fa2665cccf19950eb61d686ad0d661adc35d86290c5a188cb3c86771f66204c989931d23ce192484483a7098a11a46db5353805a56529a3d4ff28dd48666098e1109ca45d460a462d8d6644842969218875b0eb4382862d0c46171c7d99043268518b61d687030e0a187c37085c70cee3ecc38e90432d010eb631690430c52550c20e83ad0c464d0e35f86d90d7a19dca5e967f214545e68bc87f8a67b306c6108b9d18321b2c65b533998264cce19e8b2e8c5b18b498e862295670cfc19d8ab2a64b19f4a70531d8b8e19dc3205311a6223042957d30d182518b6957931d0d7e428c3168706a6470cfc55c531da55e4c72990cc17067e2af298ec61f26271b84a165311867631aa986c33b18d931d619d8c74a60f304497ec33d16594bce60d92c3867a2cda95ac34118254abe15292af0e021924823964ea55f476c38386ab0c7219dc30f529181364eac0248738a50721dc8434cef8a82104cb26853899a33344adc8ceea4e3005c24896050065498629f856d0d6e1ac429a8631246149662ed86bca4a71af48d6c017235949062b685aca46315b438d522d8a8246da914c3bb18d9214620c8850a44f1724b0552258a1e1b8c95b92492781487eab6822aa42f15042098647253214e481e849302a9485629f856d09be16b2904c6772795480624c8186a3ff067c0b681d0a3fb0e1cb7b51fb802e02440f882c905a2152496b81851be6103c02d43d187a21bc28fbc0e9024d47b6b918126a3cf171c32486411f6e52f28f1c7332c021a2a8eec54d14494766943822b0a9a558a8e8c4210a35473e2759666a3973e1c11d8fac9bcf088c6f34e538c9218ea722ce53047639128e2c1011c313d261f88f48a387152c38351c189ce41ea8dfc53f256546cead08e729c3704f409b8e1a9d8f08ec76351b19c0204dc22c51a3812e05fa8c5c56927813ade08d8eb6a31313ac44f41f1812207c28c1c653175945e62dc9376a2ef1b6c37f51718b7255922dec67728f916ee2dd85bca2df139483d5167839257c28b2c6390c7e0a9cb275161a2c2304423b8c1ea2c311cc23c8c2ea2b31814b0c93fa8bab16e42ea515786de1cda2b2c5652aa6492a714c423107d2b7656e95129bd737ac7144df380e650e26f5cdf302ce05846f54b85aa7a2e145b850db8e0616b2701c45521b503260648e0b01ae380a064c0c901963eea8aac283128544b619e8aa488c7118cb3a90609a131c6c1bd447f9a1211fa892c33d166114b629684652241446622f83da8f6b1bac26c916f0d761ed277fc44f084611ec684d12d01011ed6a348d0886c306541b083390f6a1dac0a64de58d7a12462498491006537867ff86891f790f566f083d51bca109c77f51158e3a164252cc4e509ea2962888c4550d121202886c5c11df21f322f9cf0b2c9217922eac829106a175411d85f2a20310f493250ff86820cf44b450fb9dba1c8287ac6490b96093c31d50f3a04e18ea876cdd324c2490a874c0752569415e03591769aa306a478a4d03998233e41dc8d02970b2e142ae8b649a6734cc6a84cdd8aa2153c66e4f219e42415a4a0c34b0692250286fc48b09ad42e622a945aa16b5b04000509b8e3a555438f5077a0ee05fa83ec17f030e150c9355077a8060482836c06d050e1f2a22bc457230657b2835c3bb299a084a3e9c4e320fa1f4c20050558b7242fa826c6e50ada1c7a004c413001141261b68682a08b102c30a41f9849e172c0fc503ba07655f45ab503b8a0213dc59750238dc60e7471783e4a03f3b5442c500788ee1a3a7e5cca318453ed627a90aa9f6719dc92d4fa78b7e01827d0c46708393df60d1835a9ec708f41bc4f5b8ae65b6270fc1371c3d3d06038827a9e6726fc27c89ac9e575b3c4df80ff16c13c961d292b11dc65a3a791cb0509f22c02790cfd122dd3be633d925a9de30b2434c4b9f95ca25b40828b9e866701442f191b2819f033c1994edb81fe04045824ed58fea42aa769c0d903a126f64de810101fe2d7a75dc2db04f53aa67548b0c9d6713ec27b8cbe92c72df44b181bb16453aa619d8b22931f30f44c7810516210a4614a82911f113a6e9c38569231a16c2743c4bd249e4ada737c66b2d6538e69fe833d0696263a717c583262514be079852e930b2614716cb07068225724c2c34b067a261270ec33d1861204e2e38812895f138c2574e0f88ba5d3a6efc6df2c61376e036966e9baf115487648dd8c86515a001c1950005115e22b88dc9bab))) (q (ReplayFast.packedGroup 6 0x90489753ef8db219ac10f94e103624fb6327866b24222012548c3491521227e275889ea7ab2ba463ac33d1739147628e8c7492df25bc1a58ae8a7a3333c4bf53cd8e0a0a0a9e5c1a102554f2605680bd03a14f1e02592dea783160c0604eadabb23ca409b8eaca77f07f40ff8b369ea3146422b4f4d870e426a7a2c13702663d147a88f4ca757037c9814e098dfa0e4a703d3ab1c12108c2108e069c133f842138e08a757382c7f984251fc54e9e4529302a73715dc38f5201a40206124eac9d513d94e5638f95350e394e461c895e107254e261b4926c93ab080c4ea5385835a1372865d0cb14294ddeb5e840aa08b1adc35d9044a6bf097c4ea535b85c20d2c4b753598696269295ad2b513414d5616993548acb37042b253559c4249fcada47358696267a333d4070e6a199a9a1d34306960d3453c534392ae0d244a248518a8e2142874c11b1de9005e00b90e89be7005c6f947b5802e1ed299ec0172aad379600b8de48923005c2484d2f802e34ba84dc0172135357e00b8d5e9073005c41c4843802e210a253c017094d077e00b81de861b005c1865095802e425210cc0170431159600b85648023005c008533b802e57fa010c01700414cd600b94108f1b005c3c64fc1802e3f02999c0172cc14c8e00b939aa63b005cadd5303802e554a97ec0172ab949fe00b927ea587005caaa4b21802e2c82702c0171c0949ee00b927a9937005c64d526d802e57ba930c0172b61490600b93bea303005c8c05225802e4cd290ac017260545fe00b933aa127005c8bf505b802e49b20e2c01703893c9e00b905a9c43005c84940c1802e0302019c017006536b64d5834b167933667448e91095a388263bc5c92ae5227e2a7889e956715b494c4995ad9626541a58b1690a3005cae3484f8a1e36b20a2c145242912c659c834b1351091e1dd899e828b12c40a290a7048d10362bd8f26848f051420684b1048e150cb5d8ab2848f10346678c77096231e466c41f7802e19343359211082621440fb884f290907de326866b0826091c12b81f70d620a9410f4c7798ee4856667840ca263418430a4c77a7c612c40a2854318ee122c371857b279a4f0c8a58f35024a4f0263bc40d18ee051425893e3081a367405c85090a860f0c32787071b5a0cf41f650a7802e150c335864324224acc3548b7f043e554c80bc2d30d3136762b6923890a3005c05f80ad017a2142678c66b0ada48c4930919d0d661b946e292e12c3d12c62588629028a15046108cd998ee1032473c4130a71200618396188963103499990a7226218a42068145096215ec2bf85812586367482884df1002405c48286d917d24c8a400c54d077653fc40088e719b2531c3fc88290426224c2db935919e20f3c33b94bd244a4d0a473d4ff103220041dd854d0db21afc473921519ae1fe44148213112616dc9ac8ce90cee0f3c85194bd2d02489629688129b3b0f0c1948d9d0f6e142c09592fd0776489477a811b19b112c631484b1081a05147938ccea44b0cf44738b349e4f53842a191252bf912c625891310c52429c793840ca02f0d044cf4f27a7864feca7083c30f6e142cb0c90510c460e142ff8f2707764bf2793cef52026405c8078f471e4d449631591daa14f44c4314840d028a15b4853923906822682853c88f09be4b0c97e853f1b6e449436c856d0e3e0d3c9e194c70fe61eb46ce82e5214d4856a63928719ad44c6314840d028a1afc19d8ab3068226542a192ce95430ec4488488f8a7e4902258d2c3081b051420684b1161612c420693e3142a05146098c1b18222c04100888f18320eec50a85d9104620ac41787fb2b4a30542bd93c315422e7260fc6a104252a86a7093cd0cae26e460e488f8cd6223a258c40d1826306c0a28c1f096230442a08b0118420d245504c218caa476a258c4b1183213dc473c3bb254e206442292872af608aa258c3bb0ada14fc6db9241182a137c83d87f91052224cb3c8c1c881b10342588b0106922a8463c869b869625fa258c145183610349f18c211826304434d8c13077630842b6853f279a4f0c60e84b1182a489491b469b983238442e8c3bb196e1a6c34e93910ba110366108c1b028a307c8989215081a2e741b393c3231e15342b6857b0cae30647088c150d92447c37881b510be4e9c1c8440d8a82304c47386cb16021bcc1a488591542209432a834b0e0e25fc048840d183252ac35088271429103600b86a90d5a15b42068dc32cc148568988c21183e304c60d8145078630441dd9215278615b42bd8c191c22142423b9012a42b308460d933d173a1b2c90a928ba9fe4a2a988c4fd268d4c361948367231e1a541c65307840250ca6dfc4031b7d31e69f98d630c9a4da2290c09118f206142018520a55f36fc31252278b8e546a898d13117f548662a493a8828b0514868cc771129432e19e89ec9b6f141c91b4d9d867a2ba263bc33f067a29e244acaa106922c020a2c8950d7e05149f98c77199f0cf4a5c4c778d7e4fcc637c97f06962c0244ad33927c6051463b8895028a4f8c63b833d16660d0419e833f028a121c45d8a7912ae195404893f30d5231bca558b3498df005c6374c779842005c60b848711ce2c041a4834b154225fc32a809127e652ac3548c1918df07349d980a9017a15dcb3043ad8caa0244140414598de0eb40a286d90d7e) (q (ReplayFast.packedGroup 6 0x323e0a28b3e990b32141dd8c8e983f13fc64b907f20511d36229874c8d431a8424f42ef983e0bba272c4e525151486855913501fa1482a89c07500e20a02a84c4f9167548a61db9228a40f0cf45fe4fc38ca63f0a5b2d20721265a2c06044eb96ca2d4c2758b5698bb153c62e4b9b95ce0cf45cd550188f23fdaa79c223164929de1a5893493a7274c51681ff14ed4f062c293c0a9d704040818956a34704ac973961d2c5d38be09592e72c3a02a40d091a28c1338bc304539b8b7e4e6a80bc64d202d174627a85d0a223035c8885023a046571202bc45300ad3ebe0f38fae875711941d5509981aa4262a27c6b5289d38be3718e2e8a5f0c4c29754e782f2042a137c26f0c751d36068874ca1730a3485c4839891620e218bc3f5062d10de2118436a9cb034cb8640138322004a02bc19100ad3ebe00e8fae87570eacb9f4007832e001aa71c0d92ce542660c89670a08b192484c486389fa141463644f189e2139443144f189e230d280cc6b320893f268098fc90d124062a27c6bb289e587a1e5c04f0795536e32b83d0a9b30e8cab854d187720edc6124d1380d2344aa66c08900a93df67be871ea7af2d7419e8c3ca7a3492c2c19302a25b44b453e833f160944b61a4912c995f0d645834c9f96ce0d0c64f4c9199222d62290c3b10a412c9e6578c0b164d32be19d93d696fb32bc1a18b7c980f4f44603833d16450546054815085bb0a7ca9b427384e60b72a5cc1a1071d48862b89221070a16caa39ca490d7924f6a3994b91279531e4fb84f513e1444ea63911317a1531e27a84eb179d2fbe5f784f517ad52e619f8952a96b0d2c4975471869653625b2c4f509ca2d9249fc34b28e224faa56c1b90b4552ae5c084f516b9332e36486cb17c1266e66594e5133534cea5a8d32a95306bc0d6871ea93f16148de5491a9522c92a44c33d068630229eac33d0686301a930cc510a9e3112889c4e517bd3c1e32793d51b9537d66e08565015207249304dedacbe37b46fa8f069a6b1cdc93f924a9a1b536c68648038d96200a0c6c18d0aa234d2491c34b0692248a68dcd1b12460d244924ab1a2262ac2547ca8f067e0cf45394a8f951e0d245725485805e1234ae4547997e613d45ed53b183860e440d881ad09b52aa65548b0d067e2a1254fc0ab015202b40e4837b21290d1654f8345276229da685c4611a1551d627e89b4a8e70d341a08a74a8e30d24a7b546f867a3072a2fd3d504f92a1e5558a86a8b7036413f544f8ada513a8e0c33125352c468e08b10a8af2be45d3c33d174d513e6a8871e96232a2419f8b1095372a6c19f8ba69b8748842b88dc32605513689a8b76a88f04140004c8d8dde32321efc6ef07bd50fe0e188f495530cf41a48aa893bf277c1a489f8a87303a4b815437817654baa19c575018150b6af391ef0cfa1072a11c08b088d507698e9550a82b01240268186a8230db433a93e6950f2a1c19f8b0e95570d2419e8aaaa3830d24b204a57a26a470452b54078dea21643fa87a528ea0bc2a02c33d143103be07788e4a1af02ec05482d88cc7198c4fe493793fa0d2c49b4a5994b2435a08ac6c10b8204520a3d361028d328e6568ca2a7ff19b49f553fd963a0cec58353f78462326498d53f1815602529ead4cf04fd297694b8a5ca737170c790436f8dca0dbc9cd53d186760d0c58653b78a7e1c1a96ac01b012d34ce6998d3e82a3070c2a18151276d205e2458816a3bb070c1c749d1a3ba0cf41a489d0a56f32a492796bea3bb27a419f89cca26302a4ac04d1b86820d344e84d0d9a1a346a86bca4b09d629320dbc0ff036e38da86ac1331dc9244e6b18912a19b1c142da50838d8a154484150c989fa13c45a947cf89e21f3a62cc33d18b13f2e9e1846d231d37862a9812e8ad315a4a754cd7867a3182667c28b00a5332e1a3834b1645328e074846e98df03a41914c239a9a430a60dc36501812fee6f08ff69787332c65c4bab88ee330251bc4fd146d22560d190d703a50f7e1ef93d106820f7c6374871a5a63b9a435c56921bd173e87b929b25aa06c491c43df975652242e793e327aa2e741ef835921aa195c19f833d2a1629e21efc5cf27c62eac9ea8b9d2176215c81686cb028a306c6098c1907be2f0c1a7886b10e254ec2a68c15182e150c95b815121b24b542e88c11275a22521efcc19182642ec430881f036a575c954854d0aa6305c60a8543256e122c1ef8ca89793137c5214baba7c6173c9ea8b9d175607342a38bc909be16d25e4d5bf21912eae0e6814517560d3c5e1c8f511292eae5e195bf10d52e760a2913c8e53106c31c44d599aa15442ae8cd687bf144c92484db09aa0f7c95845cf94c205149f190d10b9e333c19e8b3f165e2cdc59d8ae90d8a0d645ce928b179243543948b2d1672195c0048b32973b137c5d5954c8e53121c362928b10d64334596855101fa02446958b348b9f43449f181451836304c5ce8b0118461b441a582e1224625fc42c88570b9e305c39484df09ca384460a856914491ca694592a718220ec404893828b9f201c243872905de173c1d883bb044e304407e85209787137c7088c2317574774a1d45218a9214821a9c6790cf603021a8c35117560d441a98bfa86a33f2c1a88ca317853cfe77681331e7d44be898925a90cf24ac1a589ec874f0e9c433451d8cd6190c28e821e8483) (ReplayFast.packedGroup 6 0x27a2218c739076219143608431276e263c7a1834b067a13e44bf498f8d961bcc42c87f506963d0c19e9135130d252e89a894a88631b2c379885f0e661bbc31395210c8a17043608fa9276e577c218950921923c8ca5d83410cae25649cf895688631ce436586f310b21fd41d8931f0862263c5ae44318d961bcc42c87e10c8a10c49e7531f968244d45a2443188ea10c27d4c73907621bcc42c94710fea191436093b712b644d4540ca81069a257a43cc7f513e227b449284f9276e21e27afd4f714e510c637784309c2b11e47d4823f047a3d7a218d31f05620a0c03c8e15086158561988bfeac0b0cf44945601869624caaffc66b2bcd57ee23a9547166957deab79354abe33ddc11f8fbc9f9f071c7e755ef839e08624a0c941127951c627e895ba8e2256aa84d50916b957ae4b5901d137d52feab6903888ff032c23f4a49891e292276ec66b1dba0e7c81c4a498dc62924a5f4edd8cd63b7481c55e58af6482243cd13510f227d2498c931226a24ba4c7c4a1226a263c19e8b76ab03191439c85c12abe41e4700867f2b02094ca0755e1906e08ac309c4030c25577e2ff904320711ca6043808d06a61ca2757c50509fa334a515ceaf145528667bb823b047e3e6c7de86952d61285650c8a15143a576627c9134abaf13f494554a38a7e14da9b7cb8326dd3dbea518f6e9c03579c81c8253017e4faa4eeca591c0227844ee921f13ad3d167a283d4aba70adc7b64ebb80ea01c405280b11d7555b6b5b95b0a42719acab69212ab8f3e3c68d5533815254caaddd2b127ea18f2adcd5b10e41278e49c8a4700f6278aadac66b0dc251f62e3912e900b171c33b906928f9099615b82648e2f193c38b87191009316e62d8c3f09c2312aab0c30f2ac156c633f867d018156a63fa95a7903221148ec4273809209ca5b2c64f16c94da63219368a8eb0da434145038a0651d29b9c6cb05ca4dca778c64f1de1162637086490cee3ecc904871d08ca0dac2c44a21836a28828d9d1b30c515696b0c812b034223d23c4c4890f11296652c8a6914be138452955978cd61704af38da9265252741294aa7856e2a9a0aac36b02a94eae9d58390a38b088c08d91c4a43f487cb6255758cee5a3c9049575049a565a67dc48b297d334667d8cd0aaef19acabb821eab43119c38d43af875e00ca4d8c47908ea26c2acfc63f0c7219fc99443218dca0c84b81871eab3718141ad55978aee0dc20d4d21d035156562898c8918ad560e0d1871e8e47094c84480bb017e19fc88a8722ab03007c00e867f0cfa094c20e863eaafb18ec31e85c9083906a6870871e82b305640d49754861b00cc18680e909ad3cd62c08f34882f105cabdc67d0c7155de906871a9bf337e40998de889a300ec2684e43a16a390a1d9c3a3076555ce389960b0c7143be10c863a875f12441d74729a1de01d48d68729006555b6292871a9dbb582c20e8721017a3b72a78c5b90be133be23687cc8a3b19ac28e871a956715b45598cef29e155a63239032aacb44d4562542189be136c66d4f49a8420fec7a44eb1827e04dc75855639d3a04c41ea5555a562471c31c4237817e08da22cc13108b12cae958955d134f00c459542479342091c4d354fb83ca1e72a5bc0bd2aa149461e984ef1fdd3416094814e9a0302fca5b4c4d891a53ea2e9d2c10ba509262e4824924a1300605580ad0d092cae2e48cfe86a3237c1a842a3989a0a8c1ac8b2b180106360c69554875f106c1d74cfb99f6349c1da83b91a0933ee1db83b919f5330e6808cc2aabb0f949fa92b1017e5b3267fc64319fe18e289cc6e30cfa56a26a3d1391a8d3c7e0cd8f1eaaaf1ad435d81b127091f0636687c0a4a3104490d4d379a6e14da6a4c41924a1105640b8415164106360c68d490a9e34f2aaac18d1aa93f1e232871a9f47192c2f2490580ee01c470389049d33178c3124a5d9f463a621feca5d07fa0ffc7e3542b8356136a802c5730ade3882797d42b04763cba70bd00907f640122fcc5f91c2d41ce37390730f15357e2e086451abd554e95893f5207155469f587cc9d3b3a74acf8e8aaa73069488b5537a0fa0e42985d30b1e0133ae78181311d45330e67a8cc308ee33aaa9ac549078537b632585c50bc937ae6f5823b1bd954be830932d20715486b1a85332bcd105620a80c0aa2b0a7c16c54b39f3604dc76448e191c25452062d7410eaa0314705540f8e7238148f74fa387fe0ff47d152ff9f2a0fd47cc527f801e18ea8d9d0610bfe40e2894c0dd296543be31d863d00ee46b27e9d12925fe0e427c7cf8f047608f47b64f8f9f1e08fc7b04f859f0a0fd47c14f7fa81e08ec1fd8f7e9f0f3e1c11f8fd29f9f073c93f4f759eea08f48d94f759cc204c47684a6f878633f252ed67b1f9d29465338a5114ba29ba7b9cf7307ea3dd274ccfa507f63eaa10bc5e3042d33b67ac8dff04b63e2266ec3f71d31102e301840a99ab02ac05d81d2998f074c05d82d889ab135466a8cdd19d9237e66388df21dd50be1fb942eaa3f4b8c99694e0aa375864969871eaa2b54547f24a07940e046c525482f905e1fca683c4731a0d443e05f910e8d1f55dc347491992323fe2a8ac3f11fdd3f767ee8322a9df11d483f47d3876a1f4a349c693045541ae2dc906aa0ff0ed41e987d29ed757f49588f6aa05353bc3794ff59fea16ca64bc6e52461)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41e447285130762170432286c10a961bdc42f8733127a0ac41c482cd24ca11bc97883010606120c89786570d1a38e2241d6b709ae21d4292857d1abd11be42c87f50a96120c295849b08de26d44d7892d13750c2621583088cf71914360870700be225c30b873920f223940d986ef0cf6150c151467b8dd2185c39c85132abe170432286c12522152c49891b3244e195c33d860104a618fc29492f10606315c0da9349128b3e3c4ee4931a1d6122c18191652d92135a44bc7390dde06cc289955f0b82191431381470dde24c49b795c6836706cc32286c12b9e017c44b8945276e1bc4aef942f09fa4ad24a2c05f0dde06cc44b84df0c8a1b04ae785c10e725adc3138cdb0dd251c43838945276e0e2416695df129618e430a96c9061650824a5cd4306a5225e32286c12b9e0c2411041b380be5adc44b82ab0dde06cc32287390d82573c43c82cd0b824edc13783f92d6e0aac18487070212189c83c86e92bbe056c4a58365070e0d4c30a917b0029252e1c781c70b56169c1a98e7d26c63464b6789be90f30a0c6a0839285570d9c8c78fcb06de5074ad841b380be191436095cf112e0c2439c85c1276e09bc1d886ef0c4e1ba44a283f907060e2416681b30dee21643fa8879067a28520d9c73920f2056c37786272bbe0ec42e096b700be1bdc42c87f503660c049788483093640520d9c6e902161bbc30a8deb06a657ac155854d036616cc091850e928b573c49ec2831a82012c485c39105fe48ba184c5c10e721b045bd8d41009611c447a8db905fe0c241d144a786ce1b9425348978442191436087390dde4edc151c5c10c8a189caaf8e010cf219ec9f582530c7d0886a4e87390c8a1b042e093b726de458c67f405f8546088437786450e7217041d8894b1432017c137824d1586225c48586f715062b1244bcbd717de225c5f5405f9432017c11086ef1262548431385bd8b82577c2de405f85461ce41d8894b0dde08844988a9b127a0a8c39c83b11296286437782211262548454d86c522461bbc4858627158e577c1a4805e927b51e45f98bcd125a1bda151c7390762088449e85c10ca6256c15186cb0dde2514137824d15862ae437949a9950226a2561c73908563b740124ab99586198c19e8ab8958f5534562c8590fea519498f892d10092b0e4fe89ef125a27da50cca1904412ae650f892d142d2866360897f8c8a504a4adc93d22ba08824a2c95b127b0a8c4e8405f8b8216f402f892d158a2b2c55c84792105017e02f8abf158e536c30a46f18dde189a151c94504420a8c8ae94190d961bc44bf8221127a25148ae873907620a8c50c8a83867a2a0642c87f5150224b4614913518492a0662791351871286636586f110b21fd41d8833d135127b60bf8269072126a66299135187925fe4ad8944902f205ca2985431a9220e498e824d04f9256e7e18220928b088449e89470e720ec432282a30d82256ca09894492b70d24b0449458d961bc41a488590fea25144ad892d2aca2b0a4adcad1226a2b6a4a2cad7159924f611086ef127a185ca4e82330c961ce42e0842b004a0cb45ff8fc317323b7249ec2210dde24c6acb8024900b51345ae46e794f60cfc58142a3928a1bbc498873907621b2c4a5893d0de621643fa954d0dde0cb439c83b10b825484360849b20f6120c31390792abe0bac40286bd06e61b9c1518f6e929708844a3c6452be525163778931065a1bbc2e08221004a19ac39c86450c720e7cb0686172192143c50c49318e720ec432286cb04421b0437795cf126210ac49ecb5d16822d5c49686f29263191411086c12b9e1bbcaa689308143028454149318dde088421586450d82573c39c83b10d961bc442c87f5226a504c5bb931f16e224b642f873310b21f84af0442b8c8a1b0401294130cd6542cac0422188560884a4e893d125a185c9f28931125d24b61a5892c92630b3c498493d8442256a496c42b044252749f289f1128a256a110c92d044210ac30b949d04664f94377893d059e0d2cb0a8926927b24b4110893e925b088421589e7293a4f944a28f5e84431b2c9f2842b293a088449695450de221643f0893d16f601e44a289ef13ee40444f64945859e185c498c2330dde5852496c2210d9610ac9f286c10e720ec449694710de221643fa9135237e2a02496c2cf16f6372c12692651a8202a49b490e484430884365842b0c2e527411993e512621bc442c87f506962514496892b076a40724a2ce15059e2ffc82e8f8e926313e427a935884434f94215949d128a185c1108930928b57fc9b482cf1705088627c834b135224ac799822112fd24c69f2842b0d961bc442c834b0fea185ca4e82330c961b0437793b7128a0b3cb0a892d12560ed44984945869225144a583b5128d38560319342931b0cf44c64c1f869625c25c0c34d14e52cee19e8c249297256c1a58349276e252a215cb3b085625b61a5833d12d92cee215896792a20d045724431899619dc3708fb324624faa215c6ef0c4e1ce483c955f0c8a1704360843105d610ac4b386ef01721b9c35e848b2385259e36586f30e7221643fa83b1203a3d0a215c4310d961bcc42f87d510b21fd43f086ef0c4e179c39c83b12a9a38545c08b3b12ce2d345ae8c1f08e645bc250913502ce10049a7842a9c2b1bbc218954d2a423c8c9e78e1512c13c8e492898f8682) (ReplayFast.packedGroup 6 0xd2c552834114fa07ec55c86f310b220942ec83bb1c7d2ae63658ae4954b29f40fd8ab912da1b2c5524ab992a21b2c53e81fb154b1bcc42c88250bb20edc1ef431d8d6e0c7254dc66b22e9139636484e49513407c85d4a838776127a540c6e506de4fb253ec4ff27c929ee28a904294c7190c78496352b69295e32180bb054a43ba515c3b719991296a3584a50bdd286627e95cc82a3491c9588150814332c40504415805610524dac6bf1899172632289b4882f172420b43ab8d6e0eaa50ac0a52839277629f8e9a8ea30a6468540d581aa1d424ecc2cf1e0d26fe14f91fc80c3018493849bba3ce496a4dac0bf221926a60c1818701d649aa394c6b3176513fe27f872893271bbc310498b8a1a368a34fc1c9128913fe01a84ff0d3e1bbc338d0a70ce2189234fc69f0e51252e4a593e893030d04492493d8cd6542a34fc4ff0cd6542c4a0468d86965812171c2e105c6280a27fc93d0d1a13fc19e8c33145231041009347027a1a7a4adc34b067a264a49ec68d09fe00d466b4817867a285a346c7290d1a13fc4ad893d0c9e2604167912310ae40b4377898b102e26a444b833d185126a68918857205a2164177833d112e30da40bcdcb049a193ca2992db059e504c40b86ab0172143446e8da301820cc41b2943e93171a3427f895b127a260467b912310b20bbc6a949818d1a256c32784ff127a4b6c167912310ae40b401a86ef19ce316444b866113020cf46284981902e504c2868d99047e361a177c82505dd25ae19e834b1301256e27f895b12d61b1459d84fd02060cf4a038201142d25ae4ad84ff26223d0a4adc4ff006a252e19e834b131513fe27f8035171a2d449888b6090b725ac1a08b1489ff13fc394c0352c8d13fe346872910b624f496d82cf0c9e448c42b902d09fe2d045a38de11686205c44b8b4489ff1a34394885b127a448c430881f10be1f5442c87e1104a1b144a585d109fe2cba4a5d5d716ad25161988392927b0b3c88d834f2b7e50ea498cb0f12170d044b24897a9ba3afa42dc7b91c7e226c9e747b992b20d045814729806a27e40318b368d1b1a3455844ffa0aa13fa346d12310b2225c01a868d06921ca41a4912310b2209419e82010bb22a941dd8aa28d1b448c42c88250d8a242c34687b913de216c4f847b9a246216419f882527422c141dd86e68d1b242c89188590d1a1ee2485c6c514f6575c53e4897806a2aa227fc4ff2a3211cc1db85510aa610a49a7840090d70804544468d83fe1a3242dccb707762b742ec47b9a246216468d89df0e520d244f889ef179253fa394c82513ae27344ec82ef87760bba346c82506921764346959316811a36adb83dc8ad30cc41c6446f8dde1892154c23505520e32218c949069a24d2182d6bd27b9018603980770a71017e6a08ff524c900d63468897006a1bbc02f86530b7e018483c8617086219dc7d9931b073e4ab4ab883052bca0a0c8b993ea860b142419a80b92baa4b340a7405f8d1a225c2df80612abe41e401a86171d76017c377846f09be1ee42b495df066a23947578c8912620c149f590390cae180442d83750a9a0d3c5d045698c2e194c3dc84df1d7616fc03086e90d821bbc24588e51912491c9c3856910d63d6c792924f049a1ca245bc33d09e111be01a86ef0d1a185c2df889700c241e41d88ebb00be1ba437b88590fea0cd4472890b2bbe11bc82288b70a8e24c4900850f255a09a481c95f10c02298c52b8a2b206122de37b86ef116d24c6aef90790a8e480404692ad010e4d3481c8cdf06a51ca62a18729030e3b0c14148b7916e2b1a485c8971f8611ba482c8df120922de19e890a8d1b017c34686ef0e7222dc313490b90b21fd44d448b78b82191437286c1282257fc33586390e365b2429696b92c9d225e01a834490f3032c77f468d88de1bbc01286268cf70cec58c452ba73e5624294c657116d120e2e086450c7e4ffcaf341518dd614fc0a88e870ad111be01a93e48857475c2968638860b4f24182431d8c5a18e2184c8c90be50c060d0831c854733f4868426f99665c0c18e41b38af64f0a0a8c53f231500d637781b3191206cc39c85c12d6e191402f86c10dde557c83c830102a2095418486270546057ca29842b1732504c137826908de070c383838702e21e341a98513089a59dc31c8e05006a38347fb8fff1fb63c747fe80cb00fa0a6482b874488df41e44729077283d10ae32294530e725adc14192ad20720d4c0e19606854705443228739060206cc2e096b705460b3408486ef0a262e64aea90712326053a151c7390c8a21e20a8c73920f2557c2e086450dde11bc2158151173244a416c82a301b6500c5c193db0c7d0546377846f08561ce415186ef0366144c23783010dde10ac31381510a86057c39c90792abe5adc1be88e52ad6120c0e4816f06a6579c7db916c89071ce40c3838b00964224a07446f8c8a1b0438388970c2e4a4439c81090602557c0d985c10c8a017c36086ef0a9611bc8948b83071e18fc29491f1283d11be32285c10c2e1ce4aaf838d072642240da863f2bce5b242948657004618042898de312890c0639c90790366017c377851311ca19ec184862706025ae437487390b8219142a1826f08de0e24134907718ad11be39c86450d820a0c04694e312150c0632286c10e0e19ec39c81b300be1bbc18486270dd2)) (q (ReplayFast.packedGroup 6 0x23d2702d46f1671380606c94ce956f0a2411c8e92945b1af42ee900c93a7274c5168b2303fa2ada6a3d24902fd34ee2608128959f1b643028e0527f5293e5678a4f16b127565bb89d497df2fbc7004d339a8e34cc69d4e658cd21892116c4e10aa612141164e3fa6ee0f8a716cba9067a2bea54eca9d06922bea70fcd992b7a3baa70ac4272096075a706c0ab01520dc2702c1ad2b3514a642c8857100e40b42944de38886469c0c080929bbb17fc9964dc391924c226ccc44f084221726afd35320c5355e13c95609a8f34cc6a344a98952384c11f823d1d71354e0d181a527f5111609e8445026e386269bc0bb1a6d315e6ee8c569a93139c2768a4c8953384c2548ec71d79350e7588f3e9a6f02a416d4d199cce04c476b4d0ba10214cc34c417582ea04f470f4cff8f2202ec67f4d07ac6a420413d4d03a7ba107267fc0dd05b51f3689087cc857f33f437d82be99ef0a7c8514cbb997a586c8514a31aac62edc518899f197233048e28cba99eb088c08d8e1899df1b7c37f4c7b9e360fd478c41b798f626ac0db8b3c99cf3a047344c6f83ca041c64d8c6e99af4b8c996871a84df1b941b3826f27852c263598b088eaf11b43ab445d9f2a11747ce40fb81f6494a661d28f226e09fa65bc4650b1932ce3299361046258a4055945e99630e1c65245c58ca6171410585e4994b516ca2f4c598aa242c48554c538a823082628d2a9215e42aa5abc6eb16ad313e27492be989b1afc9f94c3988ee2f32614c64b2c523ebc1184c238b8249fa607d32921dd2fbe319863519492fae2a881e6979b154c0f3c59d257a51aa0a3c1e7028d2f2620c96cc86030c041c7456784624d4c2b34bb39c0a111a569c6970c410d1e517834712712b463748ad0944f24e41a08a26929f2b4c082894e9743244402d83b10806512a5bbc20103fe29e2510c54d09b527864228a210b451756a2485d50ff121ae5bb886b13c12dde0ff820313f92d1e00090b504be3992180c301168d2dc625b91f0864300b4173832096af0ba4a314b47981e552259dccad1a6d2c561b291dc96131adc35d8c22960b0ee45a04ae589f640723ebc3b70fae41524c8d0ff16260d2c4c847278e4e2a2c19f8b128e4f0d2439348e78a82239a56dc473252d28ae2e68d03077628aa56bccc31aae341c67a41aba532095c02e9621226206ac00b4ad1a9da03a486149d38b9a274a566c35326012b2e1278060958f01d4038827e850301cc03a807127020a02562d68f0c7e19e4890483187720edc63f44a5906221bc25248f980ea3d02047c8f90d3e0f7c2e68ac50122191c0f8808f0cc92b166b193f2811f15240479444956709349d64a9f8826191c9414a57a05e54b251bccef0c711046208803292cf5224a4848f980aa0d12030c54322960182421c5131912368a338c57f2ab1173e0ef95a080ab0f7c33886ef0b9a259c02a8655211615249be81830386072452b88432605060e2a48655211640fc04892d7030603ac51b926b04ae1c6494c405592ce0f7c33885490b9a01540e181c9271e23e408e8f4d266a591a2cdc59b1e3e3a9a2cdc193032e3ba202ac6ef128a1734108896714e2173c1ef86710a921bbc1c188f90e0e35f46bf8add0b36022484790c500aa262e07588e48b371524383838306d24e9c16c8dc11b42166c4c548f98ce21bbc2e688f8946f047438f81ab205e14c4223496787be19c42a48a3712ce2a7c1c393ad03e24fcc86c81e9061e497254fca370dde173452bc331023218a24b3c3df0ce228dc3778967012215240c182cf11ea43649d64a378dde259c1ef86710c8e422cb6386ef153e295c51b856905962acc0ef92c30c712ace1ef86710dde191c8458a57146e505a52bc3df0ce2191c84596c7153e17342e782110a924acc5598a5706f6070c8a18da51afa35fc56e85991b412b0e2cc8adc956719c41ef864721165b1c54f86ef0ad229c40e182192d5e3882538c6ef282d173e1ef86710a9207342e78a7107be1bbc91c856d0aea15dca578089274e4702538c091030648e40d593b3039a152404881830caa14c482c4a3783620dec15282ad2601173e1ef86ef0662173a4c3c03128b1259e2e686288ce319c434fc5cd2c8d19c61ef86ef0b9a19c41ef86ef0b9a13fc4ad9375059e15a434f910f2a160084538495b842213fa421c6472b625aba1efc3df27c91ee632386690d32358c48a47899e1a257a1efc9410f120f7c365896687bf0f7c3dc85cd0de621643fa884306960cf44c3814490872164412884307621764100868c87bf0f7c4ad497b869625ea4afc6550a82104c91686ad0d5614d493482570356508c10c478992be1e242e689611c7e13d462183b90289210e32a8541082648b49c1937d0d521aac045863f049a210a4afc3df10b51e263dc931907be216c4af8ab312ce38fc36586f310b238b42428a370236254c3c49373069e4c4a4afd1391b851e264a9895112be25944ae82e50f112ae619881188a533afc29493ae87bf1ee456185cd158a0f7a4c3c9871572260a562d12310b22b1419e8e3f14324ee2562c6c5158a0d2c76d8e3f224e2c22562c6c512a6261ca47898292cf25b44b34ac3a45a1ab4355877184ae4a6432b87708f7317343dc4ab987725762552c1c72bdd25ae96d950b023211c433681cf00411ee63dc8aa512d51ee63dc8aa5954a) (q (ReplayFast.packedGroup 6 0x1f9c28a847b083e108c2fc438b9f320e2c1ff8f9a8bf3410c7cb438ba5fe02b41c585ff15950e2e97f80ad1b1233746778f930b160e7493385e70bf2180c2608ec907163e2c06e876887173e747cf8f99018602a405580a505621a2468d8dff0096036464d8f2d1a120e2c7c8927312061d4268dcf991f3e1a241468f9d08aa030c034972f27bd33be1fd8f9899bb3e6497f928d07f63e4a66cc39f0c6a0f1c7c485e325da3d62659c0231f29323e9948f88990f0964631c6351f11300e47293a497231da409c84bd287239522f6cf2d0ed204e472a91f7094613042f68f9496f301fc0af933e966f47dc72a4acb9f324bfc1fd858b1f252a2e796876902721e1c72a4a338db25384906871c84830adc0ff824080b7104c02d49c98d56095a248c491190e00ca4e2c6fd0f6e3e3a4d9d55f0b8926b632482832376023456549ab811a0a0a02ed0870b820174127929f078212424d1c92f01fe27c24ccd215002e4452192cc9b0649253e30e802490c71524b5c474d817a15d487d44098812318a350c1b91db917262eb87fb0d41109695c953a88130cf45c843f387e616b42a3936b19de1024085814e88134f2c2d943f38e9a0fcc2d6853f0a8a151c38282050b66102421286190b82453c37d834d2c36172493f863502164f2c4318b31129e38042f18a30929f12a443348638b66151c2a2870519fa35042f1828300c6346a2e4c5c1017e17241539551083a329486987388e9b16cc86d894e884b16b42a283c30812151c38285b319fa10944ca934307120e14652810b2c6a267c1e18e831cae3d8c73544258b5a15141e18cfd0a8e14fc1f98409084a1c142d989952686071c0e78389158e329415386352c6a030422692b50e9a2ccc1a589a28e9b042c1e194eb0e9a091c1a58b2d07762cda3a6ce6d1cb23a347488e8b1d120a2c06b823d0aba067403791de884b26b41a58c8e88130fcc2d685450a8e08142d990db217a4f242048685129e18641e1842487e716b42a290db0b66253c2a393fb20a20e1438283f288d729bc0a243f387e6109667e899487e741448a78d410786178c8aa434d89a6136c24791a8840b1a541a685ad0a8e53e41028a7d0b660fcc552899487e71c1403a801900ee2b1c8dc434d8b5a151ca7c820514fa25a42d982050dde0d340e783f314320d0c431434d8b6653e42d68547040a0d3467e874d08d61a543778021084a0e344cc474d8dde13e49988425954a0cd21f9c33526610d3600c802b078a1092102c5ad0a8e53e42d990db040a0d341f9874d133f267c4ab8101165d267ea7580ff13411d36102834d21b616cca7c85ad0e0a0fcc2a3874d165a0d2c3a6899e87e70fcc4b4c5e307851d3630e8695078640341088ca51e16373c31a8e9c87e7253c67e434d87e653e41a685cd19a208140fd85ad0a7e151c4de874c921f25e40828bd88e9b5634a658c03069627121f9c34d0b5a14fca7c8b79169e2d7c59e874d090e2a0c3fc88290cd241545c8434d840a16b42a394f907e62e2c4b48b3d069a2a2c10589ff0d2a178c30b8cb307fa08f452e474d8b5a151c4de43f38b5a151c1f985ad0a8e532c2d685471d7653e42d6874d0a8e0ed41a589b28e9b08142d6854729960d2c4d5810b137a178c48743f386962722102c5ad0a8e0fcc519820513920d2c5c542058b6653e42d6854707e628cc10288d3154a0cd478c4205a9f20fcc5198cd1078616b42a38687021626f47248e911d1a3a3c10082050e9928ce2d685470b66436c4a78cdd14662cc4a4084db091e36b48d44a3389461a5486d85b30b5a253c66e861b29f20f0c29f85470e0a384c085866f1ce212a41bc892b1466040466c4e719a161b7c2b344a989523e3a709c1a1025636b685e899499bb436c2d9894f29f229ba4a7cddd1dc64dac36e802f091a135c0d0923502490fce30e94f9293a185c64c85ad0a8e1c142d986951b5a3c946a08109238e0a0c1f989ff1f1e0fdc70943f387e6294c49c89e3288d0fce7638f8f1c2607f466e83f3129e08e47384f258b5a1c142a38dad0bca170c212cee319f90e66298960a86370e64212831b2b5601fa721c2f302361bf47918e43279658747a581391d2d3c8eae283e7005e04a49854e438dfa3bea5a3c6c722e2537a22cc459168e390a78fc01d2ca9002e289800a8bdb480c1ed8fe90bda3e4a78cc10b078629f466889bd1ced11b623685b09e0f4254570c1c9018129aeb2d8a6b2cb254745454a6b94d659645704eff8d82548a775c54701053ba637f86db0c453b7627b8c50894f0ca42534c158c925a3cb1a947c96632cc419e8c149daf18640a24ec79f0a0ffc7c04ec3a8863a5a75fc4cb06de41240604ebb869626aa34dce810c3a009475d869b067a3aee740861d004a4f3a75cc6f322463ae2758ceb11d4e3a0430e80250c964f9473386352a153ae63638cf29d633a0430e802512813a6e03b864b1d36177475890d3181f107405f80ad017a303a758c61d0662095474d85e31d02185c958868702320d44753c69504ce579a1a8c3511faa3e447eb8fb9007a0a241f8823d28613a6e740861d004a00d44c84e939e622c5a579c20d041600ca116caf315da08b45774e87824e49ec09247d983d61f62662ccc5176e0d646084e81abfe19ac3258df10b82467432586c10bca5b249594df99f1e278c6fc4e67994a) (ReplayFast.packedGroup 6 0x3954027839901d246b21ccc0a9014a013c0748e8684db003c0ebc13f1f35055e0ab8f12801f0e9c6ff8f9904da3e54006838b015a02a405580a507b63cb42d49225001e01040eb8f930732178c7cb814526961634251851508ad075e0fd80a5015a02ac79692251f163e6401b838b072e10143a4874f220a1f0c3f88dd303ae0efc6eb86d329e24b049634405814a02b405592251f1620fc12a8259191d01067c58f5909a244fc0204399873e178ca81400f814a02b400680ab04da3e541d383db1e5a48946ff8f99083e108c2138f971f260e7c007873f23f21342007c41f001a0e9c6ff8f9908463e5c2138f93073e0e64789852d014a02b4055826d1f2a0f6c79692251f1611441c587eb001e11dc202934b26d21832202cd89097612f435e8ec90c62064c9758f9e801f107c1d38dff1f3200342118f970a5a09b47ca84510716030c0558d89090244443438f9f0c6218d42fb862b0d7a1c4c00743db836a0ad21d3c00d01b20ad21cdc4bd0ec50c6631a8f96856b2e44796426d801a02b46c484b908164b8a006cf99015a36247ce800d0b2a3e6c0b58f9504ba37741f4901920d1097625f84b5074d05ae05480ab015a3e647ce85991e5a416c6ff803701ba3e2c1c5825d1f2e09b420f8477084e05ac7c98f9f073e0a3415a943123f22ffa15acf99084e3e4c7c5825504be09647ac8f8900a23bca136c25d1f2e02a405580ad1f321664796905b1bfe01a406e8f8b08a60e2c13682591f1218d47cf828d0d1242e4432855923a61fba136c0a9015602b47cc85991e5a416c6ff803701ba3e2c229838b018620fc3a4874f220a1cfc3f88dc709a211f434382b510d215546e983db1f26179c2f1862284bb3e642cc8f2d01ba3e2c05480ab015a416c6ff845307160e6c211825d1c521d243a291050f7a57b42a7840484bb3e64211838b0186101c3ee87bd0e7e1f9c6e382b708f900367ce85f91f2a00346ff80d51e5a037400987511f2d004e06e8f8b00263e64229838b018605ac23d87e90e8e321c41f416b81ba3e2c0348f9908a6030c05680a9014a362420f84270c6a18c47c98f89073e4fac143816b0f26441c3ca873f0ea64f7c26881971d92014478980f11d0d05ae1cf92ed23f23d6206ac0131f32114c1c580c3006e03543a487eb08f6108c7cb86351f1209740b5807c81ab06d47cc80a9220a1da409c8e5501d247dc2518dd300af23947c940139f32114c1c580c300263e5c1cd84232dbe11ea009cf9f01aa3e2c06e8f2d07163e640548013063221543f587e704da076c32f80570ed204e42518b36863303547c580dd1e5a06447cc84530716030c056865b0cba38547c9826d0fd6203c23d8563083e14549f5426d871602a488291191c1e128c7648139166d004e796819100d23e64229838b018602a400987cb0fce441409f847b02723e6c20f8e550bda013c95540d580d23e64229838b018602b40548d8905620a3488887eb0fd21f9c39f87471042014c82b84d103363e4478987511d9200dc7cb80f116f2107c2138125195a3e4c18c967520c64cea006c5f91f2a3e741c58f9901b603647c58f2d001a3e5c037826d1f3e0a3434480d484db3e5c7cc8f9d0e5e09b47c9472f9b321fa43ed8dd484db3e5c03780d91e5a064406d8f8b1f320e2c1368f89050e1cbc06a85e70d0e30048f7814484db012c7cb80d91e5a036c7c58f990e7613441368ef289a32ffc2688f588e770e6c0378f9908a60e2c06180a91b121cec3a187c729ca1fc48b583d71f2212042f384a3095a1a1c6008ec90e2a18cc8f6412d8c6a3e7a006c0d91e5a064406d8f8b1f32114c1c580c3102a11ec888841f1f3e18d47c4828720da0034882812c801b036c7c580c3001a0e5c3a98f93220e012c66c412d87163e6406d8f8b22223e7c22980c308f6107c31884810d0e03647968191015a02a46c483d71082128c25685e71d9218d46008f890e12376c40885630a2a448420e86bd005e1b94096481581b23cb47cc84530716030c3f587e7220a20540099057001a1da478983d710f3128c656481581b624747c545f99f3a17e440a8f97123a3e2c06e8f2d10f204e472a491d851a0a1c6318f9e90f33cb40548aca902b3e6422980a9102a1fa43ed874710f23e2c06d80dd1bfe3cb4211891d1caa2b2e09f87691f3613048fb4879851a3e7c7cc80231baa3e4a40ac38b1f32030c23d8423084237fc7c980db1f160a3466e45f99f323e74229838b074a37fc06d80d91f16205488885f91f3e3e5c0118d991f2520567968f9908a6030c3f39057027e1da4789929d1f3517e61c58f99018611ec20f904307163e640618d89090244443438f9f0bfe18c4b168cfb18010e967cc8f9d08a60e2c06180ad00d20e94764819b10421d6c3f3881508f6107c21384231f263e5c82185150ac2128c93343a59f323e74229838b018602b405580a50bf23cb4b9b8f8b006e1d447cb83a510f2415c7898acb00ca4ed43a184270fe23e4c8888cdd80463e7a565c0a517fe03c46c49249195a1bac26084c91f3634bc481c13d1ca921e61c58f9901861f9c23d9111084e3e7c0118f928ea300dc7c58f9908a60e2c055842310f24ed412a8259191e2ffa2fcc0691f323e7422985f90946004c1c58f9901861f9c23d84230c0741847cb45f99f3a06440348f9908a60e2c06188212a2e)))) (q (q (ReplayFast.packedGroup 6 0xf61cb8dd3077e128c2e6900d2599004e22a84531f3e4b0c7ce400f836a04e409f87691caa3e6c0748013001e130469d812715a202f41f4400f802606d409f8f9b056a04e472a876900ae00f408581ad02be02bc7ce819101d20334472800f02520c7c36f850e801f4e947c9845d1f2a03a46c484a3096e130c0078dff008e494a01ec057036a04fc7cd82b5027239543b480e9007a561c6ff403d9e2611747ca816301d2049c251803c80af06d409f8f9b056a117409c8e550ed203a40d381731bfe5c3c7ca8cad094603a401ec8e501463e4c90187c90e8e165c7cc4013836a04fc7cd82b51f3a064409c8e550ed203a4066800d1b121aec35a86b9002637fc034803701020bcc18982e71f2223947c980a3018a3e5422e8057007a3c4c0398121249e32b4654815f082a128c06a8d2f1f3233b4876403d806e3e740c880cd02c60c6c01e8f9680af02ec14291ed0f96128c8829202807b050c7c880371f3a015c06a8f89052200f206ac06904a618d412a8f9f00fa0a643c040c5898232b478981630636180a051c0e911ca33bc7c94081802637fc0da813f1f360ad47ce8191027239543b480e9019a4504924961d1a763c4c2518f9508ba058c601805780ae003e7898f91006e01a47ce831b2406003c7cb4013836a04e40098e54807b0ce4035855b067201ac0a683610ede157a009c0470ed203a4086400fa20a5c243e58f89053204b2006c0a50152003435a80131e5a00f46ff800f02be04e45458e55008e31ba007c00d007a37fc06d8f8b1f32003c7ce845300263cb40c880810eee376c7c481f5073603cc05581391caa011c1298087020d020601e8dff0736036c7c5800f1f3a004c7968f99001a02a484c837f1f220c4c545403d801e3e740098f2d1f321664229838b0186020423d87e90e8e00f401b807e807b028c72a80131e5a00f4054815f02c6055a040cf99084e02047c940a39f32003c7ce80131e5a1664229838b018600fc0b383a31f260204ad7807e810300f47cc80ad083e108c9f58f968027003405680a90156416c06e8dff1f16075c0098749015202ac056905b1bfe00dc01e8f990186490c71480811f263e5c20f93ea8027028c72a80a9015602b482d8dff001e3e74006838b220a04c409e8ec91f3603cc96683a509463e540b595ed0025028e05480ab015a416c6ff8037007a003c7ce800d0d6a1aec1c58f99014a362407682f71e26065c05180c503d634bc1ca8215041e17342f182551f26109c92187c5077d031605480ab015a416c6ff8069006e03747c58f99001e3e74229838b17fe3d646e380c504be1cf414682870e8e3e7c7c48e290631028e06e8f8b015202ac056905b1bfe0e2c7cc804d009e2ffc7ac8f931b8e097c89f9242807b003c00686bb1f32145401e80a31e2614dc382854101aa37fc0b181651e5a395406e8f8b021e01340278bff1eb20a0c7c9825f084e275a087c00d0a2a00f40518f1301aa37fc0b28e5501da475206ac00d0a2a028c789803d02be036479681611caa03b408740a3807a057c00680a91e2900f67cc800f1f3a114c006838b0186076c6ff806901aa3cb406e8f8b006e09b42ca816b1f363e541cc83a51d92028cb288f13007a0e9c03e8f91199e1d12051c03700d21db43b7873f0e96028c6e382b300f90e9e0068d5102da04c472a43a581e613049664399801e05ac7ca8f9d1f3216547cd800d032e066c0ce8f131d923e4418992e884db035479680dd03b637fc0078f9d04da027c1d287511f2a004e0098f9684db030c7cc838b001e3e7422981db1bfe035479680dd1f160e9c1d18f93001a1584251826d1d9214bc7c8828b07310e9e01b880f101a204439f87470fda371c03e82b7090109b60078f9d015a128c256826c8747109cad7859681ab003c7ce8f990b3206d40ed8dff001a02a43b4813f01e6049c7cd84c101aa3e520edcf99001e3e74229800d018602a406d80d91f163cb42cc819107360e8c7c8837f051642643ba81db20ae158443c8f12874703ccb41439b81b21da2136d2671f29003e136800f001a1ae435a80a91b1247b43b4426d801e003435c86b5015236248f694b30b52142a0ebc25504be09647ac8f8903d6094a01ec00d0d6a1aec0558d8904aa0964136400f801e3e4c7cc839b1f2a00f425e8f9b040e075c6ff403d8946003c7c98f9907363e546e987c90e8e00f41cb8317015a02a405580a50ed2416c9128dff17fe109c202439b89721334a59400f9f32003c22a845119663e7a136d64f1f11003e0078f9b097a3b2400681311caa03b4472400f801e003426f813f296604f47968313235e3952007c0ad015602947c881d71bfe003c79692251f160a2c1368f9b07320654789813d248a39521ccc03700d200341c580c30eaa2ffc0f592f684db3e4405280ad0156003c79692251f160a2c0eb8dff006e01a4251800d0716030c25c84bd1f2a3b240cc875b0eaa04c43e88bff1caa57b40f580ed26763e5a0ebc0d91e5a003e1cd81d6801b003c7cd800d1bfe036409f8f2c801b003c7cd800d1f3202a41368f93296604f41038e551f2a13348fb426d87320294056800d015609b47969225001e3e6c7cc80a91b1252cc09e8e5523ee03a426784cd098e0e8c69780411f290e660068f99083e108c2138f971f260e7cb25800f1f3602946c494b3027a) (ReplayFast.packedGroup 6 0x3c4c072815f00263e54228843b0c5e355c7c48bff21e226fc7c84027872e034422880650eaa4ed497c8743050a108444e87f120b63e5c24084670cb63e7a009c007001e3cb4009923b1ca9004e0098f93001e3cb4098813d1d923e6c0d084c1074a4b340178cad1e2636240958b0907f641848fa83e716623e5c23492f11f3a14f40a2851919ca154c70f4013800e003c7968d8900263954098813d1d923e6c0d080428027089416a40079b1200f47c980271d92001c05e81311caa004c1ce879d20de0f942df88c911c9004e01e8f93004e3b240988e55026e003c7968007033e3c4c07381a31f2206947ce8041015e004c0c48dff019601a47ca92ff095a00fc7cb839f0f3a55c459885db268a48cc7c486351f3e49cca5d82990e1633cc87e8ce519a617ac2f482f50a2e4e4a01fc4231ea1001e01394b30082009c7648dff0196003c796800d1b1204c472a89bf1f2200fc0e8879123fe057c0bc85a91e261c1c7ce80e7000d00fe6c4800f1e5a00f47c98041004e3b240988e55137e013c01f929b022100fe020800f1e5a009c7648d89001a00f47c981311caa26fc7c881991bfe032c0e9815f02da4b7478980e7007e3e74003c453000e43c47cb862f1f1100fe0658069001a4a347ca845121e23e2414d801703be3e7c7cb82990f024c3a013c03d1f26003c7968d89004e50a472a813d1f36143c0d08127005e006c09586f91a9a176c1e44027801e3cb40d080450f0e395401384c1027a3e6a013cdff001e3cb40d080450f0e395401f92491e2605940208125004e004c25180cb1f2a014c7cb92ff2d35014e0078f2d03421e1c72a803f24923c4c0b2812501c200b400680531f2206548788f8905360352029c1a1024a009c14f838722fe340437185ce808b37fc01e8f9300820114029815f1caa00fc25180cb00d2003c7968d89027a3e6c26084b7097a3e5497f8f9d08ba5a6c7cb8077073e015c4df8f91064a06741488051104233b4899405782be37fc72a803f0dd6003c79681a1001a362414d918126ae119c02b8387107a45d437640579f22067406a40539caa2d5c179800f1e5a06840068d8922fa07449cb837d070e26f47c88853231a0b9c78981651fb23e2477b8b8314fa19242c7404596ae128c0078f2d008200f47c98dff1b12013c029804500e601d403b8f131f123e5c8ea803701964c3c93787491f3e44140118f9525fe57b2029c037009e128c1cf839d1f2e3e5497f96a720e9011602789bf064901060208f9b027a395475a803d1f2601047cd813d1caa0ffc022879c808300f47c9800f1e5a36240298ec90342010497f8043873a0e9426083e702562c2483440418082057c6ff80371f16010c7ac8bff233644fcb794043808200f47c980431f2e0e7c02885e304220f1c4c493ac808701040af8dff007a3e4c01b8f8b0196108c227930f00861d243438689220a3e7c2f180230c463e542f3916a80a701040af803d1f26003c79681311caa05b478981931bfe00dc02b8f9525fe014c22880450d0e0f0c20f804280af3e2c034802306663e7c7ac8bff2c7d014e6ff8f9525fe01143ce8623073e179c21b8f96808b3e2c6ff85e30bbe3d645ff828326bd010601e8f931f1637fc02286891f3e008c7ca92ff00a63b240988e55021253ec20f85e30081014e029899f1ca9014e07488e4808b00f47c980451f3652cc09e91b51ca90116006803d1f26003c7968d89008a018c5ff860d0bc653ec72a81311d9206840e985ab286a0842022c00f1e5a00348d28f9d08a600f47c98f8b1bfe032c034804525fe008c7cf828d00a6164c02b8dbb1a261cb412a8f59083e178c8f04057832e066c789929d1d91014e0e981d503120df47014045806e032cb79892b0e821d0c3d187f108fa12042c9807b03aa0df4162404381965b5403f403d87f637fc21383b1001e3cb46c4803d008a26fc0214045801e3cb40098427019601a46c489bf1f22015c12a92430e9e1d1c3f8885d08fa164c3438cff008a45f40c481a10ea63b24148813104d63954a738706808b0b1c0078f2d04aa490c3a28f91002636240e1931d00a60a4414c826b1f3e1c1c96e92c308ce05c472a8f9d1f2e011478940539f22032c034800f1e5a00344108053033206547ce8ec91e2611940788cad1642126202bc00f1e5a36244df8f910026109c0658069001a015c0af85970e8a1d3c3de87f108fa1a1c16c90d7050a20840298199032a3e746ea8ec91e263e5c078890c80af003c7968d89137e3e440098427019601a400694e900ae1fa43f387f10fb61d1c2cb808101460b64142882100a606640ca8f9d1baa3b247898e231f2d028e0e38013019601a46c48e2101463e7c14c882100a606640ca8f9d1d923c4c2b5947681474b0c30585ab040902060078f2d1b1226fc7c8806922fa5a340c490d71e261d6c0b282991caa3e7ca73860a80af217423e85930d0e331a021cf9100e601d403b8f131f12110c19c88ea807b37fc7c580430f863e2c6ff803d0087109c3a487dd0fd620fc6eb82591f3e3e2431a97351f2d00f67c58427008601a4882873f1b8e2ffc11f803d1caa01340868e55005e038407480eb1d923c4c0c990b91f3e3b8c7ca839708a20f646e983bf0da616ec2e994f0807b003c7968d89027a04c47cd8ec9007a3e541d284c1259a00bc07a906907cd)) (q (ReplayFast.packedGroup 6 0x44f208ac1630022192c34c865726d20454598861d0c2e298475c8857205a44f4a958c712bc6305a02fc61d022a143c02f414ba1a645147e2405f8022192c02f938d028f169c102869880bf4e34008864b0a7e051c02f903922c6170430e80110c2e045446e83e9066a238202fc53f0a8e18740088617022a170446e83e90c9619ac67e82050bc6120c02f8591035e00d4141936119b637e20a3c53f0c3a00442e088dd022a0e4c1c88147045219ac2c88204828f0d94198401180220b3c34a81472bce00745c1414782960b3ca6985c1028e36e2008c14b0b82192c0088147255617920a3c6952bce3a9c8a24011803a052c2e0864b17321b040a88695002246fc3a6814682a3170432585e51d4e4dba008c6170c3a006c00e814b0b82192c5cc81150d820044614936f237e051c05e8cc32bd23a6a0a5c6952071051e2e0864b083a4faca698ea70bc904562e0864b0296179408a8df12bcd045654d861d004a185c0a38151022a056c325814b0b8217cc2f296b70d821a540b295531656410ca34863f2566451c0b383351c0e05ac6f785ab0b4e08120b5c9590686265a0b3caa507220bfc4b541658c9617040a586950cde19b454d861d004a185c0a38151022a1bac2f296b70d820594b3a8635083a337c35e94d301823ac46988cb105fe0e4a0b2c5c10c961794b5b8fbf29162bca0a3c5c10c96052c2f28617028e2a6c30e86c10d0e05941968373237e3a6c31f90391f7e4cac12a81670cda185c36095532d7a09741d4820482cf0dcc1a841658b82052c32585e51536187401281650a7e2774b5c925682cb17046d4814b0c96179430e8165017a071c19884711f7e434c20e41658b82192c0a585e50c2e051c54d96b706f63a6c81c8fbf0cda285410c414b8b82192c2f181631b52120c01a86172aaa2a6c30e80252d6e1b04a4e810917de4acc0b285730b4a169c2b7964b212640e4141804b1b720e840b3837b15720cb40a54167a8d21ed48f8830311ea51040db416582c6120c2f1949d17de17043258a9b0c3a00940848617006a55540b2869507f20b3c81c93eb017a330c34d89bd066a247a0b2c6c102c6120c2f1949d17de4acc2e0864b1536187401281091b5200d430b9555050644046a0804b1b720e844de816528d24a8c8f8830311ea247c0db416581520dec55c833106ae39d20b1c6c1237d05862048a5f07a628ea0abca51147105363608796829714cc34a80071ece289a0a1ca9913ce273c1018a0c825b27945368ae303fa2e32090ca6b1afd04461878664821f073c0e3947509960302083cbc517ae2f5461c8bce81e34e8c46640ed820203fc57640e795f2088c4fe40d5ac8e191436080d52b9e38e206ad64701aa52ac0738b5d169a1bdc42c87f5100a0ed430640ebaace1832073c0e70a8638e2073d6470c8a4a92072c54d00c10386243852881ab3bfc71c40d18aba1224a9586130a35032e3268698818b088c00340af9ca208ec7314045aa620112051c4870a41027e36390290be1003eb3a800e813b1a5c8ed40818c9255ea03fc37d1a3a348c48d8d1f0cb2020403f8d21206e0dd4a3d91232a522d1c0ce885f051208e48f140818486293203fca4d2d4a3474885888d065231545e8407b85720adc4f540738a8a151c53e4057838a15b491882ad0e3d014e2a48eff0c8e476c81e84490ce23cd402b805303920304a3a862080af40f479a85490ce2112471090c52669014e3238549122240f433891db27221524224811d218a011616c93032455010e4e28bfe808308d4370912a807f4bd4b5e9590807b391c11f8e6880730e4ca8a838e804f4f448de4013867a2e92007d04309a500360d281d2800f3e640098027000e003c796800d0082074c2d585451f360b0c4814013804e004c7ca8451000e003c796800d0072164c02081d1007a4bfc04e803f001a009c0078f2d0082074401e809d013e0df46c4800700263e5412a870704f209dc7c58bff057a1342020c00f1e5a068476480270262042c72a403d8072164c01380131f2a1144003800f1e5a071c97f80d1007a00fe860835f29fa395420f801b009604c423d8f931d921fac1cb8127220a128c1eb403d9b12001c068837d00263e5422882790e0e3d641388277007900e60078f2d001a009c0e981a11d92001c6c481311caa0b5482990c0804f004c7ca8451000e003c796800d1b12057c0bb816f02f6395478980e525fe0344098813d1d923e6c0d0802703b2010c01f8f93072e01047ce80391f2201141eb84a302560c04286404580d61f24882876b0f961cac0a582851f3e146482d84671f2d00e60bd8041034200e4383883d008a128c26184b7062e2ffc02485e104f24722022c12b024e09bc8a584d4808306848a984bd0c0a03d413780408087003c796800d034207640cb81951f3a3e448a984bd0c0a0d9c07a80419676161a01fc37d01a23624383804b001a461421f8f5926ba4b7c138803d9f162ffcb1d8f88804f001c0078f2d02ee395409e8f9b01a205bc789817b00263e54228800d1b1216a47ce8707032e009c7c9804b230a10fc96f809709a23e2c138873f20da3e22013c007001e3cb40b78f1302ee395409e8f9b0b523e740cb859302623b240d0803900264bfc072806b1f2a009c01e8f970a32387a01ec00f1e5a001c0bd8d890e0e03440bb8e5502de) (q (ReplayFast.packedGroup 6 0x13b4162818922ee41449b58d3d15aa1f941eb90b3031a150c1d343d786b2311a1e4cf77201a041c9848e7c86cb0b14083917720a24dac6a78d391ab64b2c692415782ae06248bb8aaa82af1afc0ab83651d6a0f2c9f9810a86cb055c9b590bd06ca46646824365858a041c8bb905126d6314c1b24157a17a45dc0d383b1058a041c828936b0c3a178c0ab83c907aa314c2c3818d015d0f5683c8d0487930f542c3818d07910f567e18c530211055e533866302ae11e486543c9800e08ec7bc43658b0e063473f41478d7e50d43278471059e051a162ca43031245dc116c34b131906268bb8b5b22ee4dac5b490bd26d645dc37f86b3020e41445c98af70312259457b810b02364d942738e270a9a154c2ae92e70472528c5ba4189890a041c52182390aa6425c9624107a2ee41440838189045a0f245c982c5171e0f5452182390aa60d9490c8b4a87ab06248bb8376858b06248bb837722ee0f240c48b3916b641445c9822d1486568c11c82c516950f260c491770d7e0ddc1e493f315550f260c491770792040c67c43c9831245dc1bb8a43045a4dac1e481031a52356423b84ed1fed0f2630e87b70786040c6928a2b1fc90d862448360845b06248bb936b045a343a1d3c34b138108b69b591770312040c5b44189a6d645dc85e8107031208b41d343c7ab8a0ea6a208b30874f0744525422d845a062408390bd22ee069c003822304eb0d2c4f8422da2ee42f40d38275045a06240838007044624ba116c189020e45dc9b590bd148635642a981a7000e088c50384ed045909d60c4810720a206dc52a4189820606248288107140206de11181aba2ee42f40db4189820e1bfc0c481ab020609d4273811b018a377c77342759486040449241ab82060624521936b020225720c4c1070dfe1ac4359917720a24dac85e86bf074e040c11c89f3044609d430e953f16622d9c1dc81890c8606ac29990f283573e947d683c30356161a0c4cb672a7e088ca9e81890cae48b4321863b0786409c7d24275820e4dac1d3810313e6088c9b58b6b047245dc82886bf04ea54fc82781e72a7a0ea453f833f160d0ea685e8c53136608cc7d543a78206041c9b590bd047213842a9811b045b21c47fe4107845a040c083822d217a307a083c3a907920f1c8bb936b217a1afc52183d5179e2f5c6ac83a709da2f4c083910b27e6050a1eac10304590ea61169177217a040c5ea422d875208b21e4c6ff0d8645dc9b590bd0c3a0f545778af713ce2ba457a83d307922bb21ead0bd02060f54ad18c1e87ab187485e810317a62ee48bb8bd526d62f3c5e287d71ab2290c1d4897087930ee42ea43c7a0a242f457e810317b508b68bb905126d642f4577895115fa2bdc5218239077e2be432c822c877f1874ad18ae915ea1f5c57543a9a17a03b21d3c61d17ae0c045dc4253a17a186c16782531f1d0e968bf909a874715dcac1956e8743386c7ba439b9c8a08fc11e8e40873304dc1ea42a1854233da1cbcf29027a38ca1cac69521460a7c519438b8cea1a621bfc6fd17fd0c06274830086cb08e423b8361090a2d6a1b0c4ed28190d5e05680b30cfa009a1a8c48724be0ed4279854d09362fe438d43398a8e48da15dc2bb200d0c9635f9034828f16ac0a343218b8254bc4da95528637140427d8d588633268c0808103124903fe4db83b7077226bc07f8b40862f3c0409881d68627089c42c430f8cfe1e32180c47917990bde244855d2cd651ac4378825100e4744449426f84de4e5a17ac6cb154d0b9e08086a085ab3f3468342c5876a2b6a161d2db12bd05460798150857b03545ca421b84363dfa15ac6b708550ab61568ef0856715dc38b42a98d6255ca148c6431655085e0288216842713dc10983bb2b590a1e7918fee84df141c910426d84b208e2135d09f17e1097e2f1910116f5096619e81d484a73f348138dca8487179c311423993ee018c59a4229869e15a2112c7330fc620a485f83b70b6e14aa110c7f5100e028a10ec33b03a9081633595ff271a40e4219936926561ce2101c5c10c8a3efca698c0e83eb5af463b41df83be204c3ab41db8dee4344a30912c83b308042ec936705e107560ea8a1e83af39ec37e8e9e83ab018c60c41d1844606de00381a7a1020aa20aac6592a51015e2b692092a96069c46d86e503a2015ca27904d036e05540eb924f231a00b40ea41d78a7e325cb0f86ad212208749db41d5866a3f720e8c1a7036e325c233888f248e143a0dbc1a70dca325c2b6836f11b614fc33e8057224a212a0d3c15519e206dc2b693fb034e187a0dbc1a302aa06dc1568370836f069c2b694e10c51069e0aa856d0a7e069c29c8535033e1acc1ad41a78ada069c390815524621accb0f92e12bcd069e360853f24f905560aa954b039a25020aac56d0a7e069c6ce81550a6a106429f856d11b64b3c354871f25fa552a0aac6b30926055438f41a78a7e587c35692ce834b41441c293fa833b51240cdd47f20a906661dd85b91126242441284a4832f09bc1908c98832b15149d4418993724b044494173ac6a21cc13e416ba79658641c84167a7864f920b2c617232e527464c41638d7a326cafc4151860604a208ac3d31c85017e4878afa80231b04ab48163022a004402f8fb0822b088402fc05f00221874b5b864b0d324da432b8115154a23d41a78a6106ea) (ReplayFast.packedGroup 6 0x17040898c2302e61f34995848d091e02f48328a570bc9058e2f386dd0c46218c85e89b30d7e4db40b181738b821af4b5e82eb2aa603ccb0141638ca612342478af3135600ca09ac0630efd044e39b924b2b320c3a088d5a702063b5204bc6bf2b46025c959861d078604440898135059e0a8a09ad0bd007a21f42a385430e0a1b749d88125091e134c0b981348227044485e803d10fa151c2a1870501ce18741e184db2c16044c9d8816302e70e140e48d35222e1a620b1c5470a861c1409ac3911f1a1a62089c03d217a0e241c182cf05a6483c8518cfd18ae350c662817d1e8904462f380e701d20a42083d2490f0e049496a817e81d33b8ca8540e78dba42f435f878f2909025e0738097217a179c018823316624b8c99695c5144a542c52e861d0f6e084410d40e7ab462cc467e861d0785025e30e85e72b462cc41f380972a6a33f204bd38d14dd003e07395a3013a039c52182390c3a179c08386dd217a1afc1e1903b0226025c75a8111072223d434a86970422504c0748f2f0f0e487405e800f07ca0e9c67e8f4f1e8e108459640e981d23c844644111807a0e240bc816d02ee04447c74097807a179c04e810701ce1874521903b022608e485e80970712070c7c7900d024a3dd204bc3c30bce42f41c888f518ae0b4c34a924902fe025c00d801f024a487405e83e5074e33f41f68f46822700f41c283831f1e403498490e118ad039e2f3809d020e42f40898623223a08e436e85e71dfe3dac81d813501ce058c5a64135aa8e3eac1118aeb15e22bb41a88ae88227179c08390bd0d7e48640898173026a08e412186452a8e504c7d5822315fa2fac5784173a432179c08390bd01ce05cc4a39639171208444358f6082e72d34073823902c718342398faa822742f40b181130cb22bf40b982390a022cfa0b9c9472c722e341208a8c82c7058c521823882c714043064157a492315a089d21902ae179c0898135928e188a089c2390a022cb411186d508ee1a4c11586a3108e21343d88833103e0bf42fa8113026a0f3c51085a082af42f452182390a022ba2083c6dd217a1afc65d8233197a08d4840801d005200b401881f3017602fc1c8911b2352058c245858d07ca136a04ec063166100f685e936b22ee055c04e803d036e2bba01ec09d02ae041c8bb936b217a00f44f38147828e432a01ec09d02ae041c8bb90bd02e608e4521803d018a06ae0318ae8807b08cc78f803c82e745dc85e81a702e602740ab9051217a03141df8951055a2e020b9c173013a42f4574806313cd05ce85e936b20a245dc0838157013a06ac0b941b783a227ca0d5c1ab028e2dbc4f98caf1bcd051e08d814683572cfc8658de703130d645804173813a055c8bb90bd02e62be20a3c3d309de3c8c77d961d1d2d027604e818902ae42f433181ab04462e9a01ecfcd210200f204ed36b058a1edc0db809d040218740838a43028e042c1088e46858b06dc04e861d020e080473e8f77050f4034984409d813a4dac865933109f613bc52541b78c3a055c8bb936b217a4bcc0db8a0d14b60f4c277811b050d06de30e92f3013a041c0db8a4302164cba0dbc61d25e6055c8bb905126d642f40db8be117ea2fb41e9855309de3fbc9718ffc836f06dc0ab42ad823211c40d182ad06f5092e1a489ce813b092c30e809d25e64dac8bb95c502ae49440318a5a84970624306936b22ee5714a20417383a2198a04ec189013a42f45d3809d0b9a1bfc361905126d642f4125814702320b3c3278173058a5a8c5ff42c5941228441b28a0a849742f49b5809d22ee57142e6821102863b1c548409d820e0ec417081570b7217340c486ff0d8641441a5833d21ce224c411882d205a1eb43d59493040202741a782fb0496319c4f289cb2a6a5aea125c34f0dfe1b0c9b587110956286a04ec1890cc60e3408c809d2a6a248a0c4c2c522ee4dac0c495c50496055c85e81a7000e088c92890ca858b06249b59177078d092e85e936b0dfe041c0ab818922ee57141628c751486164c1a583c912e6092c27783d302123a5a162c2c50312055c37f936b217a0f5c2ef8c7506960474180854920f223941ea430192e60c044ba43a7a036502c81042c5874e4dac8bb81892b8a0b1408390bd1cfa5874773811b07510e9e828936b1a210b16828936b217a2f9c1eb8c7509de055c9b59051217a2f9c63a83d322ee0e9a0c4c157020e41449b590bd03120b145f383d917ea16e4508882710561fec1ed8bf3258a2f6a1edca4312f50f660c4936b20a242f41628be702ae45dc63a83d3074e138c5ed43a7aa5e3fba162c189217a31d41d38189020e1bfc9b590bd179e31d41628bc708ea0ed47f142c586922a541258c5317be2f7423c82c487af1a1c77443c9869224fc5218a96874f06240ab8301217a0cf44b68a4303a90b162798c58831342f48bb81570d0e07440c48622846f4fcc4e8418d87ce0fa40188236831345dc9b583a72195055e8bb936b058a055c0c4818d19d20e9ea9788e0831b0e9c85e936b20a245dc08382c5031218740c68bbf16620f241ac8c1c87934aec66643a7a2ee055c0c486ff0d6a0c84470418d9a7a35546ae8cf309d254020c4c1890692062419e818d22ee288a1b2c55308e2046486581b5069e313a0c6c18922ee42f400982c5031209640c483650402041c113886f0792))))) (q (q (q (ReplayFast.packedGroup 6 0x188c329817302a607e439c81f30b821af400d83c1091606a4a5b812483f304dc0fc41f3807a1b745bd86230ca642f443e86bf0e721704aaa8cab054a00ca0b9c03d01fa055a09ec137027a3e3a0a9c6bb01e65af415695c8826f03f485e902704663f3411a9081003a00b405580bb0226049416a8459129102be00790bd015e409c1198fcd046a420400e80ab0226047e16a89408227024c3cf8094815f027436e800f217a1afc0898137015e047c15181532b921364079817282a7442424790bd007a07cc08586bf09b6315c06c9040823f02bc85e803d0dba042c1cd8389023e572435b8c57073642f409280bb02a60b3c4a0415381b6188c16c96b90ca644042f2411f81b601c436e801b091e5ad404984d30caa0b3c163826927820a42057d0bd007a1b74085815307120e0c43e82fb0602188c16782d30d2e0b2c34a91db1a6a02bc016848f2c06134c08f90051706388431e8bc9081e152a057d5c9058a122c0574301a17a00f436e810b02a60bec1c183890d7e0c04ae482c509161cdc057c0af1bd651dca1540af98ae06bc05785b32c6e271c18d8e3a8603170415242fba17a00f443e83890dba042ca4286bf047a18742ee82a515e6435c162c12518ad0a962479472847b0844167862282a742f436e810b0d7e0e6c0a982a3058a0a9426d84d30d7608f2152c2a3217a042c18082a524ae0bea152c6dd0bba42f4a4286bf26da09fc1c88af3054a06c4524837a860342f480682fba43a315a162c6dd217a1afc820834c854717841e68210847b1afc36e90bd007a05cc24781f3a35243841c84173945a57220a9c10b073602a40a98125091e03cc5164137801e042c007809d026e1b740b984c9099a07cc85e823d24924ac429e86bf054600bc07980e90d7a188c2ee8738854700f485e91a921c223d431196b9088616cc2a5423d8d7e08f409280bd0f1e0f9211ec02f24ae0f941cd95310d2e55720f9d0bd007a0abc26486dd0d7e07cc151809301b608f2157c01b003e0ab665a8124854742f401e81f30992133436e86bf047a0e0c16782c704ee09a49fd82919846188a11ec39b0722418c02490e1042a03cc8f441f3871206848d480d90736074c00d900d24ae02542a296b882e7044c01e8c570712054e11e83a0826f1b7401e90bd0d7e162c1ce80b3017a11a409b8153024a0ccc1cd81578712315a0a9c48f09ae03cc92c9002826f3c7c027830c8227003c089803d217a042c730813f026e38d470c838923520e6c2f190028227027400790bd0226042c36e803d217a1afc72c8e611cbe396c09f8137040e38d470c800107120d348d480d9073641042f0900c82274ac40898fd1021639647308e5f1cba398c09b85951c32387c92485191c55044e01781e51cc204fc09b8e3523523862007c00f0139039e10083bb05e21e9c3d488290b91003e089861b001e1874ad183c301ce33f470240e78c36039c0748a868227003c04e811302e6486436e803d217a1afc2e38a4302ae070c0e4887d06a6009c1488153259e1924b4785430c7258d40f9958a82a71afc85e803d0b8e0a441c2887d0392070c1a9802707121b7430c8a43078608440a98eb5119205dc086801d054641cc15686412c6a3e3c18d83991d6632e2156c48b08c6582c26d42a3a17a0baa148d1a9030303cc852415386a6171c36e86bf02a60604ac581d10c0e58d426d83ab137507462228f8e8303150ca09848b233e20e426c862f0c0e0aba0a9c17102de060424590df02a6136435e82eb0a6213143204181ab16123c900415783a2315c36e85c7052242f435f924902ae060435e87050a8603cc12095c885233c3c36e8619217a1afc96786490a860904a428c57249211ac83b80870522107433c910f13da5a3a148c6490b8e496c77c863f0cf2488c4f642418b8e17fc821863883a31b7430c85c70786052c85e86bf01fa23249849587021a00747e982eb20e6122c0e88649158a0a0c15881f324b6195c2ff8cfd25e60804113918683e7171c23186350c2907461a481b780c61e0a0b9c14b001e02740b981130d7e290c0db81d1048607cc4bf862283e707cc0818240848711e45d5424189ee018c6798c5919c1074636e8173022610340e881f380c633320e8c10303a2018c66041d189ee569c3fa8063115e33820dbc06319d105ce77f86228227044c0b1c0631671044e089814b80c61832089c619022604d603192f2822748640898a43020f18641e1903b2bf6041c1ee9012822748640318b2c820f186420f83b70786404a04bc33d188d003e04e8097001e179c85e86dd0c46044c09a81fd02963bfc0838eb50f16058c7e8878709ad041e35f90bd0bce1b74afc8623036e05cc01e90bd249205fc083839121c2495c1cd839702763e3a083d0d701b6041a0dbd0bd0bce188c0e181b7024a41e492b8738836f1b7485e86bf02e74e6c26c84d70d7a5af47e8414b812e044c0a54163817a435c1f293b082af123c85e84c9024a435c9d8414b8bce1b743118eff0916123c35d86b7217a1afc322832102c605cc0ab922f0e72315ca58814a82e7191477f848b091a1adc36e90bd038607241a6960b0c7255b451b41578bce188c0b985e502ae54b20b9c0491a8e315a0b1c6450dba1afc6e194d90bc9044e85e85e7007a1b7431186bf10c626cc7e1865302c60e241c182c71e1e) (ReplayFast.packedGroup 6 0x33c01184a3217a03c4400812902564fec016925701762e1411791ca819f00f401f800f094642f46298325047213b461085490216033c078880127964fec71d8b851ea903c6085800f047213b42518c57034a2e1467540cf98421524085832518a6195400784a3217a1afc067403f807e15146108941148600fa049d3cb25a616ba032ce95042100fe01f80650126008c00784a3217a1edc08380f1028e054c72780ed06ee267c1e982231f0606347b0415383fa252411f8e72828f186c30c8a771c9e3db44a482b703c103c6049803f001e128c01e90bd071203c430d90d70256315a078c093007e003c251803d0f6e041c01190bd2102044c85e803d21021bec00784a302564b4ca8d90d7161603c2083c00f094600f485e92570252055c00784a30422186485e8fcd24ae04a40a38022807f024c01f800f094600f485e86bf0df6041c30c85dd1f9a054c1c48c5702d755e40a886bc82a7003c25187b7004642f40b58f74828f1edc7ba4107812600fc32a800f094600f462986bf0df6357c10a8049217a403409487b70046055c13f96351ee900fe32a8c5300ca024c00784a3217a1afc01f80cfa5a654cc8208c56807f003c251803d217a00fc30c86fb0f6e033c0789635210209f2078c023001e128c8e5806309a9033e011800f094600f485e951b27f6547c65d8383095100fe011800f094600f485e86bf019e1b64a8d93fb0b1253841c18cbb0cfa00fc25440cf8046003c25180cf00c6267a067c0cf040234cc3db8ea2819f003c72784e709da3562032c093007a152477f806525ae314c0488389240240340f84065807a008c77f90bd001e024c2a484a3234601940678211020635642768ec5163e568c08d83891526574c5eb40cf83fa080434040658422128c03287b71c9d024e08580cf0a92003c25180230f6e30840498002819f042c984925710c64032049c1fd036d01f6011800f094600f485e838919aa41c411783e3095101961008aa8800700f400784a3217a5874762815f004604cc7948385071205dc0b68f7b1f1e3db46fe8f112c6a000c7b24023804600f400784a3217a042c18c80651a9201f44938925126624bc08d94092a9e389c2a6893b10024fea03ec065001e35240118319021642f41a584a313ce08e408d81b91c4e4f2c71e406580460c64085800f094642f403e8065019e279c492811b26ca389c2a6812902564f2c04940cf80461a32049cca30b5e006c0548545012901f6011800f09ce019613a892e8047003c01184ef2195008e0118619020e003c85e809300ca279c4fd89f10236128c86583b51e460f4c8078efb20f204a2032d405001e024c85e80230c320df403e82e300c901f636986d7141d019608188cd0ffa1eac17887fb067a12142e6815f0d4e078c032811b140501961a48103119a1ff43d582f10ece1fe43f180f10282033401d82090efa1dec3bc87770e921cf484c807d20160192049c0230c32041c00784a3217a27bc5028a45147e040c0a34023820e0f0c01180cf217a003c2518107012604d609495a50269008e0118107007a003c25190bd02a62004973961d025204ac8d192d302d605fc017914b017602f438293fb1ba210747ab41538046315c06781071d6a0f2c0494135803638ba067c00f023642f409a4023807a041c00784a3217a1afc1be838507124f2c0e48023019e046c09ac70f13cd033e12a815f1dda3b7c14580cf1d8a4b647828de8819f0a2c0af91691bd205dc0b7919104e23aac0678d188047128c9e5815f0422008c7628eed1dbe0a2c8b48de926ba024e1bc8ef48047046c12589e6801f003c01189f3067a286a011c00f00461a34049802314860962049c023001e024ca0241078d7e08da049c00f00461afc11b88170206432c28086dd217a107c23983b5203a1fe43ea8401079e521404995711d3d024e7a990ca8047003c04989ef026a08e4011861d219627c41e18f52804742f436e802313de04d411c89e70cc611dc08389fb02a6280420689f521960d444f841538f820d644f441078cc627bc30c810713f104d652180228127003c35f82370047042c01e90cb012627c418c84fb03ae3b0c011839d06663a94727813502a624dc30d861d2a163f7c34c8fd12562273443b83891c7629920a9c03d08f21a2411c8e730712345209ad0cb13de0f0c23a861d126d024e86589f1063213ec74783fb1d3d003e0078093026904ee30682b714f104d603193ce8127024c09d8619026904ee00780930c32018c85e899f026e4d6c1a589a10c8e4ef427b9483134904de10081370bb2076441586a505c21fec24f8bb8826f0d2c123411398ae0e240e840afabb62c3a04ec39b204e08cc11a82d50f3e00749f840018002084404e8e4f1c9a39241038e4a813b24d454c82231bed024e00790bd013a02bc09b80930276044c09ec5e300a2084448086228277024c024813b0bc65a8209dc137217a044e1bb899f01da088c52e40ed81da25c40818950812704f4049811301b60b3c13b86230e7244048ed411382a604dc09e80931f1e42f409d80d92352202c00d8113012a09c4a414153826e03f40e84093827a04dc07e90bd01263e3c0e88153027704ec1224153a9fa006c8d44093807a42f41c480db01260ef44cf8153055e33f20a9c0fd18ad04f64a0803d027a1b7485e86bf16f6)) (q (ReplayFast.packedGroup 6 0x48f49db8103216e0d2c442411f910622fa08dd23d175903c613680f10226046ca61800109be42dc08f810110f604a490c88bc8253000426f806f00d642841da88b8823f01bc035927510121fdc3df411b918a0cf447840f1822603c4a604115868221ea089c8d1067a23ea078c6bf247a504a04dd2db013502de089808f00aa03c43778a35022a046c63f8ab5175e31b491486490d9611cc05b86f51926216442f87e1044a10a46df8c948237023c02a85d118d620c4621411580aa1bbc51a808f190a310c6ac411386760d0c0478239160601542e89450821b43d4083c543135a505403040f184aa028489684f503b503be1ae8054802f0b3c3278699002e2762076c00d1e0d033e73481311db102c61b18c1a813b2e245b38b5929de2d2204dc07500ee02c40598f568053006401440958c9e0b3c6528470809f193c6e09093050501168a88282806300c4022402980525adc02740458c92172c02240938c9208540f68045849e011203ec64f059e399a032c2cf0c51014e4a793e4809f1c1410a9512808f01dc20840458c763e8431f4043945e24e40dd8a68807b0964a534023840a00f4011403f8af64adcae5403d9b8239bc9f595c080470814b5b80231cde17046e2936904ce080a011c2050046187401e803506ce2ca201ec6e50c96179435c861d006a504430b803d29920c9c25e8cfd14c100f611893511bd9008eb5b86171b820f94018801f0c96408c2e185e5041e455c8499368803b3bfc9f2401b85e2040c896400f86ae1b8c99980270cfe4f02006c1c30721000e6b787068003000436d801b0bf6181c85e803d0a66000c30d800d009e18641e1800f09461edc35f8cfd08d61834979816b18ae0c5c1c28389178605d47e483bb1989006e00784a3217a000430c801b201a04a4001804f0f6e011200dc00f094600f402780010db6186c01190bd0d7e010c00d957902a204ac2fb8c1521ad006e01e80230226000e00784a3009e00043db8619001a008c85e810b050e000c0bb817d2b0e011c8ed802d25be3f4c7c74003803600f40008619050e003c251804f0f6e042c00683c30db6008c85e86bf2c6a00fc2fd8cfd11924bcc001810d16ee007413d82c7045d006e01e80010c320a1c00784a3217a587402787b70046010c1c48f2e8003013c0068023001e00f485e80010df6014c00d8d59119a1fcc3d68063177a33a436b82e10ee5006e01180010296019485e803d001e008c006804f00021bec00d805309461edc17086d70946046c031807d04460d2417e87af2c2e2f0c55d8fab13664fda03ec243199a3c04081961d1d3d019685e803d001e008c006804f00021bec0298023217a018c63a405389461edc35f823900a6058c0328ae915d62be423c907e80cb046c2518065022a1832032c4a32a8e2f3478080632a362cfa029caed16b62d045ae811b044611dc78096331f550116011803d18ae0e247ba401b8c46000630e800d07860034011800f094600f485e86bf008a4b9cb0e815102524f2c09a95a5057e00b400d802f00a6026c4cf823307ce0002022c00f0946013c3db8023217a019403e800f0946013c3db8023217a094c0228ec5023606aa032c00f0946013c3db8023217a019403ecfcd201a08f49848f7480cb00f437d800f0946013c3db8023217a1afc129806519fa1e3c1f3406589461edc9798b771d8a046c548403f8d7e181c01f404f9486003c25190bd009e4f2c96985b2809f003400790bd009e18641e18065133e03b407f84ef21d1019685e800f00460034027861902160194979813715d228f4597406580c6008a027c00d0046003c25190bd009e41841f4818d2b8a0f9c056801f012a042c25180631461013e011804f00a7018c258404f807a042c0068023001e42f4027805319fa267c62b83891c0202741af4053aabe499411980db12d212a2027c10b001a42f4027955f046600f4006802312d2044a027c03d0216008c85e8053007a042c011800f217a3f3467e8c57009e33d41c48bb909ce3dd2029c11f0225013e07683770446046c7688ecd1d9637641038ece807f08d405f8ff0801b003474a804f007a00fc85e800f094600342a2809318ae0e2401180cf00ca1afc022891500a606aa027c04f0215014e08d806302763af2027d0bd001e128c00685450126033c032803f004607347568e95008b018c9df8a78801b003c25190bd01e24b4c35f800d18ae46dc38285490a8254cc820400d801a1524085400d801e00f401f823909da128c85e80f1019e008c027953320be161c0298211001a568c43e80451f1e32ec0318ed6801b084425192d3001a041a027c04f00a73bfc085404f809e033c108800f094642f407892d3007e08e401181e51e3e01f4083404f807e00f411c800f094642f407892d3028e1b6443e80cf042213b401186bf2826014c655804f01de10d429d8491248a433c7974147819e00fc00790bd028e29d45398b971519051e0678211001e00fc2768023217a051c7568a99025a07fc08d87311619051e067803d004642f41c490c11f1e58d48d840f181e215049d440f1819e003c01f823909da03c477f82110a9242f425191a30046051c7568a990236018c78181451709051e007803d047213b401184a3071206945c28f86820f13b47568935153206e475b40f1801e00f401f823909da) (q (ReplayFast.packedGroup 6 0x25e0ec81670de61b2404b967d0686479204bc1670de61b1c364809683b31bdc89187cf02cf1bdc0ec8c8d03b615c437b84df0672059a0f1c20d287a00d20edc6f709fa448c5b09123291a07660ec8c0d0ded076689181ef1d5e1bda065cf0d29f2345480281cf01963c9c1c641d18e0a16fc2f286e103b2074433b871d0e36463c1c181bb20f24874a0f41d9870e037484d871d2a26483a0e8c5bf0e0a17942198fb283771b0418441b7a0f2557c175418983122cfa02ec05d268106ae02e87528353017441041a780ba1d620d2c05d21f1065e02e90dc8017322400589bd133e29f44b49330831b45840ea417d98220bbc609417582ea173437790cb13aa08045979311165a1ee4312417582ea17340a2817d167e2cbc50c9311165a06345448b330f12104c4d38a9e831b286407e899f23f6076a0bec17d22460cf442c82270206304a0bec5cd028a334c757810306261bda0bac1750b9a11ba0bac5cd0c863c24334821104ce1a620b9c6250022189a0b7c25d07c505aeaa38ce282c715d44cc4157939248b2073c3bb0402039c35186a50bae51fc5414153a6ea0a020a5c81d105e51220a3c3eb02770edc582413799fa04d637e88de82570dbc195412980024c5a08fccbb0237088c37e8006822f1bf400040f180020caa077c6ef022e18340778b330c2e33843639321059e432ca6f88570f5a0d745dd82e1044608a417c40ef81de03c408d93791149046e08d8fcb06ce463ca08869501d9046e377805506622dcc6fa8d2d2056345a078c0f116e5045ea4d9498822b02ac056926c8227040ca0340f18696270a062c367231e0ca40cb40af867a305a04cc305083901be34a82d680530dac9678649059a00a498195b11ca618f43588fc680db191481c85250e0d01ae2a091aa80d31b644c8405f91661acc1c7838d01ba01a4035805f05963a0403787210a7a19cc6f9405f80d601a437086e5034e001c1c7838d0db21aa402f96b90e0e194439385e109fd017e02b82b1036a1b6437286e10d8615042a1806d00be444c37a885910be1fd43998e3901322e7c19e8239200e2baa04cc26d200e2f1c9628bc480bf09ac5f28bcb17ee017c5ec8477258a1384742406d8562150c370806d044608b437085430dca242c057406d8a86150402b86d90cc629644c886f710be1ccc3468239200e27ba035c0690dc21b940d38007071e0e3406e86d90d5201ac03680c50e0e150404c8119208d026604c821109fe1024535822313c637ea062c6e1071a1b64569406f8afe4892036c6e10db21aa4569941280d71b9436c8e2d00aa2bd419e8ba280d31b841c6838f11661b6403481c726aa188403486e10dca0e3c0e681a70db201ac204806d12f20d045d4406d818a289a035c0691d2a0e34459838f038e4d5406e84ff00d65ae42d395b880d7037435882d921a60a3a034c06900d60e342a68721071e0374907406b8db201a403786370dc21b9436c81a7000e01bc1c781b500d201ac0368223153901be1c781b50dc21b94034806b23120e3c0da86e10dca069c034806b00da01bc0038223022d01be37286e1071e06d4034806b231208e41c786e10dca01a40da806b231249da036c6d90dc2102403680a1113e2dd2036c6e10db2102456f889f15b101ae0d3806b15aa0d245b4406b800e01ac4ed834913e501ae1118a9506922bba034c1190db21b843134067887e4e044c5818680bb019c08f805c80cf0d0c02ec0f100ba01a436588ad067a236202ec0f100ba448c033806b11a9019e078805d022659f4033406b81e20174891812880d3017437980f080cf537c465405d8226216402e8067025601ac08d94c301e201541ae86430fc25304a0986ad0d5601a4036833d11fe1dc4474406d81e223543b888bc80d301bc034842e80d72164403806b00de01b409a833d022904d640388ed067a01b2095c0f10dde23dc19e82bc80cf21640958135067a019a09ac8a7069222c2095d4c1100e01ac0378fc300da0cf44768115a4ea23c2036c06b00de04d202ec859100e1f8408980f100d601bc02e805500da0954455811b298204ac7e1833d026901b608a834901e2015442c88c7115a22242e0879b100e1e64078806b00de0bd4036865703f618e401a8413026b22fc93a88c480bb01741a4833f1161017608981152982216402e8137067a03c440387e100d601bc03488ed24ea23c42a1813b03aa10b427a813511d104ee19e806f00d6201c93a88f101e2574402b86ad0d5623fc3b882ef11d104de42c805d01e2201c035806f117e49d446281372ba2015c35686ab11aa1dc498888bc826f01bc0358807117e49d446285430fc203c40348239085a13d445e8135a54e024420983b124990456453833d1145017608d813511620174033c33f1145017642c80f1100e019c035806f00ba23549e182ab0a9a08e428f8c7d118a3f0c43d405d90b2215c81688070fc203c4033806b00de01a408a8239085a4a4c45e805d1189045645886c12ba2045209ac85902360cf43cc8891026a229c0fe806c826b191419e87e102560d2c43f412b8d82218cae788e924f20752094c33d11fd01b6034806d04c903c60789263116a047e19d88b0823723cc19e88c68227238c19e88b481e303c4089811b01e2044c00084df023e04a43cd887b23b6040429f90b7118904a600084df0d7e) (ReplayFast.packedGroup 6 0x405c981407d8016591a035c0551295014e4a08543008a16042bf806b00a619249be811d2b624c0c38e4053808a014c005895a80d70114029800b00d619244ad406b808a0724005805300d60e4438c85430af6015ca0986ab0c72062c8b3895a80d70b344ad40538a8616042bf857b00ae055c2098647236e19fc6e480c10112111a022c05300fa02a490b800b00a601ac03e895b039202a49ce8649263a021c022810680fb01ac9ce930326661c843598f352b6101ae20c87291075014e9e180550016252a01fc6e32bfa4dc401f8f150c1233ea027c6e30d820c1431886350c8a19dc67d95bb0fb2572a005c6c1009e002c2f094128017015c37785130216013c0fd80570d821bbc944805300d601f44a0800b1cfa0cc404b86e527862164430854d0a4617743d2881f0d7a09b416f859d18fa0bc471c847712b101f603e81e10016250203ec06b2512015c37b8861103e022c1a5816904725b1403e408b80d61bdc42f87332512015c377899f13623fdc34591cd066101f64ac8101168101ae02b8c0c80a75ae44a0404f8d8201ac01a40238046013caff826726d1013e00b80528097053c4f5404385a25a72011c02310c601f2011c61d0c2e005c00880350086008c04580251f86527407580b90a121b94a088cd704623e3c168914d27ce419c3608cfd2882176c83c82ff0765008e02180230129010e30e8017065a194c30b8d0b006a187430b80170022194c021800704d6027c450804b004a0a0c07582d1229a527c027404b802200d430e8617000e09ac025809f800e10241118bc1179611cca0d404b806a187400b834680871ce401a861d0c2e005c0088043004a4ab4ae04043809649946a096b5015a2ffc2c590cb00863ce204ac94f011729f430e8017133901f69f28017802e24f44a7800b00221b042a592b2802f194c1678699002e4bbc045863516f6178c22140178ca61b04383801725b601f41678699127a253c30e800b002202c412f811911ea1714a9c8cd5232641748ca81d319120cbcb6c812f1bba33f203ec653059e19b434c4017aa161874198893d002e0a9c08c847103460dea00bc93d0c3a253c04a8653059e1b0413f8707087247ba005c0170d823f0c30e806b0022144c085800a802f3f0c00b8011070a055419483070216565200bc6c100d63f0c03e88cf013e1b040358fc300fa23d416786530d32005c2be819f0c6a5afa00bc653059e00447e186c100d6046447a809f00fa185c9b0905d0c3a128c383837d0d0e09540a485790a4e005c82d80c3157217045bd813d05e6322408590eb060604bc52e8e1707fa4c2c14a82c10f421d7c9ec93e101c638c2097c10b025d052632982cf00223f0c360806b0232027c34c905d0c3a122c03e8ab90c6a4adcb68409f8d8201ac7e1807d11ea0464329893d059e4b6c008809f065202e4284810b20e233540a486990c2e059499686350b82093c0b080d916f604f41068cfd075e219c1498f7482c3202c6f9832f0a79055630e8330813f187455c40958662025202ec6590e1216e417981d9013e51ec0aa903706ea217c55b88350e661e142f7952708a2035c02e41518b0a4e1439b414fa9e62b9a097cf75219503ae8658a5314be291c5da81610fa502d6ae095ff0b8202d47d181e921123a0205ac61d2b82185c32586c11d324da49b780b52939034685688250692051c2ec93a1219604b44f8889b13dd029e8699257092900b601688b701a23bfc016809710b21fd419e80eb184a029c61340eb805a025c42c87a5006a07ec19e80d10fea04bc178814f0c2e03aa0a7c09710b21fd419e814f0d82218440f8103225a304c61a94510ca60f44ae7865703aa463c94385531881053e34e86c9186a440c598412f805a025c42c8035067a03442df86c10dd21fd435282df0c2e03ac176849d225a304c4778c3503c6082c23a8de5186e473c4a38d5881d730f40758c4881a300b404b88590fea0cf42789015130a029e2429506805b185c09780d5005a034411c86ef0172025c430881f014e4f0c77f854d0b3a431c23c8956814f0074097402d81a204bc37780b9005a14242df86e904721b0405391ed035e06847fb8ffd0b323cf2053c6510d82053c05381bb1192561c0bc88e5089500b62df812f0ca2034411c86ef0a1202e4374809710c2207c016815103e2315c77f81ba82a316fc360829302a25c0c65692f10492239c24a402d812e218411c81ed0dde142405c86c1103e078c4319653005a07c4aca97031c7607ce4cf8063063107c636081b50b3e01aca9e402d805a0ba41498de518ae54f496441ed9186230446b84af117504be30b812e83cb2c0c4f482bb15fd059e33d8b02825f0354068823902ce1ba40f28b4316822c0c19d812f2d862c620f2c23909d6025c430881f10be1ccc8ec41db847247643734167812e0344275823910b21fd40f281670c2e03520b3c861103e059c2a992871bc22d020b3cb53168624b41da8b3081a303444a3894081a33a540b3809710ae40b442c88070fea076c0f281ed168603445a241ed812e21643fa81671d2a076c0f28857205a201c0f68b5316c643248ad8b3083db03445aa9567166507965b78b6116a2559c59f41db8a7e5ae20b3c4cb00ae1b0437493132ad219dc36090390b7a0c446814097812e1bcc364816703b21b1c5b4967d27f9)))) (q (q (ReplayFast.packedGroup 6 0x532a016c02300ae1b6437286e10dc600b4204895516be2f64693930714a500b601680230dca002c1ef85470d524b3ca6b402d80163242014c0230d5255a2011c0230052011458d8343005a008c01486d9008a1b0c37a86e51636356405b86e316a62d6401f82bd009e2d040208b550a9e1ecc597404f90be1ccc15d89f0808b1b9401180b7005200b437086e30d86011402786870dea217c4308733103e014c02c8239170e2d9c5918b490456401c94396c5013a195c15882b90a9a153c0da8963294204345424059804600a437280b700a62df401186e5016e014c19e86e3188a199c01140538d8600b40118029009e1bd402286e300a608e40b38861103e4a1cb62819108ee217c39988590fea1f8411590070cae589c14680d3070240e458e840303564b14216807b018d014e02280230d8600b4014804f0dea21643fa86e32a0e00d40fd8485280e125c64e8343125a3202027c6e5004602dc027802901aa00fc754404f80461b9405b834300524f54014803f181501163728023016e00a401686e30d86011402c8487009e1bd442c87f5100e126c1d88b7d090e191c029404f805a008c37280b7008a016424380290c8e1b8c36c86c3007e0af437a885910ae1fd440387ff093612741d88105009e017c1a1908d1941017e4bb8c5d17c5016601480410db2016401f949705790166014804101de1b8437194c51a7e35146968ca707a6389419d926080a7327c62e899a809f008c014803c80831ac435982570e264a62011c6d900822d7c02282bd009e014c0118b8a80a71b644ff86e50dc210243718b6d15f6052c59e404f8db21c9a022c6d90dc21a1c313404184b21b6439380690066013c0208045005a194c7e186d91c3a1b6437084090dc6500402994ef2941014e23b86e50db21ac42a790250d1e515420182b10c721c542b4404f8db21c9c019886300d1011636c94a48083010436c8610808300cc01fc023016900ce01986d918bd00ce01f80330db21b84204930700821214a5240418db21b8ca00403f8db21b9471640338db25772016c6e30db202e2006c00d0dc251d42e392092cfa19dc01980ad005a1afc000803f297a12e471f403f902614b402040338dc219dc38e8385240a48242e3947503be4cf2016c00d0dc219dc38e8385240a3d349b4810f001600b40e48990805b19dc902800b001e144456b80b91fed0036016800d0c4900b6016866b001a188a016c00d231e428c99393690c45006e08586630632339a006c6c100361b64006918f20725384aa1806d01310036006801b1aa655b40e486450d821c1c00085c10c8a1b04019854b005a06cc67d804f036e1792019c50b000100b62a5803f0a15006e3138017016900360e381cf2ada191436087070b4e53840b9400b8dde003400d96b90052002c2d3920902e5002e006801b2d7200a4039820b1d2a002c019802d1fa616f2016c00d005207bc016403380521bbc0b94029801a006c00b86c100be00cc166804500b200a2022c033001a00d477f801b2d72005c0e886f08067003400d96b90ca600cc01a8283087a1ce2019c6ef008a2514006801b0ca62b1c02f836b06d2014c1c2803303922fa42e794be806701c4029800b00be0e140da801b001a08343298ac706d60da402296b90d821704838965300d6416c7b4807d0a9a07d4904871b0a962bcc31a8443091e00ccaaa84dc80fb014c02286ef2a3614349fc40719c220d04281405f808a1bbc02f856880d7241c4b0405f80be006c16682c700a61c7438f800d008a194c9e0802b00e201dc43e95131dc6178c221890480bf014c022800b0dde4e54a0b4053801a006c00b86e10de1011600d800d2cfa005c378401b801a006c77f894080671f646a5401b808a0034360800b006a006c32285c12b3e18b4182904320c61af4a16960b0fb2245c391401b803607bc0058045001a1b0401a8d5f0e4600ca00dc9410016003401a925700364f0c2a6815d001a00d4377930900a606d49c8827302fd006e00680350bba1bbc198800b001a00d492b937f03f60114360801b1bea357c05393988037303437b885910be2184399881f0036076c06a401b8f4a006c1708a8e80a73034483826c808b003437080b50de100ce869942c801b014c00681c306d6017a006c04500aa2aa4006803280bf0114538403380a6002c324803302a60e440c1931d0cfa105c38e82a90e4100ce02286ef0662014c0e48649071a0b1c02f84ff2a26152403e80c0801b0954006804500aa014c377837d00660724993838526da4c0cad8800f1a1a113403e93cb0a1a05ec0b88fbd1dce3c745fd8fff0192064c14681a48067014c0a9806b006601f605692cf2b621aa435580808067014c04a808d0122054c035800b0e0a01f401940818e3611940404033806200ca04ac053001626a42a4809502fe13fc4c3804d012500ce20b8032812b014c00589a90a9249ac03ed00d09fd01ae98e86ef27210036022805300161bbc44081cd001a01ac91c8575263a4e241c8406b86d64702006c0531102002c4ad800d00d60da4a579239011250ca035c6ef00a601148e0400d839a151c440836b001a57dc86b405f870e0e249ba8f4d0dc6017a029c06b008b11bc3778bb10c51002e03e80450af61534005805700a60d7402a8ccb1a1a09b488f81b511ea1c64a85408b8e3a) (q (ReplayFast.packedGroup 6 0xa74991800301ba35f2001c7030e0204e409980030f0e35ca024c03f0d821afc03240478d7e0cc40098695007e4dec3608d6304221afc6bf8da71b4229ac02a8a4f09f2368c02383f51b3d011e01f86c11ac6084435f8d7f14d613fc1698565025a12e46d2870b1b360e1c6be88a90b3209b201fc03f0082358cb56404180821afc19686c1042235fc53589d302860014ae1812d06aa366a020c9131a6d00fe35486af0d7e00fc14f829d180900feb568d63213a1b0410887030d7e0cd4a438d7d13a604cc09f81bf1ae6368c56e84bd0b6100f635f86c104220cc46bf800714d608ec02a89de80671b041858315097a35fc6d38d9b1b4a1c2c09640298d821afc312401d89ee2e82009d1490052004c00e8bac805309b40148033173900a699c8047005202bc02080130c3645242a8802921a2010400e8013067a00f432b925b08064f8ca3380012432201c26f9161252900f60208033028a011c01f801d00264f8c01e8329162a496c65b9000807b00cc9798145008e00fc00993e306521f9458a92192a6a445c01e8fe680534f4c020803325e6004c58b80010c36137c5808029068248644ab40338066381430c8012808f007400986bf28264522014c3c3005100fe0098041007e1864979403fa292004c01f86bf003a504c8ed854900264f8c86582010002137c19e8c13182e563c6084029828e00a4afa403f802600fc9f1823915d2011c5978b3f0002137c00e86bf03120124a098b33084a051c5d090d080932ba401f81890472255c4cf810b037238dc44a8e74808f045c009403f807e01060198e04807f3b5c00940338066010489e4033808e183400e80130d7e00cc9f1800109be00fc8a4941324322ccc0b58bea807f452400993e30002137c0198047003a1afca099219067a183460b916117d500ce023860d0066012401f90ca809300cc86880130d7e0d0c63995d1132900ce019826d002643449799183229100ce009800121a200748ed80470c1a1afc2dc80492ba20654283853f00662cc439a82f703323322024d0d10082012c0248cbe809708e400986bf27e64d62024c2390026000426f85e700fe040c8354047a1a2010400e80130d7e187402393e301360b3c80689872292504c9f9809300920134a9b81c30392086434c4047a19643442f393e3002600041678dcb26c20dfa022d0e3034d01069f180130bce007435f80012196010413795cf018a32ec08d896e8083004c0a291490082007400986bf282652840a28eff0026432c00080450026000426f81450c3a183436c8ae9177a2ee40888bb6808b179c08f4041ad6e129a01fcb171d26212201ecc110776304a019c0130002141c59880130002137c5968909165d004e009801d8c924342009d1490026151c8688a612d724bcc0ba862880274f8c8688a6100661b1438491490136004c00e92f30b82218c0f184ff0de607ec1058861103e00f411c9545165e00a4070859d01ca2cca01eca6100661b1419e8e110226304a00ed0d100661c2404d80130c1a298402a805d012e303442c88070fea43448a4801d067a05f460980a300b6305a00eca6121a200cc362914904722cbc59c928b0b8e2cb4070805b1665004e12a80330e124524530801725e6015404b801d10b2004c19e8239165e17445964033a7c62984005913c8063063419e802982d608e200ec54914c2025c321908b207a1c1c0148091003a0b3c5bd88dd0106210c1c280ec80532b0455d8abf0ee2038455e401d85922aca009c17d160100160028028802301d403b921a800b004400e80b70016301c0028fc300a50016020801d00a6218c0188005045e16f400586ef065a001c0088033191a1bbc0098d591636556c1a186f5057a013c5a04013806a07ec37780130d961bd442f8733007a00fc15e81e50676012a01fc6cb0dea21643d294948027004c37a885f28ae00b45098733007a0aec5cd40138d8e004c4014005803a008c05580bf0cfe00fc02086c10b82579c81c82510e4602642a49427008e232424786bd01ee061400291450e7101060199646807f02fc32490f5049a4c6cabe891128ba0eb2019c01d0016008c335821f0e3606c49829368803b004400e805318f200fc0058032803b002c020801d00165144020800b008a0d14008823909ea191c04b8859001602441108c2b00b21c349fe405996e64eec0a2404580820044005833d03aa13d460383451542310a020c00b005a01040058011007a13d4011809710c2207c42f873300164764593403384da301ca2885d1005b059c1a19206802300b4014801100a6151c00595752d72264a016c0110052151c02996b90dde00b402b836f022a3afc30f402d8a8e4e3a008c029005a014ca08836f004635ec008854716ca3b049bc8d63038a0304a0a80870cc900b63778a9b14c605ca014c00b27c9008e3548023008a002c01495d127c900a6022800b00461aa401486452b9e250a014c045001600cc014802d0dc642b4a7a84e52a8101160148033005a1b645a780450db21b8420486e316da2e2c0ce8b3c808b1b640118947132100ce02280330016008c37286a900b257441ef93d480b300cc029c00b0689011601186a90c8a573c019800b12f900ce01186a900661914ae78068805b1b64016950f005a002ca6b402d805a01060059450805b008c016915d0db2) (ReplayFast.packedGroup 6 0x141c3ef90030109001e01085070db21c7ca708ddd06ce0dbcad9801900ae020403980850dfa0bcc009821700de24647b980870646001c97d859b03ba033c22980d70512011455b40878c020272042c0210026141ca708ddd026901ce0098eb500ee5494472813480a3177c034402180020d1400cc02100e600640288987018e15c48f540518c32031c2b8951e8043006403986d9004201442f1821503d6028a039c50700e6547c30c80190a0e01cca8f84cb130e0f8a039c019010a01cc2a28013003225a409a40858032015c28386d90162004c04281350786014480185450caa2eca042c0190026178c09a40818a0e1b648ac836f0121006600c802b8a8a020200cc02b0a0e021400c80dd015a02a404383e323ea3ad400a85472a21021e0158013010a006428380dd015204d41e1907922ba034a015c0850032037405680a9014a0a847ae88510ae2433468a802b2a3e499c068402b8026345467e90790212049c62b4019810a0a8400c800127de0b6a010ccfd0025006604280190b4a4c94382951305421b6499980c100be34da00cc019016615d401040198026141c043801900560f8c04083c50269021e15086d901820e94ab74021ab66538436c871f010e0304010956e810f538436c871f012611b2042c6d9010a09ec9e68db7010e02bc99288f9010a4f3436c827b1b6e021c057871f01c64904ab740af80ae15dc0b14087810e02ac47c88510191021e0098085279a36dc13d8057007a1b6404385a903961c7ca70894d0c6a1bf46ee891918f614647f983f51fd5021e06f8085819a414400080870e0a09f447c812b010a038c2ba80c6810b0334000905111f2021c09587050a8a09f42a380e10db2036404285b30ae2042c05790a301ca049c07980f50c6601c2072c0870a8e033406c810b18ad02be2d990510002015c36c82b3129a02bc828830701e102be19582ff056a02ba071c0c1242a5672070c619078603460098057048233f2066c0870a8e15142d580cd0026141c36c8cd7026a499483c80a901a5033604385a52cf1032e8f58134810f020406580131b6e1b64043861d0786186c66b8134810f23e406580871b6e1b641d180cd01a241e4069c127002b1bf400a40d1802604d4a8f80d100371bf43038bff003503462ff87390c4503360068ed2810f020c8ae8087189a0f0c053c0131b6e1b641d1862309963afc06094750656029c46f40cb91f2000482885ad0aee15d406580ab019a3afc19540cd8192457404186228197416c2da40c980024f92063c3f329c103160bf900302b900a6943822b200e118414680288007000c0b740c38006060205fc0030f1d02d600181f48163000c6af40af800603ea053c0031c7d028e00191f2813f000c5b8409d8006159a04dc0030a3902660019412812b000c8db4093800626fa048c00323d9023600190328107000c76040818006414a03fc003256501f60018caa80f7000c8af40798006464203bc003119101d6001933680e7000c13c407180061af2036cedb1306040c4a9406b8006482a034c0030e0d01962a0803c80bf19ac38d405b8006573c0e6806680b3000c854405580064fca014d2872d8a00a40c8819680a7000cae8404f80060b3c3278897282600f2026c0630025012e46f8012807b004c025833d0079012e00980631439012611c84f30935011e06981968083000c48a403f8772004a01ec06313e900ee23a80128053035c0de85a280075ab400187010d3219a4014403387f6004a001c0030066418436086bf255e18a2019c0330026000c36086bf007e36bc49083ff078636c420f86290a121a1c6b186950b2608446d98d83007a115401d847e807f004c00186bf07ea00fa019c6c104aa0844019803d8026000c38186c10e0200f46b483f507f6359c6b28d61078500f636086bf0c4a000c3818701007a361402090610c0e5a542208d8b1b5608ec1bc40418026000c35f8daf007f0fdc2878db4807b004c00186bf07ea0fec1ff803d0a1e36c201ec0030d7e5a544274033807e0954019829b00061c0c35f803d269216d405c82631b0d00f601e8013000635fc6d184f92a1a432201fc6bf0006143a019c70300061c0403c86c100660f0c6b0803f00260fd46ca825b1b0900ce03c80030e061c0401980411ac2011c01f40418d821afc6688255000a256c020809701a22162023c03300260fbc00186bf008e096c2878d86808f000c35f850f1b2d00fe6c1825b1b2500ce6c0825b1b21000e01486c10d561afc0198047009a00cc01486c10d561afc025803f00061abc01986a900920c7c1c48047024600a438186c10d7e0f84266801300ca18a42d782111c4232246c38899110e36f410d8d8c809b1304025d4bb0d2a18a2024c03f070e0e0c0248d7d027e368a024c03f070e011c25e92d0808f00cc001803f00521aa4357832307065a42019c003007e0df401486af0d5a1804303803310ea01240258383008e35c40988d6d0d82004c22d8f48808f1afc0668139026635ac6bb8d791aea042c22f8299031e057c0d48775008e0702025d2811ae500ce001803f0d821afc18580331afe0194108403380060c2c01f80290c02463c36086bf03f60194314884314d6256c01980ca80930e241c392a0808f164c289403d8d821afc108812080070124023953121ae00fc35f8331007a))) (q (ReplayFast.packedGroup 6 0x12402b8fc0811302247f940998126022e029809080ff004c73c403983e603f403f808b039a34ac2a380390dfa290a045c053012501fe2a3807e80730e4c03480db04ee00e2044cff90a323c6a041c0a90402009203ec043008200f2009c3f1002501ee1e9801280ef13cc009403d8a6e00f203ac4130079017e20d803c80af15e401e40498afa00f2022c5430079010e245803c802f005c04e4035a95a42bcb084025809a00d200dc47700e9001e003801b06fa5142003c0170026187400d837d00860094022864f2c1e00f42438007180e259c1dc91792a09001e003821d003501168d0801b802e187402293790092129c00d40498086011402a801300ae20c43278099007a51442438025000e017c5928b190336012202fcae50ff220a419e8c090eba2ff202bc61d180d011600d930d0689010e00d835d27c9006e022801b002e1b640128dc102522b3c02f805709660d6c6a980130c3a1bf402188de80bf02fc1f24057802e1b640948057026a004a02bc01700361b6430e80250786408c3268151043e02bc00d8395002d011600d8057002e1b6400380768087116ca0f401b802e0004003801b1b82142a00dc0170db25aac03d808b004a005c36c805f2d5601ec00980010dfa006c326861d000e142c09b8565008a01f4a81804280f701ec044801680f7005c00096ab000e0b4c2b2850a80bf02fc9fa4057802e1b64321866b00be015c31c852500d1015e00b86d900be160410f921116fe1adc04180e300f6383416880570113003470480008107005c36c8643242601a203bd577286e017a02bc05503ed01062bd803c802f025400b8092804b009430d8092804b009430d8016804b186c04a40078082001c012807500ae0d2403b4057800e005c0418088804b015c003841f004635ec321866b004a0c7410f957d002e01ea012c41f0136008c012409b883e015c011809a804b015c54095771af60092058c473002502be1b9838b06e1005e167864f0d32005c7324005800a322a054c0051ddd029e00295dc81470014750409d800a184204bc005081102560028b28812700143934091800a2642047c00518b5023600290fe811300144ce4087800a234a042c005189502060028b6c80ef00145644075800a2d3a037c005162501b60028afa80c700145af4061800a31a202ec005186101660028c64809f001461f4047800a23f201ac00513fd00b68a5803c8053151404a40258c920934337957c8023171c00880ab0176093456640058026018c002400b88f2004a004c477250a00a2002c009006a198401a868d005a00143778013004a14143318005001600d437b885f10c21ccc40f833d142e28a41a4822b200e5b1494385570ab219741a18046806b00244fc898f000a002c2c994c71402249485d8861103e016401a89ef009e198c23b928713a2420c2a6820b041a018401e404f800a28040058593298e42ec42b902d131e2494509804f13a101664c78925005b218c4e8402b8d9e00f2005c00b047227444f480531301002e19e89d10d1a014c0ea400980120f7c03a8053016d0026015931100160024016402ba8a2002e009809710b2002427f81fb2afe04ec19e94d0801301d432a806f00ea00ac004800b067a01b2005c009011e025c42c822704025804004808f012e21641138201296a023c04b88590fea01d432a8fb500b200f2004c00b27ca0024005c54900fe1a7a004c08f00ea00ac11c800b012e217c399807701aa216c02e893101020024009865728d90206362803d0aa21ecc0094077811e01d40158239012e215c8168655059e0b0c01e88970472002c04b88590fea2d847958fb480eb0d142e6895b005e2502039c099007901be2a4806880b714d401e40518026373446f402f8a92025200cc00100261c140e6805b0031008632886551551007e1da8012803715240354019826a1bf400c85b10a7e151438293c50a0e3774830903920c2006c12083e68037042c01e802f02b64cbc07f8fe71fc2146478b40198a0e00648a9802f0195006637e8507026a47ac00aceb5283d001e0108013002a04d401080070a0e47ac75a85770aea47d42d486fd283d005600a8021000e0f0c2d28050802b008400385a90aea006498c801501560a8400d801f251a0ef403790590ca219349d580730d061d82039c01306da0cac022406f80ea007e00d80150042001c2d285a90aea141c02b80ab00261b640ac806f0216004c6f1801f07c604d200dc0150156008498c80070b4a006c03986510c9a029a039c01b0042004c283961300df418409a401b8042001c2d285a900ce023200ac0212632001c2d285a90aea15dc02b86d901820054044801b00ce4e2c1cf806f02fe031497d8efd0b8201c2037c79d11ca170403b401b8c8e431200ad319000e15dc2ba80c1002a008437e80070aea004c28380190422011497292672d12377430d844301b6006a022c21102163dcc218891e802b011401080070b52176c0408014808b008400380130c324b9409a4007800e1b640428045078615142d88f7d010a01141e185450b624c64a708fcf021e188a022c0210a0e001c8ac804524723a540068014808b008436c80070a0e02148ac94e10656176c0398f7d283d001e00386fd0041001e00395b329c2008428380570db2021c02285db0109011600386b90042) (q (ReplayFast.packedGroup 6 0x11dc90f86570cb230ec324861924b601cc53d8012802f0044004833d00160bcc0818015800a000c0e681d5036a001c0af800109be142c0c684a30b46075c40d816d0eca3c6c2fe81408023001400181cd00120cf40ea81b50002137c02a8ab1225a040c628807300460082005c00b0cae00440178005000607340da80070012000426f833d0692075400a945727ae2ab461786d1052e01cc32983c30062007c7f14015802a00140018009067a07340ea8349036a000426f8aa3184a040c62880730ca6008c6164015800a000c004833d039a07540da800109be487a008c0050016195c00181cd036a001c004800109be0cf43078ab103aa015490f8c32801700440058003039a001c004833d0c1e07540118c40802300140058003039a001c004800109be0cf45588c4118c2218cb5c8103006205e40eb400b809a005400181cd000e198c00b8011001601540504017800a48641e183791fc500560028003039a001c00486191dfe013433180111ff619646c7400f867a0022001c003072600541398eeb002a000c003804d0cc6004479d81331dca0014000850b12d20062001c005002a0e3c000800300a6142c00783c320f2176cac2941f035a027c092400f800a000c02980010a16001c00a804b0982013433180110035000e002801500060f0c1c980072a620e3c16e80010096003c28583e31d6a4952007c0050786012c00085070972005c0074003800e0e3c1c9801505ba000c83c958520f9000e00286190726001ca98838f05ba000c2f28705030e3ad41f2804a800700140008393000e54c435c85c30006012a00cc4c10095005600280190002142c02a838f07260a7c00382d900ae3bfc22d804b09823b84019801a800f0014ad180050c3a0f0c00380150422261c074804a802b0f0c00b8f70800f001430e83c30c36001c00081fb002a04b40128027003a154491c8adc804f4b940254025804a0e4c34b8072804b001430e800703f6005409683c30c3600040e680510a162b7400e85510086011402d92b1009500761e18fe7002f01341bc40158c9e11c403c8b7a801f08447b88f371fc62b0c7f34009800a000437e8005001e042c00480010a1600e400a8e77009a005c98a4015800a003c08580090002142c01c80170786186402689fb2b8a27cc03d8e78801f001400480010a16005c0e68547003a43dc94d91db278a06c400a804b2b0a003a00ac46923d647d400a4019800a0064a414023800a002c00084df007e4a9c40c89e0802f001400480010052142a004c0050002141c11c80090162005c02689ee802f001400b95a3002e008c0268005002e001c0008507047227c450082e71249008e032806a802f0014000850704720024005804d0cc5004e00291db2a6a004a004c0050002141c11c804d002e12f401193c3140200244fd84df004a187433181e70aa20ca44f884c1004e042c492831900fe00d2013c0050c3a01cc3b08012804b013400489fb13f2188c2dc8024801300140008507047201344f489f109be186430d89f90cc600fc01a92a7124a0cfc40c8845243200244f74023800a013401189f90c3a000400b84bd098212dc36e85c10c3201c40798125017602f4a5495570d0a280437e8c828047001400b804d13e2000425e803f004627ec2dc80250cc61eec07c94d514010096002804d13e200fc00085070472137c3218035124a568c039821313dd008e00280170002130425b86dd0b8e01c406181250dfa555ca5c4017809a001400080170037001455786fd21a9005e002802301fa222c00d815f0002141c11c86dd036a07240b6817702f21bf47058037002e0e1c7dd802500fa009c38c933d08ce0222012c00513e20004283823909be0df45008c51007a0984142886c802f001400086fd036a137c1c682b1002e1c94331402383ba007608b80048037001400086fd0216077200bc69700d10046005803b1481003e0c38067278d00160128091000a003c02a8092800b001419e8103009d001605380170126014c19e800503aa0184008808f01460214962923f0fea195c32c8819012e19242ce925b00560102008c093002e014c19e806103aa001402c802d0152039c113805d10de006ca358097002200742a48655004500b6023805303aa005c431805d0082018c04b86590d9a0124842854d0aa200b4022804315e6017c02d406380ee007c62c84a101361ff416f869080b3024c00b8053067a01840ea800503f6020c431805d0082012404b8fa700ee41e404e40498cb21b34842822b0a9a1544422804500861f8402d8403106e0ec439c404183aa11dc02e402b974201d2011c0750056508c024401b8a9a1544015400f80b20234049806f001e128c2c9809500b2001c05c850d067a006c32480730a9e44ec1b0833700da0d9c804400f812601640408059067a02540118087001e1c7c1b5800d06ae4c749c8400f8b0a021c04a8583263a018c0208487012201640068649001e0e44a2983670e3207ec05a806d2c1a40e4172925b0152509404b4081867a0202037c09300de022c11c406f867a01660498099014a0174027802300de001c02c81d50f7e13dcad440a58c9201a40228090813b239428981031d3d015e05680ab014a015ca66409b80860532009cfe300263fb200dc23900360af202bc1c315c100f6021803d0093) (ReplayFast.packedGroup 2 0x4d1426001408b800906960004007804d125100060028003039a00040068c4d014200140008003001a31340038b11000a000c000800d189a3bfc896802315510006003800900160bcc19e834900024f5c556810300aa0052000c00500060734004833d03aa06d400084df0022005c620912d184a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37341 : (runProg 6 (evenMask 217) (s37341,get4 s37341 0) p37341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h30 h64 h68 h76 h84 h90 h93 h100 h104 h106 h116 h117 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37341 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3718,(R Z7767 u28 28),(R u1 Z4 1)⟩,⟨Z879,(R (R Z5087 u84 84) u90 90),Z879,Z879⟩,⟨(R Z1839 u52 52),(R Z5512 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2646 116),Z6978,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z270,(R Z4068 u93 93),Z270,Z270⟩,⟨(R Z1127 u94 94),(R Z5200 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2055,Z5599,Z2055,Z2055⟩,⟨Z2868,(R Z7136 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u12 Z453 12),(R Z4422 u100 100),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1369,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1369,Z1369⟩,⟨(R u12 Z2260 12),Z5736,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3204 126),(R Z7283 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4968 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u30 Z1620 30),(R Z5400 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2443,Z6370,Z2443,Z2443⟩,⟨Z3498,(R Z7547 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7845 u104 104),(R u65 Z25 65)⟩,⟨Z922,(R (R Z5109 u84 84) u93 93),Z922,Z922⟩,⟨Z1925,(R (R Z5530 u93 93) u100 100),Z1925,Z1925⟩,⟨(R u116 (R Z2714 u84 84) 116),Z7045,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4184 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R (R Z5223 u93 93) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5622,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),(R Z7164 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,Z4698,Z535,Z535⟩,⟨Z1390,(R Z5345 u90 90),Z1390,Z1390⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5772 u106 106),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7370,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4992 u100 100) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R Z5422 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6550 u28 28) u104 104),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3547,Z7605,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5141 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1971 u104 104),(R (R Z5550 u93 93) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7082,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4276 u90 90) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1206,(R Z5257 u100 100),Z1206,Z1206⟩,⟨Z2224,(R Z5658 u100 100),Z2224,Z2224⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7208,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4923 u93 93),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5363 u90 90) u106 106),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2382 126),Z5818,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,Z7461,Z3357,Z3357⟩⟩,⟨⟨Z782,Z5024,Z782,Z782⟩,⟨Z1757,(R Z5452 u100 100),Z1757,Z1757⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6889,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3633,Z7697,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),Z3863,(R u12 (R u4 Z159 4) 12),(R u12 (R u4 Z159 4) 12)⟩,⟨(R u30 Z1090 30),(R Z5165 u84 84),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1997 7),(R Z5576 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2848 u53 53),Z7103,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z387,Z4358,Z387,Z387⟩,⟨(R u57 Z1239 57),Z5301,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z5682 u100 100),Z2243,Z2243⟩,⟨(R u121 Z3055 121),(R Z7249 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z653,(R Z4945 u90 90),Z653,Z653⟩,⟨Z1579,(R (R Z5381 u90 90) u106 106),Z1579,Z1579⟩,⟨Z2423,Z6030,Z2423,Z2423⟩,⟨Z3427,Z7497,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z817 1),(R Z5070 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1808,Z5475,Z1808,Z1808⟩,⟨(R u116 Z2599 116),Z6909,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3672,(R Z7742 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R Z7787 u104 104),(R u1 Z12 1)⟩,⟨Z887,(R Z5093 u84 84),Z887,Z887⟩,⟨(R Z1895 u53 53),(R Z5516 u93 93),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2651,(R Z6995 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z288,(R (R Z4127 u84 84) u90 90),Z288,Z288⟩,⟨(R u7 Z1135 7),(R Z5205 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z5607,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2888,Z7145,Z2888,Z2888⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4478 u100 100),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1374,(R (R Z5332 u90 90) u93 93),Z1374,Z1374⟩,⟨(R (R Z2289 u100 100) u106 106),Z5751,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3211,(R Z7297 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z705,(R Z4972 u93 93),Z705,Z705⟩,⟨Z1649,(R Z5405 u90 90),Z1649,Z1649⟩,⟨Z2449,(R Z6410 u28 28),Z2449,Z2449⟩,⟨Z3505,(R Z7568 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u3 3),(R (R Z5114 u84 84) u93 93),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5534 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7054,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4200 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z5229 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z5629,Z2198,Z2198⟩,⟨(R u121 Z2949 121),Z7181,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4907 u84 84) u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1427,(R Z5350 u90 90),Z1427,Z1427⟩,⟨Z2326,(R Z5780 u106 106),Z2326,Z2326⟩,⟨Z3319,Z7407,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z745 71),(R Z4997 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5429 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,Z6602,Z2487,Z2487⟩,⟨Z3569,Z7614,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1047 u53 53),(R Z5147 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1975,(R Z5556 u93 93),Z1975,Z1975⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7087,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4292 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1212,Z5266,Z1212,Z1212⟩,⟨Z2230,(R (R Z5664 u100 100) u106 106),Z2230,Z2230⟩,⟨(R u57 Z3021 57),(R Z7217 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z620,(R Z4927 u106 106),Z620,Z620⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5367 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u126 Z2394 126),Z5831,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,(R Z7469 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z798,Z5045,Z798,Z798⟩,⟨(R (R Z1762 u100 100) u106 106),Z5457,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6893,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3644,Z7708,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5176 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R Z5586 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2852 117),(R Z7118 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4379 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R Z5315 u90 90) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,(R Z5688 u100 100),Z2247,Z2247⟩,⟨(R u121 Z3059 121),(R Z7254 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4950 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1588,(R Z5385 u90 90),Z1588,Z1588⟩,⟨Z2428,(R Z6082 u104 104),Z2428,Z2428⟩,⟨Z3441,Z7513,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u100 100),Z5481,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2625,Z6913,Z2625,Z2625⟩,⟨Z3690,(R Z7747 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,Z7804,(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5101 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u117 Z1903 117),(R (R Z5521 u93 93) u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2658,Z7012,Z2658,Z2658⟩⟩,⟨⟨Z293,(R (R Z4135 u84 84) u93 93),Z293,Z293⟩,⟨(R u7 Z1143 7),(R Z5210 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),(R Z5611 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z2905 116),Z7149,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4502 u100 100),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1378,(R (R Z5337 u90 90) u93 93),Z1378,Z1378⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5759 u106 106),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7316,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4977 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5410 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2453,Z6462,Z2453,Z2453⟩,⟨Z3519,(R Z7588 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R Z5127 u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5540 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u117 Z2757 117),Z7064,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4259 u90 90) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R Z5234 u93 93),Z1182,Z1182⟩,⟨Z2212,Z5636,Z2212,Z2212⟩,⟨(R u121 Z2955 121),Z7193,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),(R Z4913 u84 84),(R u12 (R u4 Z548 4) 12),(R u12 (R u4 Z548 4) 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5354 u90 90) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2336,Z5794,Z2336,Z2336⟩,⟨Z3333,(R Z7434 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),Z5005,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z5434,Z1712,Z1712⟩,⟨(R (R Z2504 u104 104) u128 128),Z6638,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3575,(R Z7648 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1062 117),(R (R Z5152 u84 84) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1984 7),(R Z5560 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),Z7092,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4307 u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1224,(R Z5274 u106 106),Z1224,Z1224⟩,⟨Z2235,(R (R Z5670 u100 100) u106 106),Z2235,Z2235⟩,⟨(R u57 Z3031 57),Z7223,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z629,(R Z4937 u90 90),Z629,Z629⟩,⟨Z1554,(R Z5372 u90 90),Z1554,Z1554⟩,⟨Z2404,Z5842,Z2404,Z2404⟩,⟨Z3382,(R Z7479 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5059 u84 84) u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1771,(R Z5466 u106 106),Z1771,Z1771⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6897,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3651,(R Z7724 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R Z5192 u84 84),Z1112,Z1112⟩,⟨Z2038,(R Z5590 u100 100),Z2038,Z2038⟩,⟨Z2856,(R Z7123 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z424 65),(R Z4391 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5319 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u12 Z2252 12),(R Z5699 u100 100),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7266,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z682,(R Z4956 u106 106),Z682,Z682⟩,⟨(R Z1600 u93 93),(R Z5390 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2433,Z6174,Z2433,Z2433⟩,⟨Z3447,(R Z7523 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z5492,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2635 u52 52),Z6928,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3696,(R Z7751 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7814,(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5105 u84 84) u93 93) u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1911 117),(R (R Z5525 u93 93) u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u116 Z2694 116),Z7040,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z297,(R Z4168 u84 84),Z297,Z297⟩,⟨(R u7 Z1149 7),Z5216,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R Z5616 u106 106),Z2151,Z2151⟩,⟨(R (R Z2928 u104 104) u128 128),Z7155,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4562 u106 106),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1386,(R Z5341 u90 90),Z1386,Z1386⟩,⟨Z2310,(R Z5766 u106 106),Z2310,Z2310⟩,⟨Z3257,(R Z7355 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z722 7),(R Z4981 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z5417 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6518,Z2463,Z2463⟩,⟨Z3528,(R (R Z7592 u28 28) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3821,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z971,(R (R Z5133 u84 84) u100 100),Z971,Z971⟩,⟨Z1959,(R (R Z5544 u93 93) u106 106),Z1959,Z1959⟩,⟨(R (R u117 Z2766 117) u125 125),Z7075,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4267 u90 90) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,(R Z5247 u100 100),Z1197,Z1197⟩,⟨Z2220,(R (R Z5653 u100 100) u106 106),Z2220,Z2220⟩,⟨(R u121 Z2962 121),Z7202,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),(R Z4919 u84 84),(R u12 (R u4 Z557 4) 12),(R u12 (R u4 Z557 4) 12)⟩,⟨Z1461,(R (R Z5358 u90 90) u100 100),Z1461,Z1461⟩,⟨(R Z2345 u125 125),Z5802,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3341,(R Z7446 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z771 12),(R Z5016 u106 106),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1726,(R (R Z5444 u100 100) u106 106),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6885,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z7688 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3859,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1079,(R Z5158 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z5566 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,Z7099,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z362 71),(R Z4315 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u84 84),Z5287,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2239,(R Z5677 u100 100),Z2239,Z2239⟩,⟨(R u121 Z3045 121),(R Z7238 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4941 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1566,(R (R Z5376 u90 90) u106 106),Z1566,Z1566⟩,⟨Z2411,Z5851,Z2411,Z2411⟩,⟨Z3388,(R Z7491 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5063 u84 84) u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1788 u3 3),(R Z5471 u106 106),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6904,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3661,(R (R Z7736 u28 28) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z247,(R Z3927 u100 100),Z247,Z247⟩,⟨Z1121,(R (R Z5196 u90 90) u100 100),Z1121,Z1121⟩,⟨Z2047,(R Z5595 u100 100),Z2047,Z2047⟩,⟨(R u117 Z2863 117),(R Z7130 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4414 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z5324 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2256,(R Z5712 u106 106),Z2256,Z2256⟩,⟨(R u116 Z3105 116),(R Z7273 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z691,Z4964,Z691,Z691⟩,⟨Z1604,(R Z5395 u90 90),Z1604,Z1604⟩,⟨Z2438,Z6230,Z2438,Z2438⟩,⟨Z3489,(R Z7528 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z859,(R (R Z5082 u84 84) u90 90),Z859,Z859⟩,⟨Z1829,Z5508,Z1829,Z1829⟩,⟨(R u116 Z2642 116),Z6942,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3712,(R (R Z7760 u28 28) u104 104),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,Z7769,(R u1 Z5 1)⟩,⟨Z882,(R (R Z5088 u84 84) u93 93),Z882,Z882⟩,⟨Z1871,(R Z5513 u93 93),Z1871,Z1871⟩,⟨(R u116 Z2647 116),(R Z6982 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z271,(R Z4083 u106 106),Z271,Z271⟩,⟨(R Z1128 u94 94),(R Z5201 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,Z5600,Z2083,Z2083⟩,⟨Z2869,Z7137,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z456 12),Z4467,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1370,(R (R Z5329 u90 90) u93 93),Z1370,Z1370⟩,⟨(R u12 Z2261 12),Z5738,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3205 126),Z7287,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4969 u93 93) u106 106),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1637,(R Z5401 u90 90),Z1637,Z1637⟩,⟨Z2444,Z6374,Z2444,Z2444⟩,⟨Z3500,Z7548,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R Z5110 u84 84) u93 93),Z926,Z926⟩,⟨Z1928,(R (R Z5531 u93 93) u100 100),Z1928,Z1928⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7046,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4191 u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1167 71),(R Z5224 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z5624,Z2189,Z2189⟩,⟨(R u57 Z2946 57),Z7167,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z538,(R Z4904 u84 84),Z538,Z538⟩,⟨Z1391,(R Z5346 u90 90),Z1391,Z1391⟩,⟨Z2322,(R Z5773 u106 106),Z2322,Z2322⟩,⟨(R Z3263 u125 125),Z7398,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4994 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z5425 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6554 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3550,(R Z7607 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5142 u84 84),Z1023,Z1023⟩,⟨(R Z1972 u104 104),(R Z5552 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7083,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z334,(R Z4280 u90 90),Z334,Z334⟩,⟨Z1207,(R Z5258 u106 106),Z1207,Z1207⟩,⟨Z2225,(R Z5661 u100 100),Z2225,Z2225⟩,⟨Z3018,(R Z7210 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z599,Z4924,Z599,Z599⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5364 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2384 126),Z5821,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3359,(R Z7463 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z787,Z5030,Z787,Z787⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5453 u100 100),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u121 Z2541 121),Z6890,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R Z7700 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z3864,(R u12 (R u4 Z161 4) 12),(R u12 (R u4 Z161 4) 12)⟩,⟨(R u30 Z1093 30),(R Z5171 u84 84),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2016 71),(R Z5579 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2849 u53 53),Z7104,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4371 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5302,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,(R Z5684 u100 100),Z2244,Z2244⟩,⟨(R u121 Z3056 121),(R Z7250 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z654,(R Z4946 u90 90),Z654,Z654⟩,⟨Z1584,(R Z5382 u90 90),Z1584,Z1584⟩,⟨Z2425,(R Z6062 u28 28),Z2425,Z2425⟩,⟨Z3430,Z7503,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z821 1),(R Z5071 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1813 u100 100),Z5478,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2602 116),Z6910,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3675,(R (R Z7743 u28 28) u104 104),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3750,Z7791,(R u1 Z13 1)⟩,⟨Z897,(R Z5095 u84 84),Z897,Z897⟩,⟨(R Z1897 u53 53),(R Z5518 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2655,(R (R Z6996 u28 28) u104 104),Z2655,Z2655⟩⟩,⟨⟨Z289,(R (R Z4128 u84 84) u90 90),Z289,Z289⟩,⟨(R u7 Z1137 7),(R Z5206 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),(R Z5608 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7146,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4486 u100 100),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1375,(R (R Z5333 u90 90) u93 93),Z1375,Z1375⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z5754 u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3231,Z7303,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z707 7),(R Z4973 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1653 u94 94),(R Z5406 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2450,(R Z6430 u104 104),Z2450,Z2450⟩,⟨Z3506,(R Z7578 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u3 3),(R (R Z5117 u84 84) u106 106),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z1946 u46 46),(R Z5535 u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2748 117),Z7055,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4231,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z5230 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2202,Z5630,Z2202,Z2202⟩,⟨(R u121 Z2951 121),Z7184,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4909 u84 84) u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5351 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2328,(R Z5787 u106 106),Z2328,Z2328⟩,⟨Z3322,Z7412,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z746 71),(R Z5000 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R Z5431 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2493,(R Z6610 u104 104),Z2493,Z2493⟩,⟨Z3570,(R Z7623 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1049 u53 53),(R (R Z5148 u84 84) u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1976 u104 104),(R Z5557 u93 93),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2809 126),Z7088,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4295 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1217,Z5267,Z1217,Z1217⟩,⟨Z2232,(R (R Z5665 u100 100) u106 106),Z2232,Z2232⟩,⟨(R u57 Z3022 57),Z7219,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z621,Z4929,Z621,Z621⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5368 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2396 u106 106),Z5835,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3376,Z7470,Z3376,Z3376⟩⟩,⟨⟨Z799,Z5046,Z799,Z799⟩,⟨(R Z1763 u106 106),Z5462,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6894,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3645,(R Z7713 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,(R Z5181 u84 84),Z1106,Z1106⟩,⟨(R u71 Z2022 71),(R Z5587 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2853 117),Z7119,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4380 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5316 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2248,(R Z5691 u100 100),Z2248,Z2248⟩,⟨(R u121 Z3060 121),Z7258,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4951 u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1589,(R Z5387 u90 90),Z1589,Z1589⟩,⟨Z2429,Z6102,Z2429,Z2429⟩,⟨Z3443,Z7515,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5075 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z5485,Z1817,Z1817⟩,⟨Z2630,Z6918,Z2630,Z2630⟩,⟨Z3691,(R Z7748 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R Z7808 u104 104),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),(R (R Z5102 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1905 117),(R (R (R Z5522 u93 93) u100 100) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2659,Z7018,Z2659,Z2659⟩⟩,⟨⟨Z294,(R (R Z4142 u84 84) u100 100),Z294,Z294⟩,⟨(R u7 Z1145 7),(R Z5212 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z5612 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2908,Z7152,Z2908,Z2908⟩⟩,⟨⟨Z493,(R Z4510 u100 100),Z493,Z493⟩,⟨Z1379,(R (R Z5338 u90 90) u93 93),Z1379,Z1379⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z5760 u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3254,(R Z7322 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z716 7),(R Z4978 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5411 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2454,Z6466,Z2454,Z2454⟩,⟨Z3521,(R Z7589 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5128 u84 84) u100 100) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,(R Z5541 u93 93),Z1955,Z1955⟩,⟨(R u117 Z2758 117),Z7068,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4260 u90 90) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1183,(R Z5235 u100 100),Z1183,Z1183⟩,⟨Z2216,Z5637,Z2216,Z2216⟩,⟨(R u121 Z2956 121),Z7195,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4914 u84 84),(R u12 (R u4 Z551 4) 12),(R u12 (R u4 Z551 4) 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5355 u90 90) u100 100),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2339,Z5796,Z2339,Z2339⟩,⟨Z3335,Z7440,Z3335,Z3335⟩⟩,⟨⟨Z754,Z5010,Z754,Z754⟩,⟨Z1720,Z5435,Z1720,Z1720⟩,⟨(R (R Z2505 u104 104) u128 128),Z6650,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3579,Z7660,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z5155 u84 84) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),(R Z5563 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2816 126),Z7096,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4308 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1228,(R Z5275 u106 106),Z1228,Z1228⟩,⟨Z2236,(R (R Z5671 u100 100) u106 106),Z2236,Z2236⟩,⟨(R u57 Z3032 57),Z7227,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z632,(R (R Z4938 u90 90) u93 93),Z632,Z632⟩,⟨Z1557,(R (R Z5373 u90 90) u106 106),Z1557,Z1557⟩,⟨Z2407,Z5845,Z2407,Z2407⟩,⟨Z3384,(R Z7480 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z806 u76 76),(R Z5060 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1773,(R Z5467 u106 106),Z1773,Z1773⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6898,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3653,Z7727,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3884,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R Z5193 u90 90),Z1114,Z1114⟩,⟨Z2041,(R Z5591 u100 100),Z2041,Z2041⟩,⟨Z2859,Z7124,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),(R Z4399 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5320 u90 90),Z1341,Z1341⟩,⟨Z2253,(R Z5701 u100 100),Z2253,Z2253⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7267 u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z683,Z4957,Z683,Z683⟩,⟨(R Z1601 u93 93),(R Z5391 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2434,(R Z6194 u28 28),Z2434,Z2434⟩,⟨Z3449,(R Z7524 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5079 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,Z5493,Z1823,Z1823⟩,⟨(R Z2637 u52 52),Z6932,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3707,(R (R Z7754 u28 28) u104 104),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R Z7823 u104 104),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5106 u84 84) u93 93),Z917,Z917⟩,⟨(R u117 Z1914 117),(R (R Z5526 u93 93) u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u116 Z2697 116),Z7042,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z298,(R Z4172 u84 84),Z298,Z298⟩,⟨(R u71 Z1158 71),Z5219,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5617,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2939 57),Z7157,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4563 u106 106),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1387,(R (R Z5342 u90 90) u106 106),Z1387,Z1387⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5768 u106 106),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7357 u28 28) u104 104),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4985,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5418 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R Z6534 u28 28),Z2472,Z2472⟩,⟨Z3530,(R Z7593 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3822,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5136 u84 84) u100 100),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1960,(R (R Z5546 u93 93) u106 106),Z1960,Z1960⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7077 u104 104),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4268 u90 90) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1200,(R (R Z5248 u100 100) u106 106),Z1200,Z1200⟩,⟨Z2221,(R Z5654 u100 100),Z2221,Z2221⟩,⟨(R u121 Z2963 121),Z7203,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4920 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5360 u90 90) u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2346 u125 125),Z5806,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3351,(R (R Z7448 u28 28) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z774,(R Z5018 u106 106),Z774,Z774⟩,⟨Z1729,(R Z5446 u100 100),Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z6886,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3613,(R (R Z7692 u28 28) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z155 4) 12),Z3860,(R u12 (R u4 Z155 4) 12),(R u12 (R u4 Z155 4) 12)⟩,⟨Z1082,(R Z5159 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1993 7),(R Z5570 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2832,Z7100,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z363 71),(R Z4316 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),Z5289,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2240,(R Z5678 u100 100),Z2240,Z2240⟩,⟨(R u121 Z3046 121),Z7241,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4942 u90 90) u106 106),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1569,(R (R Z5377 u90 90) u106 106),Z1569,Z1569⟩,⟨Z2412,Z5856,Z2412,Z2412⟩,⟨Z3390,Z7492,Z3390,Z3390⟩⟩,⟨⟨(R Z810 u76 76),(R Z5064 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1790 u3 3),(R Z5472 u106 106),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u116 Z2589 116),Z6905,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3663,(R Z7737 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z267,(R Z4059 u90 90),Z267,Z267⟩,⟨(R Z1123 u94 94),(R Z5197 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2052,(R Z5596 u100 100),Z2052,Z2052⟩,⟨(R u117 Z2864 117),(R (R Z7132 u28 28) u104 104),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z436,(R Z4415 u93 93),Z436,Z436⟩,⟨(R Z1364 u28 28),(R Z5325 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2257 12),(R Z5715 u106 106),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u116 Z3106 116),Z7274,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z693,Z4965,Z693,Z693⟩,⟨(R Z1605 u93 93),(R Z5396 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2439,(R Z6254 u28 28),Z2439,Z2439⟩,⟨Z3491,Z7535,Z3491,Z3491⟩⟩,⟨⟨Z864,(R (R Z5083 u84 84) u90 90),Z864,Z864⟩,⟨(R u4 Z1831 4),(R (R Z5509 u93 93) u100 100),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2643 116),(R Z6949 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3713,(R (R Z7762 u28 28) u104 104),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z7772,(R u1 Z6 1)⟩,⟨Z884,(R Z5091 u84 84),Z884,Z884⟩,⟨Z1893,(R Z5514 u93 93),Z1893,Z1893⟩,⟨(R u116 Z2648 116),Z6988,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z285,Z4091,Z285,Z285⟩,⟨Z1129,(R Z5202 u90 90),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z5601,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2876,Z7138,Z2876,Z2876⟩⟩,⟨⟨Z459,(R Z4472 u100 100),Z459,Z459⟩,⟨Z1372,(R (R (R Z5330 u90 90) u93 93) u106 106),Z1372,Z1372⟩,⟨(R u12 Z2262 12),Z5741,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3207 126),Z7293,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4970 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1638,(R Z5402 u90 90),Z1638,Z1638⟩,⟨Z2446,(R Z6382 u104 104),Z2446,Z2446⟩,⟨Z3501,(R Z7557 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,(R (R Z5112 u84 84) u93 93),Z932,Z932⟩,⟨Z1931,(R (R Z5532 u93 93) u106 106),Z1931,Z1931⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7048 u104 104),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4192 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z5225 u93 93) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z5625,Z2194,Z2194⟩,⟨(R u57 Z2947 57),Z7169,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4905 u84 84) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,(R Z5347 u90 90),Z1392,Z1392⟩,⟨Z2323,(R Z5774 u106 106),Z2323,Z2323⟩,⟨Z3317,Z7400,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z740 71),(R Z4995 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),(R Z5426 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2481,(R Z6558 u28 28),Z2481,Z2481⟩,⟨Z3564,Z7608,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R Z5143 u84 84),Z1044,Z1044⟩,⟨(R Z1973 u104 104),(R Z5553 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7084,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4283 u90 90),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1208,Z5260,Z1208,Z1208⟩,⟨Z2226,(R Z5662 u100 100),Z2226,Z2226⟩,⟨(R u57 Z3019 57),Z7211,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z609,(R Z4925 u100 100),Z609,Z609⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5365 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2388 126),Z5823,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,Z7464,Z3372,Z3372⟩⟩,⟨⟨Z788,Z5034,Z788,Z788⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5454 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u121 Z2542 121),(R Z6891 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z7705,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3866,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1099 u54 54),(R Z5172 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2018 71),(R Z5584 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2850,Z7107,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4374 u93 93) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5313 u90 90) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,(R Z5686 u100 100),Z2245,Z2245⟩,⟨(R u121 Z3057 121),(R (R Z7252 u28 28) u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z657,(R Z4947 u90 90),Z657,Z657⟩,⟨Z1585,(R Z5383 u90 90),Z1585,Z1585⟩,⟨Z2426,Z6070,Z2426,Z2426⟩,⟨Z3434,Z7508,Z3434,Z3434⟩⟩,⟨⟨(R u1 Z823 1),(R Z5072 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u100 100),Z5479,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2611,Z6911,Z2611,Z2611⟩,⟨Z3677,(R Z7744 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3752,(R Z7798 u104 104),(R u1 Z14 1)⟩,⟨Z909,(R Z5096 u84 84),Z909,Z909⟩,⟨Z1899,(R Z5519 u93 93),Z1899,Z1899⟩,⟨Z2656,(R Z6997 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z290,(R Z4130 u84 84),Z290,Z290⟩,⟨(R u7 Z1139 7),(R Z5207 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R Z5609 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7147 u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4490 u100 100),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1376,(R (R Z5334 u90 90) u93 93),Z1376,Z1376⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5755 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7308,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4974 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5407 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2451,Z6434,Z2451,Z2451⟩,⟨Z3515,Z7581,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u3 3),(R Z5121 u84 84),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5536 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u117 Z2749 117),(R Z7058 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4255 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z5232 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z5631,Z2207,Z2207⟩,⟨(R u121 Z2952 121),Z7188,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z545,(R Z4910 u84 84),Z545,Z545⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5352 u90 90) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2332,Z5790,Z2332,Z2332⟩,⟨Z3326,(R Z7413 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z748 71),(R Z5001 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),Z5432,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6614,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3572,Z7627,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1053 117),(R (R Z5150 u84 84) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,(R Z5558 u93 93),Z1977,Z1977⟩,⟨(R u126 Z2812 126),(R Z7090 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4303 u90 90),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1222,(R Z5270 u106 106),Z1222,Z1222⟩,⟨Z2233,(R (R Z5667 u100 100) u106 106),Z2233,Z2233⟩,⟨(R u57 Z3029 57),Z7220,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z623,Z4931,Z623,Z623⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5370 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2401,Z5837,Z2401,Z2401⟩,⟨Z3378,Z7475,Z3378,Z3378⟩⟩,⟨⟨Z800,(R (R Z5057 u84 84) u90 90),Z800,Z800⟩,⟨(R (R Z1764 u100 100) u106 106),Z5463,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2560,Z6895,Z2560,Z2560⟩,⟨Z3647,Z7714,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5182 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R (R Z5588 u100 100) u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2854 117),Z7120,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4383 u93 93) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u30 Z1294 30),(R (R Z5317 u90 90) u106 106),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u12 Z2249 12),(R Z5692 u100 100),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3069,Z7261,Z3069,Z3069⟩⟩,⟨⟨Z679,(R Z4952 u93 93),Z679,Z679⟩,⟨Z1597,(R Z5388 u90 90),Z1597,Z1597⟩,⟨Z2430,Z6110,Z2430,Z2430⟩,⟨Z3445,Z7518,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z5488,Z1819,Z1819⟩,⟨Z2632,Z6919,Z2632,Z2632⟩,⟨Z3692,(R (R Z7749 u28 28) u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3757,(R Z7809 u104 104),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5103 u84 84) u93 93) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1908,(R (R Z5523 u93 93) u100 100),Z1908,Z1908⟩,⟨Z2665,(R Z7027 u104 104),Z2665,Z2665⟩⟩,⟨⟨Z295,(R Z4154 u84 84),Z295,Z295⟩,⟨(R u7 Z1146 7),Z5213,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u106 106),(R Z5614 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u116 Z2911 116),(R Z7153 u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u12 Z496 12),Z4542,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1384,(R (R Z5339 u90 90) u93 93),Z1384,Z1384⟩,⟨Z2295,(R Z5761 u106 106),Z2295,Z2295⟩,⟨Z3255,(R Z7348 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z719 7),(R Z4979 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R Z5415 u90 90),Z1659,Z1659⟩,⟨Z2459,(R Z6474 u104 104),Z2459,Z2459⟩,⟨Z3524,(R Z7590 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨(R Z968 u84 84),(R (R Z5131 u84 84) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1956,(R (R Z5542 u93 93) u106 106),Z1956,Z1956⟩,⟨(R u117 Z2761 117),Z7069,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4263 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1189,(R Z5237 u106 106),Z1189,Z1189⟩,⟨Z2217,Z5646,Z2217,Z2217⟩,⟨(R u121 Z2957 121),(R Z7197 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4915 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5356 u90 90) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2342 u125 125),Z5797,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3337,(R Z7444 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z758,(R Z5014 u106 106),Z758,Z758⟩,⟨Z1723,Z5441,Z1723,Z1723⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6674 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3608,(R Z7662 u104 104),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5156 u84 84) u106 106),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z5564 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2818 126),(R Z7097 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4311 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),Z5280,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2237,(R Z5672 u100 100),Z2237,Z2237⟩,⟨(R u57 Z3033 57),Z7231,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4939 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1560,(R (R Z5374 u90 90) u106 106),Z1560,Z1560⟩,⟨Z2408,Z5846,Z2408,Z2408⟩,⟨Z3385,Z7483,Z3385,Z3385⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z5061 u84 84) u100 100),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1779,(R Z5468 u106 106),Z1779,Z1779⟩,⟨(R (R Z2584 u52 52) u58 58),Z6900,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3656,(R Z7733 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R (R Z5194 u90 90) u93 93),Z1115,Z1115⟩,⟨Z2042,(R Z5592 u100 100),Z2042,Z2042⟩,⟨Z2860,(R Z7128 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z428 65),(R Z4403 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,(R Z5321 u90 90),Z1353,Z1353⟩,⟨Z2254,(R Z5705 u100 100),Z2254,Z2254⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7268,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z687,Z4959,Z687,Z687⟩,⟨(R Z1602 u93 93),(R Z5392 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2435,Z6198,Z2435,Z2435⟩,⟨Z3469,(R (R Z7526 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5080 u84 84) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1825 4),Z5498,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2638 u52 52),Z6933,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3708,(R Z7755 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z7827,(R u65 Z22 65)⟩,⟨Z919,(R (R Z5107 u84 84) u93 93),Z919,Z919⟩,⟨Z1919,(R (R Z5527 u93 93) u100 100),Z1919,Z1919⟩,⟨(R u116 Z2703 116),(R Z7043 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4178 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5220,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5618,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2940 57),(R Z7158 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z519 u3 3),Z4594,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1388,(R Z5343 u90 90),Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5769 u106 106),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7358 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z4989,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R (R Z5419 u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6538 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3545,(R Z7594 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5137 u84 84) u100 100),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,(R (R Z5548 u93 93) u106 106),Z1968,Z1968⟩,⟨(R (R u117 Z2769 117) u125 125),Z7078,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4271 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,(R Z5250 u100 100),Z1203,Z1203⟩,⟨Z2222,(R Z5655 u100 100),Z2222,Z2222⟩,⟨(R (R u121 Z2964 121) u125 125),Z7204,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),(R Z4921 u90 90),(R u12 (R u4 Z561 4) 12),(R u12 (R u4 Z561 4) 12)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5361 u90 90) u100 100),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2347 u125 125),Z5810,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3352,(R Z7449 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z776 12),(R Z5019 u106 106),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1734,(R Z5447 u100 100),Z1734,Z1734⟩,⟨(R u57 Z2522 57),Z6887,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,(R Z7693 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z156 4) 12),Z3861,(R u12 (R u4 Z156 4) 12),(R u12 (R u4 Z156 4) 12)⟩,⟨(R u30 Z1084 30),(R Z5160 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1995 7),(R Z5571 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2834,Z7101,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z368 71),(R Z4322 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1234 u84 84),Z5292,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2241,(R Z5679 u100 100),Z2241,Z2241⟩,⟨(R u121 Z3047 121),(R Z7243 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4943 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1574,(R (R Z5379 u90 90) u106 106),Z1574,Z1574⟩,⟨Z2413,Z5867,Z2413,Z2413⟩,⟨Z3422,Z7494,Z3422,Z3422⟩⟩,⟨⟨Z811,(R Z5066 u84 84),Z811,Z811⟩,⟨(R Z1791 u3 3),Z5473,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u116 Z2590 116),Z6906,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3665,(R Z7738 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z268,(R Z4060 u90 90),Z268,Z268⟩,⟨(R Z1124 u94 94),(R (R Z5198 u90 90) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2053,(R Z5597 u100 100),Z2053,Z2053⟩,⟨(R u117 Z2865 117),(R Z7133 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z440,(R Z4416 u93 93),Z440,Z440⟩,⟨(R Z1365 u28 28),(R Z5326 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2258 12),Z5725,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u116 Z3117 116),Z7275,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z696,(R Z4966 u93 93),Z696,Z696⟩,⟨Z1606,(R Z5397 u90 90),Z1606,Z1606⟩,⟨Z2440,(R Z6310 u28 28),Z2440,Z2440⟩,⟨Z3493,Z7539,Z3493,Z3493⟩⟩,⟨⟨Z875,(R (R Z5085 u84 84) u90 90),Z875,Z875⟩,⟨(R u4 Z1833 4),(R Z5510 u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2644 116),Z6955,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3715,(R Z7763 u28 28),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z7778,(R u1 Z7 1)⟩,⟨Z885,(R (R Z5092 u84 84) u106 106),Z885,Z885⟩,⟨(R Z1894 u53 53),(R Z5515 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2649 116),(R Z6993 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z287,(R Z4124 u84 84),Z287,Z287⟩,⟨(R u7 Z1132 7),(R Z5203 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z5606,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,Z7141,Z2878,Z2878⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4474 u100 100) u106 106),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1373,(R (R Z5331 u90 90) u93 93),Z1373,Z1373⟩,⟨Z2274,Z5750,Z2274,Z2274⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7294,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4971 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1640,(R Z5403 u90 90),Z1640,Z1640⟩,⟨Z2448,Z6386,Z2448,Z2448⟩,⟨Z3503,Z7561,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u3 3),(R (R Z5113 u84 84) u93 93),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1937,(R Z5533 u93 93),Z1937,Z1937⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7049,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4199 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R Z5228 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z5626,Z2196,Z2196⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7178 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4906 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1393,(R Z5349 u90 90),Z1393,Z1393⟩,⟨Z2325,(R Z5777 u106 106),Z2325,Z2325⟩,⟨Z3318,(R Z7401 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z742 71),(R Z4996 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z5428 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R Z6566 u28 28),Z2484,Z2484⟩,⟨Z3568,(R Z7613 u104 104),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u53 53),(R Z5146 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1974 u104 104),(R Z5554 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7085 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4291 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,Z5261,Z1210,Z1210⟩,⟨Z2228,(R (R Z5663 u100 100) u106 106),Z2228,Z2228⟩,⟨(R u57 Z3020 57),Z7216,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,Z4926,Z615,Z615⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5366 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 Z2390 126),Z5827,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z7465,Z3373,Z3373⟩⟩,⟨⟨Z794,Z5037,Z794,Z794⟩,⟨(R Z1761 u100 100),Z5455,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6892,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3642,(R Z7707 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1103,(R Z5173 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z5585 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2851 u53 53),Z7114,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4376 u93 93) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5314 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2246 12),(R Z5687 u100 100),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3058 121),(R Z7253 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z663,(R Z4949 u90 90),Z663,Z663⟩,⟨Z1586,(R Z5384 u90 90),Z1586,Z1586⟩,⟨Z2427,Z6074,Z2427,Z2427⟩,⟨Z3439,(R Z7512 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5073 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u100 100),Z5480,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2613,(R Z6912 u104 104),Z2613,Z2613⟩,⟨Z3689,(R Z7745 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,Z7799,(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5097 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),(R Z5520 u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2657,Z7009,Z2657,Z2657⟩⟩,⟨⟨Z291,(R Z4131 u84 84),Z291,Z291⟩,⟨(R u7 Z1141 7),(R Z5208 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R Z5610 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7148,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4494 u100 100),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1377,(R (R Z5335 u90 90) u93 93),Z1377,Z1377⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5756 u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7309,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4976 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5409 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2452,(R Z6454 u28 28),Z2452,Z2452⟩,⟨Z3517,Z7584,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R Z5125 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5539 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2755 117),Z7061,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4256 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1177,(R Z5233 u93 93),Z1177,Z1177⟩,⟨Z2210,Z5632,Z2210,Z2210⟩,⟨(R u121 Z2953 121),(R Z7192 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4911 u84 84) u106 106),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5353 u90 90) u100 100) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2334,Z5791,Z2334,Z2334⟩,⟨Z3328,Z7419,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z749 71),(R Z5002 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R Z5433 u106 106),Z1706,Z1706⟩,⟨(R Z2503 u128 128),(R Z6634 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3574,Z7639,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1056 117),(R (R Z5151 u84 84) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1981 7),(R Z5559 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2813 126),Z7091,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4306 u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1223,(R Z5271 u106 106),Z1223,Z1223⟩,⟨Z2234,(R (R Z5669 u100 100) u106 106),Z2234,Z2234⟩,⟨(R u57 Z3030 57),(R Z7222 u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z625,Z4935,Z625,Z625⟩,⟨Z1553,(R Z5371 u90 90),Z1553,Z1553⟩,⟨Z2402,Z5838,Z2402,Z2402⟩,⟨Z3380,Z7476,Z3380,Z3380⟩⟩,⟨⟨Z804,(R Z5058 u84 84),Z804,Z804⟩,⟨Z1765,(R Z5464 u106 106),Z1765,Z1765⟩,⟨Z2570,(R Z6896 u104 104),Z2570,Z2570⟩,⟨Z3649,(R Z7723 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R Z5186 u84 84),Z1109,Z1109⟩,⟨Z2036,(R Z5589 u100 100),Z2036,Z2036⟩,⟨(R u117 Z2855 117),Z7121,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4384 u93 93) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u30 Z1305 30),(R Z5318 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u12 Z2251 12),(R Z5696 u100 100),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3071,Z7265,Z3071,Z3071⟩⟩,⟨⟨Z680,(R Z4954 u100 100),Z680,Z680⟩,⟨Z1598,(R Z5389 u90 90),Z1598,Z1598⟩,⟨Z2432,(R Z6130 u28 28),Z2432,Z2432⟩,⟨Z3446,(R Z7522 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5077 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z5491,Z1820,Z1820⟩,⟨(R Z2634 u52 52),(R Z6922 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3694,(R Z7750 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,Z7812,(R u65 Z19 65)⟩,⟨(R Z915 u90 90),(R (R Z5104 u84 84) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1909 117),(R (R Z5524 u93 93) u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2693 116),Z7038,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z296,(R Z4162 u84 84),Z296,Z296⟩,⟨(R u7 Z1148 7),Z5215,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2145,(R Z5615 u106 106),Z2145,Z2145⟩,⟨(R u116 Z2917 116),Z7154,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4554 u106 106),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1385,(R (R Z5340 u90 90) u100 100),Z1385,Z1385⟩,⟨Z2308,(R Z5762 u106 106),Z2308,Z2308⟩,⟨Z3256,(R Z7354 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z720 7),Z4980,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R Z5416 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6478,Z2461,Z2461⟩,⟨Z3525,(R Z7591 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3818,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z969,(R (R Z5132 u84 84) u100 100),Z969,Z969⟩,⟨Z1957,(R (R Z5543 u93 93) u106 106),Z1957,Z1957⟩,⟨(R u117 Z2764 117),(R Z7072 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4266 u90 90) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1195,Z5241,Z1195,Z1195⟩,⟨Z2219,Z5652,Z2219,Z2219⟩,⟨(R u121 Z2961 121),Z7198,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),(R Z4918 u84 84),(R u12 (R u4 Z555 4) 12),(R u12 (R u4 Z555 4) 12)⟩,⟨(R u30 Z1450 30),(R (R Z5357 u90 90) u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2344 u125 125),Z5800,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3339,(R Z7445 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z770 12),(R Z5015 u106 106),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1724,(R Z5443 u100 100),Z1724,Z1724⟩,⟨Z2507,Z6884,Z2507,Z2507⟩,⟨Z3610,(R Z7668 u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5157 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R Z5565 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z7098,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),(R Z4312 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1230 u84 84),Z5285,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2238,(R Z5673 u100 100),Z2238,Z2238⟩,⟨(R u57 Z3034 57),Z7234,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z647,(R (R Z4940 u90 90) u100 100),Z647,Z647⟩,⟨Z1562,(R (R Z5375 u90 90) u106 106),Z1562,Z1562⟩,⟨Z2409,Z5850,Z2409,Z2409⟩,⟨Z3386,Z7489,Z3386,Z3386⟩⟩,⟨⟨Z808,(R Z5062 u84 84),Z808,Z808⟩,⟨(R Z1787 u3 3),(R Z5470 u106 106),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6903,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3658,(R Z7734 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z5195 u90 90),Z1118,Z1118⟩,⟨Z2044,(R Z5593 u100 100),Z2044,Z2044⟩,⟨(R u117 Z2862 117),(R Z7129 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4411 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5322 u90 90),Z1358,Z1358⟩,⟨(R u12 Z2255 12),(R Z5706 u100 100),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7272,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z689,Z4963,Z689,Z689⟩,⟨(R Z1603 u93 93),(R Z5394 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2437,Z6206,Z2437,Z2437⟩,⟨Z3472,(R Z7527 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5081 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u4 Z1827 4),Z5506,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2640 116),(R Z6936 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3710,(R (R Z7759 u28 28) u104 104),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7837,(R u65 Z23 65)⟩,⟨Z921,(R (R Z5108 u84 84) u93 93),Z921,Z921⟩,⟨Z1924,(R (R Z5529 u93 93) u100 100),Z1924,Z1924⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7044,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4182 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),(R Z5222 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5619,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2941 57),(R Z7163 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z532,Z4654,Z532,Z532⟩,⟨Z1389,(R Z5344 u90 90),Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5771 u106 106),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7359 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4991 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R (R Z5421 u93 93) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6542 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3546,(R Z7596 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z982 4),(R (R Z5138 u84 84) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1969,(R (R Z5549 u93 93) u106 106),Z1969,Z1969⟩,⟨(R (R u117 Z2770 117) u125 125),Z7079,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4275 u90 90) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1205,(R Z5251 u100 100),Z1205,Z1205⟩,⟨Z2223,(R Z5656 u100 100),Z2223,Z2223⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7205 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z4922,(R u12 (R u4 Z564 4) 12),(R u12 (R u4 Z564 4) 12)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5362 u90 90) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2377 126),Z5817,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z7457,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z777 12),(R Z5020 u106 106),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1735,(R Z5449 u100 100),Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z6888,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,(R Z7694 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z3862,(R u12 (R u4 Z158 4) 12),(R u12 (R u4 Z158 4) 12)⟩,⟨Z1088,(R Z5163 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1996 7),(R Z5575 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2843,(R Z7102 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4342,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1235,Z5293,Z1235,Z1235⟩,⟨Z2242,(R Z5680 u100 100),Z2242,Z2242⟩,⟨(R u121 Z3048 121),Z7244,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,(R Z4944 u90 90),Z652,Z652⟩,⟨Z1578,(R (R Z5380 u90 90) u106 106),Z1578,Z1578⟩,⟨Z2418,Z5868,Z2418,Z2418⟩,⟨Z3425,(R Z7496 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),(R Z5067 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z5474,Z1805,Z1805⟩,⟨(R u116 Z2598 116),(R Z6907 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3670,(R Z7741 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z269,(R Z4067 u93 93),Z269,Z269⟩,⟨(R Z1126 u94 94),(R Z5199 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2054,(R Z5598 u106 106),Z2054,Z2054⟩,⟨(R u117 Z2866 117),(R Z7134 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4419 u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1368,(R (R Z5327 u90 90) u93 93),Z1368,Z1368⟩,⟨Z2259,Z5730,Z2259,Z2259⟩,⟨(R Z3120 u128 128),(R Z7278 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4967 u93 93) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1614,(R Z5398 u90 90),Z1614,Z1614⟩,⟨Z2441,(R Z6362 u28 28),Z2441,Z2441⟩,⟨Z3495,Z7542,Z3495,Z3495⟩⟩,⟨⟨Z877,(R (R Z5086 u84 84) u90 90),Z877,Z877⟩,⟨(R u4 Z1836 4),(R (R Z5511 u93 93) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2645 116),(R Z6961 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3716,(R Z7765 u28 28),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37341 ok37341)
