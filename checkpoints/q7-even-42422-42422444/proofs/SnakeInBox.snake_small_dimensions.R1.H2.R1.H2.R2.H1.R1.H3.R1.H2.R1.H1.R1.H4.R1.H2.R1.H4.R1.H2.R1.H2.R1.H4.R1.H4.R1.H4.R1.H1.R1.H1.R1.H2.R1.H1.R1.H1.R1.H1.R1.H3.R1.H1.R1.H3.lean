import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s31185 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 7969849211738563002400) (lf 90117)) (node (lf 127005875298467) (lf 7379517370382741323804) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132458639373) (lf 8412724213885960978504) (lf 51132458639373) (lf 51132458639373)) (node (lf 1108012517094375590) (lf 122052770775048) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112710479093893) (lf 1035913685531148316) (lf 101166210678822) (lf 112710479093893)) (node (lf 4362477615) (lf 131951865233436) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400518164) (lf 8412724221582542372950) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129856913489) (lf 7453250294686092181516) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408773) (lf 14228217940) (lf 7969885260326791331908) (lf 14295408773)) (node (lf 4094009373) (lf 7822320307239519846454) (lf 4094009373) (lf 4094009373)) (node (lf 136903762043093) (lf 675616911396012040) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007725) (lf 7969786154746709934100) (lf 1007725) (lf 1007725))) (node (node (lf 121506840682645) (lf 117653516058648) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217785703672605851654) (lf 16107044922) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1008928926440472734) (lf 104457765683208) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227943) (lf 8191327228716233981974) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3482023) (lf 972865487422292000) (lf 1335431)) (node (lf 7046832137) (lf 1116978477548388380) (lf 7046832137) (lf 7046832137)) (node (lf 8707854107422429315212) (lf 8412670172889455689804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66527500738633) (lf 6124994649384040972300) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433745) (lf 1026920779927552054) (lf 972868785957175334) (lf 1433745)) (node (lf 1466419) (lf 954857684640202796) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 125358956118106) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753663525040) (lf 891789699013197836) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 13745439023113) (lf 1035951068658057312) (lf 999917870841004112) (lf 13745439023113)) (node (lf 1441187619047604256) (lf 8486466144289054965814) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 104576584825608357357961242) (lf 693635708220506120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 81370840432660) (lf 3326211) (lf 3326211))) (node (node (lf 10805829787) (lf 1008918473160097816) (lf 10805829787) (lf 10805829787)) (node (lf 1646665) (lf 1035940071326974016) (lf 1646665) (lf 1646665)) (node (lf 1153045214564942040) (lf 792726996127137800) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391803) (lf 828755800259641370) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 104465953177636) (lf 13221601413)) (node (lf 26941055082509) (lf 8043681221830785957916) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 9150593979034708475980) (lf 16040845519) (lf 16040845519)) (node (lf 129757540335786) (lf 7231817308207136849932) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 2214731785) (lf 116557292929088) (lf 96764003221552) (lf 2214731785)) (node (lf 11437260579116744491030) (lf 8043699245025388494892) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 118211661586583) (lf 136354743648356) (lf 118211661586583) (lf 118211661586583)) (node (lf 135255098540210) (lf 7305586274501646270484) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 50031738724379) (lf 16644137080) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 116553870213178) (lf 1613893) (lf 1613893)) (node (lf 6510321749) (lf 101165136265224) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 972859988789985302) (lf 3326221) (lf 3326221))) (node (node (lf 35736342700049) (lf 1080981565829988376) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729259970569) (lf 14630469696) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859747) (lf 108863999754248) (lf 1859747) (lf 1859747)) (node (lf 3342663) (lf 84669375315994) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 126453166161944) (lf 122052099571748) (lf 221195)) (node (lf 3154468903) (lf 8412670146501176623132) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 8412697198885266473044) (lf 14295916739) (lf 14295916739)) (node (lf 15906676941) (lf 7969714092754625363980) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013723795) (lf 1035937874786959432) (lf 12348883024) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8855464070661142249516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 792716006044074006) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577650871) (lf 6493974571253223391252) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129505521691) (lf 1008900880973791256) (lf 51129505521691) (lf 51129505521691)) (node (lf 117111478853765) (lf 1117009263874179130) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826911) (lf 999883785980035080) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 999900282413105174) (lf 3424537) (lf 3424537))) (node (node (lf 2886000675) (lf 16107044888) (lf 2886000675) (lf 2886000675)) (node (lf 12175256455500754599946) (lf 8412634141893413404744) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1892455) (lf 999906875724562440) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 7231916398394055458848) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286731) (lf 3424613) (lf 882793493264105504) (lf 286731)) (node (lf 1035927981061849222) (lf 8486322014807327686684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100344827939107644646129676) (lf 8486529204579442917448) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500755045) (lf 6272559594774731063308) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7526974222789667537028) (lf 900814492802809900) (lf 8191210143922015158310) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 7379517379178834346028) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237829) (lf 9150611998930776129622) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129722695729) (lf 7010555458514021908492) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447000599) (lf 1026938371845161046) (lf 909834883848290372) (lf 47832447000599)) (node (lf 35738356244511) (lf 109963377180726) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709622493385) (lf 765688905285599240) (lf 123709622493385) (lf 123709622493385)) (node (lf 892989) (lf 7969849205141493235732) (lf 892989) (lf 892989))) (node (node (lf 990879889489084556) (lf 136347495432216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118210990497987) (lf 963880277192015936) (lf 118210990497987) (lf 118210990497987)) (node (lf 53332690018337) (lf 118753161674760) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408169) (lf 6125039693076896153626) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597579) (lf 3252619) (lf 101166210138148) (lf 1597579)) (node (lf 1333122667527831560) (lf 954848888547180572) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 6376005711) (lf 116561923440716) (lf 6376005711) (lf 6376005711)) (node (lf 8121098345) (lf 7231799293808627335180) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695883) (lf 12214255623) (lf 101166479114282) (lf 1695883)) (node (lf 1466515) (lf 1080958476085624876) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 8486529217773582450784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 8191264172823892541452) (lf 974899) (lf 974899))) (node (node (lf 48929945346057) (lf 1035953267949748324) (lf 999917871512141912) (lf 48929945346057)) (node (lf 5570617411) (lf 8412724203990356328502) (lf 5570617411) (lf 5570617411)) (node (lf 122610245001371) (lf 792714901499052040) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 6125012669280108625942) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 13690830872) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 963886874261880896) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214430691488) (lf 93463857414152) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3375425) (lf 792718202181648410) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3539325) (lf 882809985133166628) (lf 188423)) (node (lf 90673421238059478307602444) (lf 8855337961075482624028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62127843418185) (lf 9150611993433217990732) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194637) (lf 7969687071156861091852) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 524299) (lf 999895881279586352) (lf 5436219409)) (node (lf 11437512784544503480342) (lf 9150503889449974857772) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076798002144061571222) (lf 136355548954736) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 693635708891643924) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769747) (lf 85766202163224) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042086981) (lf 524346) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820701) (lf 82468740972552) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 7010510428015306260502) (lf 3260687) (lf 3260687))) (node (node (lf 87046200935750735069642768) (lf 1026943867054456856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57730333745161) (lf 1117015860944044096) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731139018789) (lf 12348882952) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391821) (lf 909815090625413152) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1269899) (lf 1105944) (lf 122052770775076) (lf 1269899)) (node (lf 7449600047) (lf 8412697168098940895260) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 9150593983432754987092) (lf 14430134419) (lf 14430134419)) (node (lf 1648379043718479918) (lf 909804095509135372) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7748434236364146507923) (lf 963882479503720524) (lf 8191237178713918963774) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 9150666019036560490540) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 101166881873968) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264583256) (lf 720657309608706068) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85835946946058649289785356) (lf 1116987273641295896) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125907840311429) (lf 1117010363385823290) (lf 125907840311429) (lf 125907840311429)) (node (lf 105784551419033653416149022) (lf 792721498568917000) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 8191210135125922136086) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 774704902110019612) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 112163608428616) (lf 13758980291) (lf 13758980291)) (node (lf 61029808136231) (lf 972886377069330440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359067) (lf 792721502327144480) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 7969885240535582031904) (lf 77978150488493595035746308)) (node (lf 2617548809) (lf 900805692213379100) (lf 2617548809) (lf 2617548809)) (node (lf 112713566560397) (lf 8855473093253559795784) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454243913) (lf 7231790286609372577804) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 139275) (lf 11543863340) (lf 891803991053746214) (lf 139275)) (node (lf 132503030849709) (lf 900814488306401324) (lf 132503030849709) (lf 132503030849709)) (node (lf 990910679573217476) (lf 9150666042126304673878) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13577312604388730732592) (lf 101164465651724) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 118209782145171) (lf 1117010364392734806) (lf 972885278631592004) (lf 118209782145171)) (node (lf 105015575691422) (lf 8265060179407863906358) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008925627905638600) (lf 882782497342062600) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2105565) (lf 882786896194338836) (lf 2105565) (lf 2105565))) (node (node (lf 4228128799) (lf 963880277192015896) (lf 4228128799) (lf 4228128799)) (node (lf 127008023060679) (lf 1035937872303685696) (lf 127008023060679) (lf 127008023060679)) (node (lf 12986944728738600517664) (lf 792724797103849480) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391789) (lf 7305631313796454940698) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 91266444738596) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 1026906483658850332) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6375989319) (lf 117661435084876) (lf 6375989319) (lf 6375989319)) (node (lf 15906463915) (lf 8191029985643268849676) (lf 15906463915) (lf 15906463915))) (node (node (lf 1433759) (lf 109960491499578) (lf 855785096081817648) (lf 1433759)) (node (lf 1507506) (lf 7822320301741961707564) (lf 1507506) (lf 1507506)) (node (lf 119311441748119) (lf 126458870415456) (lf 119311441748119) (lf 119311441748119)) (node (lf 679987) (lf 8781650055176219508748) (lf 679987) (lf 679987))) (node (node (lf 48930482233353) (lf 1080990363735162982) (lf 48930482233353) (lf 48930482233353)) (node (lf 14161584323) (lf 8855464076158700388406) (lf 14161584323) (lf 14161584323)) (node (lf 999920078253801626) (lf 81369229328392) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211529) (lf 828750302432985110) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 1026937269984591896) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745223) (lf 1117009263874179136) (lf 57730333745223) (lf 57730333745223)) (node (lf 15504023779) (lf 855780690384781320) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 8191210137324945391642) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1368199) (lf 94567328481304) (lf 104460584468516) (lf 1368199)) (node (lf 129754184655018) (lf 8265060165114212745244) (lf 129754184655018) (lf 129754184655018)) (node (lf 101553901283135817486237712) (lf 131955086458956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315497005) (lf 6125039685380314759180) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 918844284475113544) (lf 972881985465417790) (lf 1543675923)) (node (lf 105015777091735) (lf 9150539918246993887276) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 720652914045222924) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 7010456383720266088468) (lf 7986798679) (lf 7986798679))) (node (node (lf 711654513434574986) (lf 981870486713761816) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907571876035) (lf 954875276826345530) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832853197) (lf 720660604922314760) (lf 14832853197) (lf 14832853197)) (node (lf 3326229) (lf 6494019608349008805910) (lf 3326229) (lf 3326229))) (node (node (lf 88521290514576) (lf 15033171992) (lf 88521290514576) (lf 88521290514576)) (node (lf 118760746303684) (lf 15301640256) (lf 118760746303684) (lf 118760746303684)) (node (lf 107598678058756990325784612) (lf 104458973855752) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211601) (lf 6494001599448057430048) (lf 3211601) (lf 3211601)))) (node (node (node (lf 42334217805837) (lf 85771235573788) (lf 828759099599880230) (lf 42334217805837)) (node (lf 16040468655) (lf 8412724189696705167388) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 125358553464916) (lf 1744981) (lf 1744981)) (node (lf 16175194319) (lf 7453232280287582666764) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980732527781374738436) (lf 13690830859) (lf 891817186803892286) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665770) (lf 954863182198292534) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865689) (lf 972874284387729456) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956054201) (lf 891794094777729044) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85837127663781805736230924) (lf 12214255640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412634141899923931268) (lf 14630469690) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025195679) (lf 87966299193352) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391773) (lf 882787995705966614) (lf 3391773) (lf 3391773))) (node (node (lf 1017911383730471075) (lf 8264916049926136627228) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 8043708269824413548682) (lf 8412670170690432434248) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143526567) (lf 111056043720712) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162463) (lf 891813892027105312) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 999887084515360800) (lf 1335429)) (node (lf 7046750217) (lf 981870486714007580) (lf 7046750217) (lf 7046750217)) (node (lf 1062970472097464516) (lf 131954818023496) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7047274569) (lf 7969660049559096819724) (lf 7047274569) (lf 7047274569))) (node (node (lf 81605370723245044590002182) (lf 900819990360948790) (lf 972868784883367974) (lf 81605370723245044590002182)) (node (lf 1080961229026328720) (lf 1116987273641410604) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990910679573102740) (lf 8486511200076538052698) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1153054011731837104) (lf 7453367388276404027404) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 963870385950048390) (lf 14630469639) (lf 108858631127110) (lf 963870385950048390)) (node (lf 105015575691422) (lf 7896161326730020814902) (lf 105015575691422) (lf 105015575691422)) (node (lf 1117015867454554312) (lf 972854491231649800) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17249018081) (lf 891794097059708948) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375596059) (lf 1080973869248479256) (lf 6375596059) (lf 6375596059)) (node (lf 8486430125394151096454) (lf 963882476215304256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025179297) (lf 91264834125832) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408183) (lf 7010510430214329516058) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 855780690384781348) (lf 4630618117)) (node (lf 1417261) (lf 10469507100) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 9150566957436944203852) (lf 14966972619) (lf 14966972619)) (node (lf 15235375275) (lf 6272586616372495335436) (lf 15235375275) (lf 15235375275))) (node (node (lf 1140957193) (lf 475147) (lf 855780693203468336) (lf 1140957193)) (node (lf 1499191) (lf 8855337969871575646252) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 9150621013826612281444) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 675621310382129172) (lf 2023603) (lf 2023603))) (node (node (lf 10330573015638421438472) (lf 1117024658312331376) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 15235342531) (lf 131953610063926) (lf 15235342531) (lf 15235342531)) (node (lf 6510321755) (lf 82465788182536) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 720658410730946582) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 14227767320) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874309) (lf 1080981565829988416) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892579) (lf 999895880608120840) (lf 1892579) (lf 1892579)) (node (lf 3162439) (lf 882790196339834906) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899151881) (lf 117656804573208) (lf 108857020432420) (lf 4899151881)) (node (lf 1433647) (lf 112160655638556) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 8486466160781729382484) (lf 5704933443) (lf 5704933443)) (node (lf 1941677) (lf 7010483400919983849484) (lf 1941677) (lf 1941677))) (node (node (lf 10403094675) (lf 981894679258415176) (lf 108863999836230) (lf 10403094675)) (node (lf 100617327796375) (lf 8486511174787770613804) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603545) (lf 909804098797781004) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130775) (lf 7969687075554907602964) (lf 16712130775) (lf 16712130775))) (node (node (lf 981871590588432522) (lf 10469212184) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747322053) (lf 13690830906) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304989) (lf 882790193923571720) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 792716004769005590) (lf 3277079) (lf 3277079))) (node (node (lf 123156108132496) (lf 1080990361923141656) (lf 123156108132496) (lf 123156108132496)) (node (lf 14497161412) (lf 16643981376) (lf 14497161412) (lf 14497161412)) (node (lf 15839568098) (lf 891820483057057800) (lf 15839568098) (lf 15839568098)) (node (lf 3391829) (lf 747685506053357600) (lf 3391829) (lf 3391829)))) (node (node (node (lf 95118293082253) (lf 963856091493089308) (lf 792724800862027814) (lf 95118293082253)) (node (lf 12819226791) (lf 123155772080156) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 9150666041026793046100) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911055) (lf 6494019602851450667020) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408787) (lf 1008922873824018516) (lf 8191327250706466537534) (lf 14295408787)) (node (lf 4094124077) (lf 954863182198341686) (lf 4094124077) (lf 4094124077)) (node (lf 66526426767385) (lf 104461859881022) (lf 66526426767385) (lf 66526426767385)) (node (lf 136905708208312) (lf 7305658332095684329492) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 86322065875085) (lf 117653516009496) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1080989262411497530) (lf 1630279) (lf 1630279)) (node (lf 1008928926708973774) (lf 91262015537160) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178785) (lf 891795196571336726) (lf 3178785) (lf 3178785))) (node (node (lf 3691372583) (lf 9150359765465805717532) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921869) (lf 117661166649416) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805189808295) (lf 122052099571720) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375457) (lf 999900283084193824) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 8191210140623480274976) (lf 155653)) (node (lf 127005875364007) (lf 7527091322972686172188) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 8486511190180933402696) (lf 59928551661581) (lf 59928551661581)) (node (lf 1108016365720617126) (lf 130849266532360) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112711552835717) (lf 10469212171) (lf 7305766428382346068006) (lf 112711552835717)) (node (lf 62126769446959) (lf 136349911810076) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307530437) (lf 9150593984532266614870) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856913457) (lf 7969759128750899150860) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954848892909928580) (lf 981902375839809622) (lf 8191246189211708604484) (lf 954848892909928580)) (node (lf 1564735) (lf 8043681236124437119030) (lf 1564735) (lf 1564735)) (node (lf 123709622509769) (lf 693631310173929480) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007709) (lf 792714905257377812) (lf 1007709) (lf 1007709))) (node (node (lf 121506572181645) (lf 123151745286168) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768226848774) (lf 16643981370) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1004422578034032798) (lf 108856349065224) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260711) (lf 972859989864153110) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3539313) (lf 999887085186564128) (lf 1597575)) (node (lf 1333122667527847972) (lf 10469457948) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1062970472097415308) (lf 8486457149184428113996) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121032805) (lf 6272568601973985820684) (lf 8121032805) (lf 8121032805))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 999890383721447462) (lf 1695889)) (node (lf 3959873587) (lf 1008900880973955116) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 126458467762266) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007735) (lf 8781541968785162420236) (lf 1007735) (lf 1007735))) (node (node (lf 48929945346069) (lf 15033491552) (lf 118754235842640) (lf 48929945346069)) (node (lf 1441187618913386528) (lf 117659958689846) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 104576584816600607743361050) (lf 720657306387382280) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 972858890352525332) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 1026932871938015256) (lf 10805829783) (lf 10805829783)) (node (lf 44535120453701) (lf 1080976068271767616) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764448) (lf 882798990016725000) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440955) (lf 7231889373497756303386) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 108863999754276) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 8265042150715703230492) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412365) (lf 123158993305676) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857051963562) (lf 7305604284502109274124) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957257) (lf 117656804573248) (lf 8191327243009885143088) (lf 5435957257)) (node (lf 11437512784544503578662) (lf 8265060173910305767468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804653068487) (lf 9150666050922397696102) (lf 135804653068487) (lf 135804653068487)) (node (lf 991349) (lf 675621313334919188) (lf 991349) (lf 991349))) (node (node (lf 85231410240267290920763402) (lf 774704900767711256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 46734412161093) (lf 117653516058682) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321741) (lf 855766396733407240) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 82470351699990) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293657) (lf 1117010363385823256) (lf 53330676293657) (lf 53330676293657)) (node (lf 57730333810761) (lf 1026943867054456896) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876069) (lf 12348686344) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 1071941381092147226) (lf 3490121) (lf 3490121)))) (node (node (node (lf 352267) (lf 131950455947288) (lf 6979977252) (lf 352267)) (node (lf 4228243499) (lf 8486457122796149047324) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 119860995244116) (lf 14295916691) (lf 14295916691)) (node (lf 15906676909) (lf 720652913172807692) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161207443) (lf 13422878792) (lf 118759604682840) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9150611975841031946284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106505241) (lf 792721503199559712) (lf 48934106505241) (lf 48934106505241)) (node (lf 2039929) (lf 828750302298767380) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 1026915279751708696) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 14227767354) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332690034775) (lf 84669374873608) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490073) (lf 101165136936982) (lf 3490073) (lf 3490073))) (node (node (lf 3422871587) (lf 16643981336) (lf 3422871587) (lf 3422871587)) (node (lf 120410416455883) (lf 8486421118188385828936) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029942616135) (lf 107759119400968) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359063) (lf 7453277327278972731424) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548875) (lf 3457381) (lf 7969876233336327274528) (lf 548875)) (node (lf 1035927981531652230) (lf 9150404801462079504412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939109294114897932) (lf 8855464086054305038408) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 57731273498697) (lf 6493920523659648335884) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7527046280383705464964) (lf 1026915282369413164) (lf 855775195645329446) (lf 7527046280383705464964)) (node (lf 4362477585) (lf 8264961094718503436332) (lf 4362477585) (lf 4362477585)) (node (lf 121510599237781) (lf 125358687682646) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129454063665) (lf 7453277316283856453644) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84022336846697872777953286) (lf 1035945571099918422) (lf 972885277557784644) (lf 84022336846697872777953286)) (node (lf 35738356211759) (lf 7822338321638029361206) (lf 35738356211759) (lf 35738356211759)) (node (lf 136904298930389) (lf 792710503452475400) (lf 136904298930389) (lf 136904298930389)) (node (lf 761917) (lf 8191210134026410508308) (lf 761917) (lf 761917))) (node (node (lf 990878240020267148) (lf 524312) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127007083520195) (lf 981894675969933376) (lf 127007083520195) (lf 127007083520195)) (node (lf 53332689952801) (lf 122052099211272) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457321) (lf 6272613645666841002010) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3375481) (lf 91264834125860) (lf 1335443)) (node (lf 1400875) (lf 963856087936139292) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 8265105227498765598796) (lf 7449747535) (lf 7449747535)) (node (lf 7584161865) (lf 7453160222693544607756) (lf 7584161865) (lf 7584161865))) (node (node (lf 1302663) (lf 12214255627) (lf 7231979454286396899370) (lf 1302663)) (node (lf 12282388643) (lf 1116987273641459756) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 8855464099248444571744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007715) (lf 909804097522712588) (lf 1007715) (lf 1007715))) (node (node (lf 18143619751945) (lf 1117018061242564708) (lf 1071975465952804952) (lf 18143619751945)) (node (lf 6644359235) (lf 8486511180285328752694) (lf 6644359235) (lf 6644359235)) (node (lf 120410684874907) (lf 101165002031112) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 7010456384819777716246) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 963886874261880856) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 1008922871206674496) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859683) (lf 999892582073188360) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 909828290133966874) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3383707) (lf 104458973855780) (lf 319495)) (node (lf 97318390292621) (lf 9150485866255372320796) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192781) (lf 125358016593996) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194605) (lf 8191048000041778364428) (lf 7584194605) (lf 7584194605))) (node (node (lf 10805715085) (lf 1138752) (lf 882809992917844030) (lf 10805715085)) (node (lf 101717107957927) (lf 112161729380396) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 87969184874504) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 6125012668180596998164) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 900805692213133336) (lf 120407194837147) (lf 120407194837147)) (node (lf 97926681079912863791333380) (lf 1026930672914726970) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241755165) (lf 972859988789870600) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 7969741119849947774998) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919820304) (lf 1035951066443415576) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99135754527523827993837576) (lf 15033172032) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 59930162274341) (lf 882809985133166600) (lf 59930162274341) (lf 59930162274341)) (node (lf 3457357) (lf 972865486348124192) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1400971) (lf 196619) (lf 7010528451209908797478) (lf 1400971)) (node (lf 11879702699) (lf 8855419025868775440412) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 123159530176596) (lf 14698569923) (lf 14698569923)) (node (lf 13503521126143398363182) (lf 76972793561100) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220629) (lf 981896874993221643) (lf 882809987549134910) (lf 1220629)) (node (lf 16644513974) (lf 131952938975276) (lf 16644513974) (lf 16644513974)) (node (lf 53332287332377) (lf 101166881923120) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693419988130267224) (lf 7969714097152671875092) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85837127663781805736280084) (lf 11543085080) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377182341) (lf 14362001466) (lf 125908377182341) (lf 125908377182341)) (node (lf 12913148743045081579550) (lf 101165807435784) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277083) (lf 855766399552307222) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 7379472334386467536924) (lf 15235080355) (lf 15235080355)) (node (lf 14698520779) (lf 7896161336625625464904) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563847118798918) (lf 999907975236206600) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391835) (lf 8781442900588476366880) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 8191246169420499304480) (lf 1106053)) (node (lf 7046750245) (lf 918820090991296540) (lf 7046750245) (lf 7046750245)) (node (lf 130305886871693) (lf 9150620998433449492552) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584161895) (lf 7305577262904345001996) (lf 7584161895) (lf 7584161895))) (node (node (lf 253963) (lf 100064886734902) (lf 7969885243834116915238) (lf 253963)) (node (lf 132503030833297) (lf 918828887084318764) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573217428) (lf 131955757547606) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192107185) (lf 999900281742016524) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118209782210711) (lf 14362001419) (lf 999906876395864132) (lf 118209782210711)) (node (lf 12819284142) (lf 8412634131997808754742) (lf 12819284142) (lf 12819284142)) (node (lf 1117015867454570708) (lf 891789696731021320) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1941725) (lf 891794095449096212) (lf 1941725) (lf 1941725))) (node (node (lf 6375612447) (lf 981894675969933336) (lf 6375612447) (lf 6375612447)) (node (lf 127008023044291) (lf 1117002666804314176) (lf 127008023044291) (lf 127008023044291)) (node (lf 12986944727638820388896) (lf 101166210138120) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3457325) (lf 720660608143589402) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 855777391849848868) (lf 1409359877)) (node (lf 11745468587) (lf 1035913683047809052) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 8412697194487219961932) (lf 7449731143) (lf 7449731143)) (node (lf 16040878283) (lf 5903651734897633214476) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695903) (lf 117657073008698) (lf 101166881767472) (lf 1695903)) (node (lf 12349489300) (lf 7896107278036934131756) (lf 12349489300) (lf 12349489300)) (node (lf 122610110881991) (lf 131956428636256) (lf 122610110881991) (lf 122610110881991)) (node (lf 111830139851395718072385586) (lf 1071933684510949388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10330573015638421454868) (lf 1117019160754192486) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15235326147) (lf 125356540198966) (lf 15235326147) (lf 15235326147)) (node (lf 990912328639266970) (lf 972858889278226440) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260681) (lf 7010483406417541988374) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 1035944469373550616) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 14227767360) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876195) (lf 891809487940616200) (lf 1876195) (lf 1876195)) (node (lf 3522881) (lf 855768598575562778) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 109960223064088) (lf 891820483057057828) (lf 1630343)) (node (lf 1062946280693907596) (lf 8412634117704157593628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 136353133035596) (lf 1728595) (lf 1728595)) (node (lf 1974509) (lf 6272613637970259607564) (lf 1974509) (lf 1974509))) (node (node (lf 1812111379) (lf 954873081225707592) (lf 999903583229689918) (lf 1812111379)) (node (lf 101717107859607) (lf 116559775957036) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 720652914447876108) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 7305604288900155785236) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 1026906483658555416) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747289283) (lf 963882476215304250) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832853149) (lf 747682203089190920) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 828755799991205910) (lf 3162391) (lf 3162391))) (node (node (lf 1008894837821505680) (lf 1035953265466703896) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 118760746303684) (lf 15435874368) (lf 118760746303684) (lf 118760746303684)) (node (lf 107598678076771388835266596) (lf 972881979022753800) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260753) (lf 747685504442744864) (lf 3260753) (lf 3260753)))) (node (node (node (lf 81000833945388945089052676) (lf 85771235622940) (lf 7010555472807673069606) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 8486511165991677591580) (lf 11745452199) (lf 11745452199)) (node (lf 51132995625029) (lf 8855473099850629562452) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194287) (lf 8191102043237306908684) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981046451145187332) (lf 13691347020) (lf 972881979022901310) (lf 10182981046451145187332)) (node (lf 94905178124558541550665754) (lf 12214288438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526963769417) (lf 972874284790382640) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754200477912) (lf 81369229459476) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 88521223397525) (lf 4295442456) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412670170696942895236) (lf 1026943867054456890) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025162911) (lf 972865486348091400) (lf 123710025162911) (lf 123710025162911)) (node (lf 3440925) (lf 891795194960723990) (lf 3440925) (lf 3440925))) (node (node (lf 6778298403) (lf 8412490002516081475612) (lf 6778298403) (lf 6778298403)) (node (lf 1679437) (lf 9150539933640156676168) (lf 1679437) (lf 1679437)) (node (lf 127008828350631) (lf 999910174259494920) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 909828290536620064) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 87967910199328) (lf 1597573)) (node (lf 3288637449) (lf 1008892084880883740) (lf 3288637449) (lf 3288637449)) (node (lf 990904631520952460) (lf 136352864600136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528037642341) (lf 666609717644263436) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187979) (lf 954863185621057590) (lf 999890383050244134) (lf 1187979)) (node (lf 1080961229026328720) (lf 11543199788) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 9150593986731289870426) (lf 1761367) (lf 1761367)) (node (lf 132507124990128) (lf 8191237151226128269324) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 963870386419851398) (lf 14630838362) (lf 972886378143219782) (lf 963870386419851398)) (node (lf 105015575691422) (lf 116560447045686) (lf 105015575691422) (lf 105015575691422)) (node (lf 1794139) (lf 999876089398525960) (lf 1794139) (lf 1794139)) (node (lf 17248952545) (lf 909808493958610964) (lf 17248952545) (lf 17248952545))) (node (node (lf 4228112407) (lf 1117002666804314136) (lf 4228112407) (lf 4228112407)) (node (lf 8486466154191170060422) (lf 981896874993221696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345490593) (lf 972868784883023880) (lf 141302345490593) (lf 141302345490593)) (node (lf 3424567) (lf 7305658335394219212826) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 96762392346660) (lf 2483200005)) (node (lf 26941055131685) (lf 7527172387765978988572) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 119860458373196) (lf 16040714443) (lf 16040714443)) (node (lf 130857723248842) (lf 6493947545257412608012) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 2214731789) (lf 1138746) (lf 891809488611885104) (lf 2214731789)) (node (lf 30239992635415) (lf 9150485875051465343020) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 126459138850916) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 6493929535256949604372) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 16107044875) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 136351656640566) (lf 14161633475) (lf 14161633475)) (node (lf 6241869909) (lf 747680004065902600) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 747680004066017302) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 1008923970718318616) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120437257) (lf 1117010363385823296) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007363) (lf 96764002959368) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 891797393983979546) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760533807327459983364) (lf 123154362794008) (lf 999907975236206628) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 7896161312436369653788) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 8855401042256591503444) (lf 6107619411) (lf 6107619411)) (node (lf 16175177957) (lf 7305631306099873546252) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013707411) (lf 1008916276754251848) (lf 972886383511928902) (lf 12013707411)) (node (lf 135801968320663) (lf 8855446056262632734764) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 999876090942701580) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130743) (lf 720657306655916052) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 94562295316504) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 963886874261880890) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832804045) (lf 891797393312530440) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 855785094336987158) (lf 3293463) (lf 3293463))) (node (node (lf 123156108116112) (lf 1117019159478976536) (lf 123156108116112) (lf 123156108116112)) (node (lf 1663051) (lf 7822338331533634011208) (lf 1663051) (lf 1663051)) (node (lf 15369781444) (lf 909834881834975240) (lf 15369781444) (lf 15369781444)) (node (lf 3424597) (lf 6494019613846566944800) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112710479126669) (lf 1008892087766876188) (lf 855785095410728998) (lf 112710479126669)) (node (lf 16040452263) (lf 8486529180390187106332) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632852) (lf 131955623329876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 7010528436916257636364) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312389) (lf 1035944471588290644) (lf 972881980096708670) (lf 10537312389)) (node (lf 4094124061) (lf 1026920777310011446) (lf 4094124061) (lf 4094124061)) (node (lf 103972048137830297449857048) (lf 7852589136) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 140754200232120) (lf 747678907372978196) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 121506572230805) (lf 475160) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687899719) (lf 15301640250) (lf 56630687899719) (lf 56630687899719)) (node (lf 8265145767599913156766) (lf 93461307228168) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211553) (lf 909809593470238742) (lf 3211553) (lf 3211553))) (node (node (lf 6912663591) (lf 94568469331996) (lf 6912663591) (lf 6912663591)) (node (lf 42336231399437) (lf 8412697192288196706376) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720846534) (lf 6979977224) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408225) (lf 101165808025632) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 855771897110446112) (lf 548869)) (node (lf 819750800901554310) (lf 8043600157037493141532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114947140) (lf 9150593976835685220424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9076870067985174806694) (lf 666609713080860684) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552966797) (lf 10470121500) (lf 7453340380972290916390) (lf 112711552966797)) (node (lf 4362477613) (lf 819749694074175532) (lf 4362477613) (lf 4362477613)) (node (lf 119311307530389) (lf 123159664394326) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856716849) (lf 8191120057635816423436) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 1008923973335646294) (lf 891820485338775620) (lf 1237015)) (node (lf 35738356244535) (lf 8412616117599299239990) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904298930391) (lf 720652908340805640) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007677) (lf 855785094202769428) (lf 1007677) (lf 1007677))) (node (node (lf 720662262378037388) (lf 125351036977176) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 918844280247222336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843297) (lf 111055640756232) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 999881587628425238) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3359091) (lf 1071944679627227168) (lf 1204363)) (node (lf 1333122666856742920) (lf 900805692213428252) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 5436465227) (lf 8855392030659290234956) (lf 5436465227) (lf 5436465227)) (node (lf 7047258185) (lf 6493929530858903093260) (lf 7047258185) (lf 7047258185))) (node (node (lf 1302667) (lf 1035927979182309430) (lf 7010555475006696325162) (lf 1302667)) (node (lf 1499315) (lf 1026915279751872556) (lf 1499315) (lf 1499315)) (node (lf 52232641372183) (lf 131956025983066) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 909804095912099852) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 15033171979) (lf 1071975465952673872) (lf 18143619768329)) (node (lf 4765294659) (lf 8412697182392592056374) (lf 4765294659) (lf 4765294659)) (node (lf 122610379350219) (lf 81366276538376) (lf 122610379350219) (lf 122610379350219)) (node (lf 3449251) (lf 5903651740395191353366) (lf 3449251) (lf 3449251))) (node (node (lf 12819112095) (lf 1080976068271767576) (lf 12819112095) (lf 12819112095)) (node (lf 48933166964805) (lf 1117004865827602496) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564941984) (lf 891806189405683720) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522875) (lf 765696604417376282) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3473789) (lf 12348686372) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 8412616103305648078876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750412361) (lf 8486529206778466173004) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 7453178237092054122508) (lf 1941613) (lf 1941613))) (node (node (lf 3288604689) (lf 119856096297024) (lf 972874283515314224) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 8412634126500250615852) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002144061571270) (lf 131956831289446) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958565) (lf 7969669061156398088212) (lf 958565) (lf 958565))) (node (node (lf 85232590831888008332066826) (lf 819740897712504856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505183301) (lf 125351036977210) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321693) (lf 891795194289242120) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 6272640665065582018582) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293649) (lf 14362001432) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933703852041) (lf 1035951066443415616) (lf 48933703852041) (lf 48933703852041)) (node (lf 59930162520133) (lf 118759604551688) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195211) (lf 747685501624156192) (lf 3195211) (lf 3195211)))) (node (node (node (lf 614411) (lf 136348502523928) (lf 999917870841004068) (lf 614411)) (node (lf 4228243495) (lf 116558702215196) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 8412724220483030745172) (lf 14698602707) (lf 14698602707)) (node (lf 15906480301) (lf 792710503452672012) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 13422362635) (lf 882809985938522174) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 125355869110316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882073) (lf 792721503602212896) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466164312) (lf 7010483405318030360596) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888187405) (lf 1035922479140667416) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 1026938369496236090) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690034767) (lf 87963346403336) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522841) (lf 7305766419586253045782) (lf 3522841) (lf 3522841))) (node (node (lf 6644097059) (lf 6715389547731715719196) (lf 6644097059) (lf 6644097059)) (node (lf 13893214411) (lf 8855355999663247949896) (lf 13893214411) (lf 13893214411)) (node (lf 61029942616103) (lf 909835981346619400) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424599) (lf 792721500716531744) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3506533) (lf 882793494874718240) (lf 286739)) (node (lf 8486322024707295297670) (lf 100066027552796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 9150611991234194735176) (lf 121509793849541) (lf 121509793849541)) (node (lf 7047274597) (lf 828743704692031500) (lf 7047274597) (lf 7047274597))) (node (node (lf 7527046286980976582794) (lf 11543085063) (lf 7305793449980110340134) (lf 7527046286980976582794)) (node (lf 7583834161) (lf 100067101294636) (lf 7583834161) (lf 7583834161)) (node (lf 119311307415701) (lf 9150621006130030886998) (lf 119311307415701) (lf 119311307415701)) (node (lf 13577312605488510992464) (lf 792710507210866700) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84023517438318590189256710) (lf 1035945571368353878) (lf 999906875724660804) (lf 84023517438318590189256710)) (node (lf 35738356211743) (lf 7896125297933001785398) (lf 35738356211743) (lf 35738356211743)) (node (lf 136903762026697) (lf 101164465094664) (lf 136903762026697) (lf 136903762026697)) (node (lf 14020074998952721350716) (lf 855765300040679444) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 990879889489035404) (lf 918844280247222296) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118211393167559) (lf 1008916274136809536) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332287299617) (lf 6979616776) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522857) (lf 828750302701420570) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597587) (lf 3408249) (lf 972868784883023908) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 981870486714056732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 8412679180088710447180) (lf 5302214727) (lf 5302214727)) (node (lf 8121032777) (lf 675616915288408076) (lf 8121032777) (lf 8121032777))) (node (node (lf 1433735) (lf 12214951990) (lf 7969849217236121141290) (lf 1433735)) (node (lf 12282388627) (lf 11543248940) (lf 12282388627) (lf 12282388627)) (node (lf 103367511405016791359471638) (lf 9150612004428334268512) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007699) (lf 8781559983183671934988) (lf 1007699) (lf 1007699))) (node (node (lf 48930482233365) (lf 15301640203) (lf 48930482233365) (lf 48930482233365)) (node (lf 13356277955) (lf 123157516910646) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253867210) (lf 855765297221763080) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3383707) (lf 8191048005539336503318) (lf 3383707) (lf 3383707))) (node (node (lf 14966579355) (lf 981901273039798296) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 1035944469373550656) (lf 57729796874311) (lf 57729796874311)) (node (lf 6913040483) (lf 93465468026888) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 101165405372442) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 9059893259) (lf 972881979022753828) (lf 581639)) (node (lf 130304007577741) (lf 109961632350236) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 126457528238156) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315693645) (lf 8781343810401557757964) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 918844284206678088) (lf 891817192172601406) (lf 11879456909)) (node (lf 101717107957911) (lf 8265096202707324796972) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 7852589064) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 6272586620770541846548) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407060603027) (lf 954848888546885656) (lf 120407060603027) (lf 120407060603027)) (node (lf 112713432342723) (lf 1080973869248479290) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101305051) (lf 999881586956746760) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 8191102048734865047574) (lf 3326223) (lf 3326223))) (node (node (lf 123705863954589) (lf 1080987063388209176) (lf 123705863954589) (lf 123705863954589)) (node (lf 99135754527527676485861384) (lf 1035953265466703936) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 107598678076773038304280644) (lf 891817184522125320) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490125) (lf 999887084515000352) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1663115) (lf 774704907143184412) (lf 7453250308979743342630) (lf 1663115)) (node (lf 11879702695) (lf 9150566931048665137180) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 8486529211176512684116) (lf 14698569875) (lf 14698569875)) (node (lf 1648378493358686254) (lf 6272640659568023879692) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 46731190542357) (lf 1026932874287022156) (lf 7969885257028256448574) (lf 46731190542357)) (node (lf 34638576115755) (lf 136350985551916) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426865737) (lf 855780694075883568) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956299961) (lf 720657311219318804) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85837127663781805736280076) (lf 900819985864507416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670172896167502018) (lf 1026940568519524410) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025195735) (lf 855771894291628040) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326235) (lf 7305793441184017317910) (lf 3326235) (lf 3326235))) (node (node (lf 12013887651) (lf 7527046286976412385308) (lf 12013887651) (lf 12013887651)) (node (lf 14698537163) (lf 8043735289215570313288) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563847118798886) (lf 108858631045128) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440987) (lf 855785095008075808) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 891800694129475616) (lf 1138821)) (node (lf 3288653833) (lf 954848888547131420) (lf 3288653833) (lf 3288653833)) (node (lf 121509793800333) (lf 126457259802696) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500755017) (lf 7453151215494289850380) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 385035) (lf 100064618348598) (lf 8191246172719034187814) (lf 385035)) (node (lf 97318457409680) (lf 954857684640153644) (lf 97318457409680) (lf 97318457409680)) (node (lf 972894631594852500) (lf 136353804124246) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363505) (lf 7231979437793722482700) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 819742003734659206) (lf 14362435670) (lf 972886377069412422) (lf 819742003734659206)) (node (lf 12819284126) (lf 8486421108292781178934) (lf 12819284126) (lf 12819284126)) (node (lf 1117012018962530504) (lf 909804095508938760) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17181802716) (lf 7969885233938512265236) (lf 17181802716) (lf 17181802716))) (node (node (lf 2080595991) (lf 1008916274136809496) (lf 2080595991) (lf 2080595991)) (node (lf 127008023109831) (lf 13422362688) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025212121) (lf 855775192826560520) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522861) (lf 7969714100451206758426) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 93465468026916) (lf 4630585349)) (node (lf 11611234467) (lf 1080949679992602652) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 8486484170782192386124) (lf 7449862223) (lf 7449862223)) (node (lf 16040878251) (lf 693631310845132812) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695919) (lf 119856096297018) (lf 855780691592855600) (lf 1695919)) (node (lf 1458324) (lf 8265042159511796252716) (lf 1458324) (lf 1458324)) (node (lf 135804653084887) (lf 136354475212896) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 5682272796012252938260) (lf 2023651) (lf 2023651))) (node (node (lf 10330573011789929414664) (lf 15435874315) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13624729795) (lf 8855473083357955145782) (lf 13624729795) (lf 13624729795)) (node (lf 999919527894007962) (lf 81370839941128) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 7969714098252183502870) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843104918) (lf 1080980466318344216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259986953) (lf 1008923970718318656) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369789635) (lf 96762392346632) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7453367395972985421850) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1677795333) (lf 112159246352408) (lf 107757508788260) (lf 1677795333)) (node (lf 129753983303820) (lf 8855355975473992138780) (lf 129753983303820) (lf 129753983303820)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 1941733) (lf 6493974566855176880140) (lf 1941733) (lf 1941733))) (node (node (lf 1812127763) (lf 954873077803057163) (lf 104465953521726) (lf 1812127763)) (node (lf 135802102669479) (lf 117659287601196) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603593) (lf 765688910721662988) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 7453178241490100633620) (lf 7986667575) (lf 7986667575))) (node (node (lf 981871590655615114) (lf 1035913683047514136) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125907840311491) (lf 981896874993221690) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305045) (lf 765696601867108360) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 7010555464011580047382) (lf 3211543) (lf 3211543))) (node (node (lf 123156108132508) (lf 1080989262411497496) (lf 123156108132508) (lf 123156108132508)) (node (lf 13490503876) (lf 1117024657037197376) (lf 13490503876) (lf 13490503876)) (node (lf 107598678076773038304034852) (lf 999903577189629960) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342673) (lf 7969741125347505913888) (lf 3342673) (lf 3342673)))) (node (node (node (lf 81000834017446539126980612) (lf 900805696441352220) (lf 7969786164642314584102) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 8855446047466539712540) (lf 12819226795) (lf 12819226795)) (node (lf 46734814781461) (lf 9150621005030519259220) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192058063) (lf 747674510937079820) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10537312403) (lf 963886877550231636) (lf 999903577189777470) (lf 10537312403)) (node (lf 94905178115550791936065562) (lf 900819985864589366) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287234073) (lf 104465953628222) (lf 53332287234073) (lf 53332287234073)) (node (lf 140754200477880) (lf 6494001592850987663380) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88521223397517) (lf 109955995090968) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670172895966150788) (lf 15033172026) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122610245099727) (lf 999887084514967560) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490077) (lf 7969885235038023893014) (lf 3490077) (lf 3490077))) (node (node (lf 6778363941) (lf 8486276978811053899804) (lf 6778363941) (lf 6778363941)) (node (lf 44535388921925) (lf 116561655005256) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941351) (lf 111057654333448) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 101165807829024) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1071944679627030560) (lf 1138823)) (node (lf 7046832165) (lf 1026906483658801180) (lf 7046832165) (lf 7046832165)) (node (lf 1062962225558880396) (lf 7896161338824648720460) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129454227529) (lf 5682272791614206427148) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1187975) (lf 981884783653765174) (lf 91266445082662) (lf 1187975)) (node (lf 131953275027600) (lf 900814488306450476) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232775721031) (lf 123159932829786) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153054011731837104) (lf 7453376395475658784780) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7896026205551422750854) (lf 14630469643) (lf 999907975907491910) (lf 7896026205551422750854)) (node (lf 1441187619047702576) (lf 8265105215404137693238) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 52232909840411) (lf 76972793364488) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303889133792) (lf 972858889278717972) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 6375596055) (lf 13422362648) (lf 6375596055) (lf 6375596055)) (node (lf 8486466157489772093574) (lf 1008918473160097856) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709890961569) (lf 999890383049900040) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522871) (lf 7453232287984164061210) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 972874282441244708) (lf 4630683653)) (node (lf 26941055131661) (lf 7822320292945868685340) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 8412724216084984234060) (lf 14966972615) (lf 14966972615)) (node (lf 130857723248810) (lf 828747003226963980) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 3288473613) (lf 109960223064128) (lf 7969885249331675054128) (lf 3288473613)) (node (lf 34638307581975) (lf 109962706092076) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 9150666049822886068324) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 828744804740546580) (lf 1859763) (lf 1859763))) (node (node (lf 32437673631771) (lf 16643981319) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235375299) (lf 109955995140154) (lf 15235375299) (lf 15235375299)) (node (lf 6241869901) (lf 765694402843820040) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 765694402843934742) (lf 3260685) (lf 3260685))) (node (node (lf 35736342732817) (lf 1026938369496236056) (lf 35736342732817) (lf 35736342732817)) (node (lf 57730333745221) (lf 14362001472) (lf 57730333745221) (lf 57730333745221)) (node (lf 15504007331) (lf 104465953177608) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 909811792493494298) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 123151744958475) (lf 108858631045156) (lf 1138699)) (node (lf 4228259887) (lf 8043735265026314502172) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (node (lf 16175177933) (lf 7453205258689818394636) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 1026930675263766600) (lf 108864000032838) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 9150593961442522431532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 76974069186572) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 6125039689778361270292) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236565) (lf 900814488306286616) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342661) (lf 981901273039798330) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832803997) (lf 909811792090447880) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 101165136740374) (lf 3326231) (lf 3326231))) (node (node (lf 2617548835) (lf 15435874328) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 8043699260418551283784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129757741859012) (lf 107757508788232) (lf 129757741859012) (lf 129757741859012)) (node (lf 3473749) (lf 828759099197227040) (lf 3473749) (lf 3473749)))) (node (node (node (lf 112711552868493) (lf 1026906486276390940) (lf 891813892429758502) (lf 112711552868493)) (node (lf 16040583343) (lf 125354795368476) (lf 16040583343) (lf 16040583343)) (node (lf 102762974708232082422267924) (lf 136353669906516) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1080995317645164718) (lf 7231889365801174908940) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117108525670533) (lf 1117009264881107028) (lf 999903577860980798) (lf 117108525670533)) (node (lf 4362575917) (lf 1035927976698970166) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509781) (lf 8255242320) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007707) (lf 747678908983590932) (lf 1007707) (lf 1007707))) (node (node (lf 121506572230797) (lf 109955995140120) (lf 121506572230797) (lf 121506572230797)) (node (lf 56630687883331) (lf 15435874362) (lf 56630687883331) (lf 56630687883331)) (node (lf 1008928926708973726) (lf 96760244764680) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3244321) (lf 999881586957221910) (lf 3244321) (lf 3244321))) (node (node (lf 88859811120685952352403462) (lf 819740897981153308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 59928820162629) (lf 8855419050058031251528) (lf 59928820162629) (lf 59928820162629)) (node (lf 1108016365720846502) (lf 999917870841004040) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440993) (lf 7231979448788838760480) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155659) (lf 3391845) (lf 7305793446681575456800) (lf 155659)) (node (lf 1035923583015338118) (lf 8412535038512355262492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947084) (lf 123158724870216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454243941) (lf 6124985642184786214924) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6346382602072256233604) (lf 900814488306286603) (lf 7969849215037097885734) (lf 6346382602072256233604)) (node (lf 7583703085) (lf 819749694476828716) (lf 7583703085) (lf 7583703085)) (node (lf 117112149942421) (lf 8486529212276024311894) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722695761) (lf 765688909446594572) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836387863) (lf 1008923973604081750) (lf 909834882237677636) (lf 47830836387863)) (node (lf 35738356244527) (lf 8855337975369133785142) (lf 35738356244527) (lf 35738356244527)) (node (lf 136903762043081) (lf 76968229961736) (lf 136903762043081) (lf 136903762043081)) (node (lf 893021) (lf 7231979442191768993812) (lf 893021) (lf 893021))) (node (node (lf 990879889489084564) (lf 131948912050200) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 113812943986883) (lf 954873077803057216) (lf 113812943986883) (lf 113812943986883)) (node (lf 53332690018385) (lf 5369004040) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375401) (lf 720660605190799386) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1335435) (lf 3391859) (lf 792724797103849508) (lf 1335435)) (node (lf 1333122667527847944) (lf 918820090991345692) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 5436465223) (lf 9150539935839179931724) (lf 5436465223) (lf 5436465223)) (node (lf 66528037642313) (lf 828744804203675660) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433739) (lf 1116992772206690358) (lf 792726999885283370) (lf 1433739)) (node (lf 1466531) (lf 1035922479140831276) (lf 1466531) (lf 1466531)) (node (lf 65426780905495) (lf 136354072559706) (lf 65426780905495) (lf 65426780905495)) (node (lf 974931) (lf 7969903243938975268876) (lf 974931) (lf 974931))) (node (node (lf 48930482233367) (lf 15033524320) (lf 122052770775120) (lf 48930482233367)) (node (lf 5033746499) (lf 119858981978166) (lf 5033746499) (lf 5033746499)) (node (lf 122610245066907) (lf 747678904554258440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 693636808403271702) (lf 3482023) (lf 3482023))) (node (node (lf 14966595743) (lf 1117004865827602456) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 13690830912) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564909216) (lf 909820588183601160) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3350935) (lf 7969759136447480545306) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3506557) (lf 12348882980) (lf 73735)) (node (lf 90673421238057828838834188) (lf 8486403079600620503068) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53331750395977) (lf 8855464088253328293964) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194661) (lf 693631313797922828) (lf 7584194661) (lf 7584194661))) (node (node (lf 5436088337) (lf 1105984) (lf 8781623053369664536624) (lf 5436088337)) (node (lf 11437512780695877238806) (lf 8855355984270085161004) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8191327264458147414166) (lf 136354877866086) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958549) (lf 675621314945531924) (lf 958549) (lf 958549))) (node (node (lf 85232590957989897410068490) (lf 85765799510040) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 136347495432250) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241820749) (lf 909809593067159560) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 6494001593950499291158) (lf 3244303) (lf 3244303))) (node (node (lf 87045020344130017658339344) (lf 14630469656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729796874249) (lf 1080987063388209216) (lf 57729796874249) (lf 57729796874249)) (node (lf 55531981545509) (lf 122058139484168) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342667) (lf 855771894291660832) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155211) (lf 196615) (lf 118754235842596) (lf 1155211)) (node (lf 7449468967) (lf 117658213859356) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 8855446078252865290324) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 855760899175383052) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 13422911560) (lf 7969876249829001691198) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 126455380754476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 972865488697360416) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988264583272) (lf 7305631310497920057364) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 51129505521677) (lf 1080958476085461016) (lf 51129505521677) (lf 51129505521677)) (node (lf 117111747289221) (lf 1080981565829988410) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690034719) (lf 747685501624123400) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195163) (lf 7969849206241004863510) (lf 3195163) (lf 3195163))) (node (node (lf 11476983971) (lf 774704901707366428) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 9150503904843137646664) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273252903) (lf 108857020432392) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342681) (lf 7969786161343779700768) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 891800692518862880) (lf 548883)) (node (lf 3288653861) (lf 85766202408988) (lf 3288653861) (lf 3288653861)) (node (lf 130305886871749) (lf 125357748158536) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528037642343) (lf 7010429357724455305228) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046286980775231620) (lf 11543085067) (lf 882796791798988838) (lf 7527046286980775231620)) (node (lf 62126769446929) (lf 94562295431212) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330671253) (lf 126458199326806) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510992432) (lf 855785093665898508) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517546408279781031942) (lf 1080981567373705302) (lf 107759119499332) (lf 84023517546408279781031942)) (node (lf 34638576148527) (lf 8043699250522946633782) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930377) (lf 855760899175186440) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105581) (lf 7453367392674450538516) (lf 2105581) (lf 2105581))) (node (node (lf 2214846487) (lf 954873077803057176) (lf 2214846487) (lf 2214846487)) (node (lf 127007486189767) (lf 1026930672914726976) (lf 127007486189767) (lf 127007486189767)) (node (lf 12986944728738600517712) (lf 765703198936973320) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195179) (lf 7010483408616565243930) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3424633) (lf 999890383049900068) (lf 1597603)) (node (lf 10994466657705893576714) (lf 1008892084880932892) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 9150548943038434689100) (lf 6375989323) (lf 6375989323)) (node (lf 16040960227) (lf 7969669056758351577100) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695879) (lf 9328656442) (lf 855777394668585002) (lf 1695879)) (node (lf 12416606357) (lf 7527172396562072010796) (lf 12416606357) (lf 12416606357)) (node (lf 119311441748167) (lf 125359358771296) (lf 119311441748167) (lf 119311441748167)) (node (lf 811091) (lf 8191327223218675843084) (lf 811091) (lf 811091))) (node (node (lf 48929945329673) (lf 15301959780) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 8486529194683838267446) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253867162) (lf 891794094777597960) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178761) (lf 6493974572352735019030) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 1008922871206674456) (lf 12819095703) (lf 12819095703)) (node (lf 44535120453641) (lf 1080980466318344256) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778806307) (lf 101166881308680) (lf 6778806307) (lf 6778806307)) (node (lf 3473729) (lf 7305766421785276301338) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 85771235328024) (lf 999903577189629988) (lf 1237127)) (node (lf 96768634470540) (lf 7822338307344378200092) (lf 96768634470540) (lf 96768634470540)) (node (lf 101553310987325458780586000) (lf 9150666036628746534988) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7315693613) (lf 720652908609404940) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 918844280247222283) (lf 104465953325118) (lf 11879587985)) (node (lf 105015777091751) (lf 8855392013067104190508) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 8255242248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 828747003763834900) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407194820755) (lf 963856087935844376) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111478853827) (lf 13422362682) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832853205) (lf 82470351585288) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 747680008495218710) (lf 3195157) (lf 3195157))) (node (node (lf 123705863938193) (lf 1117015860944044056) (lf 123705863938193) (lf 123705863938193)) (node (lf 119310502125765) (lf 1080989262411497536) (lf 119310502125765) (lf 119310502125765)) (node (lf 107598678076773038304280612) (lf 909831583300042760) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178833) (lf 87967909838880) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155085) (lf 819740903416971292) (lf 8191120071929467584550) (lf 1155085)) (node (lf 12819243183) (lf 119857237147676) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 9150611997831264501844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194343) (lf 7305658327697637818380) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182728842672787832836) (lf 13690830855) (lf 8191246185913173721150) (lf 10182728842672787832836)) (node (lf 34638576050203) (lf 100059853570102) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972287513) (lf 855780694478536752) (lf 48933972287513) (lf 48933972287513)) (node (lf 136905775325369) (lf 792714901499183124) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127663780156267462668) (lf 1026920777309929496) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7822338331541218279556) (lf 1117012562409111610) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025195727) (lf 891800691847462920) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375389) (lf 7453367393773962166294) (lf 3375389) (lf 3375389))) (node (node (lf 15235113123) (lf 8043555121041219354652) (lf 15235113123) (lf 15235113123)) (node (lf 14698504387) (lf 8265096218100487585864) (lf 14698504387) (lf 14698504387)) (node (lf 108203214755541699262988326) (lf 1071965570347876360) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473755) (lf 882806692772347936) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 909815092638990368) (lf 1204357)) (node (lf 7046832167) (lf 963856087936090140) (lf 7046832167) (lf 7046832167)) (node (lf 130305886822541) (lf 9150666034429723279432) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121032807) (lf 666609716033650700) (lf 8121032807) (lf 8121032807))) (node (node (lf 647179) (lf 900819990092513334) (lf 891803992664358950) (lf 647179)) (node (lf 131953275027628) (lf 1026915279751823404) (lf 131953275027628) (lf 131953275027628)) (node (lf 990909030104334484) (lf 8412724223781565628506) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753663541484) (lf 7453340366678639755276) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 963857191810515078) (lf 1026940571136852058) (lf 999907975236288582) (lf 963857191810515078)) (node (lf 12819218590) (lf 112162400469046) (lf 12819218590) (lf 12819218590)) (node (lf 1117015867454570696) (lf 76971182751752) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249018097) (lf 8191246162823429537812) (lf 17249018097) (lf 17249018097))) (node (node (lf 4228112411) (lf 1026930672914726936) (lf 4228112411) (lf 4228112411)) (node (lf 7896134315035445444742) (lf 954875276826345536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141302345490649) (lf 891803990382395400) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359031) (lf 6272640667264605274138) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 101166881308708) (lf 1409392645)) (node (lf 783720904639398026) (lf 1116978477548437532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 8855419052257054507084) (lf 13893198023) (lf 13893198023)) (node (lf 16040681643) (lf 6125012663782550487052) (lf 16040681643) (lf 16040681643))) (node (node (lf 7600842271574581133446) (lf 475143) (lf 7969849220534656024624) (lf 7600842271574581133446)) (node (lf 1507476) (lf 8412616112101741101100) (lf 1507476) (lf 1507476)) (node (lf 122610110881943) (lf 8855473108646722584676) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 5903633724897170210836) (lf 2023635) (lf 2023635))) (node (node (lf 10330573015638421454856) (lf 15436177510) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 14161600707) (lf 126456051843126) (lf 14161600707) (lf 14161600707)) (node (lf 1810525) (lf 720658405899026440) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 8191075027137100775446) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 1117009263874179096) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 1026938369496236096) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369789603) (lf 972874282441244680) (lf 15369789603) (lf 15369789603)) (node (lf 3178821) (lf 882790194729222170) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1677860873) (lf 116557292929048) (lf 107759119400996) (lf 1677860873)) (node (lf 129754184654988) (lf 9150503880653881835548) (lf 129754184654988) (lf 129754184654988)) (node (lf 6107603027) (lf 8412679184486756958292) (lf 6107603027) (lf 6107603027)) (node (lf 1941709) (lf 828750301761896460) (lf 1941709) (lf 1941709))) (node (node (lf 10134659219) (lf 963880280480464968) (lf 107764488405060) (lf 10134659219)) (node (lf 135802102669463) (lf 119858310889516) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882133) (lf 909804098395127820) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 693635711844433940) (lf 16712130791) (lf 16712130791))) (node (node (lf 981870491076804746) (lf 1080949679992307736) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377182403) (lf 1035940071326974010) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305037) (lf 855768595756695560) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 7969786155846221561878) (lf 3227927) (lf 3227927))) (node (node (lf 1008894837821505680) (lf 15301640216) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14497161414) (lf 16107044928) (lf 14497161414) (lf 14497161414)) (node (lf 129757741859012) (lf 104460584468488) (lf 129757741859012) (lf 129757741859012)) (node (lf 3375445) (lf 8191102054232423186464) (lf 3375445) (lf 3375445)))) (node (node (node (lf 95117487743109) (lf 900805696709787676) (lf 8191147093527231856678) (lf 95117487743109)) (node (lf 16040452267) (lf 9150593952646429409308) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 126458065109076) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 8781397853597086302220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 963886877818667092) (lf 104460584615998) (lf 117108525670547)) (node (lf 4362575931) (lf 918834384642506806) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769369) (lf 104465953677374) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315055288) (lf 7010510426915794632724) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121506840682651) (lf 116553870163992) (lf 121506840682651) (lf 121506840682651)) (node (lf 8412670172896167501956) (lf 1035953265466703930) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 122610245099679) (lf 87967909806088) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522845) (lf 8191246163922941165590) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 8855211860285916020764) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 8265105225299742343240) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407143297191) (lf 118753162035208) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342687) (lf 972878685319921696) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 8191327234213792120864) (lf 1204359)) (node (lf 7046733833) (lf 1080949679992553500) (lf 7046733833) (lf 7046733833)) (node (lf 1062970472097464460) (lf 8265096220299510841420) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584161893) (lf 675616912335618060) (lf 7584161893) (lf 7584161893))) (node (node (lf 1302673) (lf 1008906381149601846) (lf 8191327237512327004198) (lf 1302673)) (node (lf 131953275011216) (lf 918828887084367916) (lf 131953275011216) (lf 131953275011216)) (node (lf 52232775720983) (lf 8486529214475047567450) (lf 52232775720983) (lf 52232775720983)) (node (lf 140753663541424) (lf 8191246158425383026700) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 18143619768341) (lf 14630871130) (lf 111057654382666) (lf 18143619768341)) (node (lf 1441187619047702560) (lf 8412679167994082541622) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 104576584825608357357961290) (lf 675621309442588680) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 999880487445594132) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 954875276826345496) (lf 6375858207) (lf 6375858207)) (node (lf 8486466157489704943750) (lf 1026932871938015296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141302345441441) (lf 91266444738568) (lf 141302345441441) (lf 141302345441441)) (node (lf 3359035) (lf 8191102050933888303130) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 96764002959396) (lf 10000375941)) (node (lf 24741897609229) (lf 7896107269240841109532) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 8486511192379956658252) (lf 16040714439) (lf 16040714439)) (node (lf 130857723052202) (lf 7010456379322219577356) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5435957261) (lf 109955995140107) (lf 972874282441506864) (lf 5435957261)) (node (lf 65424633159703) (lf 7822338316140471222316) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976631495) (lf 131956697071716) (lf 122609976631495) (lf 122609976631495)) (node (lf 1728691) (lf 7010438369321756573716) (lf 1728691) (lf 1728691))) (node (node (lf 32437539397651) (lf 16643981323) (lf 32437539397651) (lf 32437539397651)) (node (lf 8338874188302428700867) (lf 112155286831162) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241869853) (lf 792716001010696200) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 792716001010810902) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293661) (lf 1035945568885194776) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166948361) (lf 1026940568519524416) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859779) (lf 107764488110088) (lf 1859779) (lf 1859779)) (node (lf 3260743) (lf 7969903251635556663322) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 125353386082328) (lf 118753162035236) (lf 106507)) (node (lf 7449485359) (lf 8265096193911231774748) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 117661971955796) (lf 14698586323) (lf 14698586323)) (node (lf 16175177901) (lf 720652911562194956) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 1035937874518523976) (lf 118759604551760) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 123156845821996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348761) (lf 792714906532446228) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 6272613642368306118676) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 954857684640038936) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377215173) (lf 1080980466318344250) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832738461) (lf 84667764260872) (lf 14832738461) (lf 14832738461)) (node (lf 3408153) (lf 972878684648833046) (lf 3408153) (lf 3408153))) (node (node (lf 2885984291) (lf 1117024657037197336) (lf 2885984291) (lf 2885984291)) (node (lf 12175202411205714526218) (lf 8265060189303468556360) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15839568068) (lf 972885277557686280) (lf 15839568068) (lf 15839568068)) (node (lf 3490133) (lf 7010555469509138186272) (lf 3490133) (lf 3490133)))) (node (node (node (lf 95118293049477) (lf 1035913685262712860) (lf 101166210482214) (lf 95118293049477)) (node (lf 1450033) (lf 126454307012636) (lf 1450033) (lf 1450033)) (node (lf 102762974726246480931749908) (lf 119861129461846) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974385) (lf 7305676342096147333132) (lf 1974385) (lf 1974385))) (node (node (lf 14295474325) (lf 14227767307) (lf 891820483728162884) (lf 14295474325)) (node (lf 4362575901) (lf 12214337590) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764553) (lf 666609712007053320) (lf 119311441764553) (lf 119311441764553)) (node (lf 1007675) (lf 7010555462912068419604) (lf 1007675) (lf 1007675))) (node (node (lf 88521223348365) (lf 116553870213144) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 1117024657037197370) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1008928926708908190) (lf 12348325896) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 82470352060438) (lf 3277089) (lf 3277089))) (node (node (lf 100617059360931) (lf 819740898383806492) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 119860189937736) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071983720075411622) (lf 118754235842568) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490145) (lf 855771895499833376) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p31185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc642087708e8720e43a147b38f6a1eca3d2c7b50f491e563da87948f1b1ed43c647778f6a1dda3b2c7b50ec91ffe40087fe8fbf20043ef47cd90021f323e1c8010f851dd640087749027208440947cb90421f2a405c82110151ace42586b29023212c40847a78f4e20623fbc7a70fed1f9e3d387e68fab1e9c3ea47f58fea205a3f9c8150fe51dfe40a877e8e1b21243864843908e1c3241fc83f0e1920f641e870c904b2114386472190861c32359c8250d6500463908010a3d301448f451f78dfa47da8e0c6d7238146be2ae91aea38b1b648e2428f80d60a3a1f8c06d07e1023e033808e8117019c045420580a20812106c051041908260288208840f0144103420b80a2082a11bc06b046d454603591508733014c1cc4115809e045208dc04f02350476027811c8113019c044408780ce021a046c067011904660278118822f013c08b415380d2054a0a8c06902a1055e03481568737014c1cd439d80a60e721cbc053072d48ce36b91b2a2eb0cd48ba513380a244ca918c6610e2948be0d18783809e1e0a916c5bf00611e4e4108792a4571c6c3505229809e068c08a52278cca0942912c5070db21bca911c665083148862ce859f0e290e7e029839ea43f069c2c1521d8afe160490dc4650a65486632c82528f8f1e9c3e3410b81a2047c0855217805a0dd28ecc1a3016d475e1c884ca8f1f0eb48eb42318f1e08c23a4c0d7056902663a480989177476403a474585de22ea397c7450e5d208e41187b50f660c8a41dc7bb0f8b20ec3e2521580d609ac05b521380b2271a908c293016d474604c91d10219483e066805104da02da906c19700c24832449c2bd1125483606a82bd23c1482e051829ca4131f3c228474d8e9a0262903c48d0a31481602381250219480e28e856a904f0a145eb47438e8602623c2c841104e1aca39fc73f0f091da6182897a8e3f1d5c3b441c7802202640e3871ea403035c15951ff81d60ad23e0c7a70f8147668ec8098a3fb09c434b40ef8066011c060815d00b61cc407751fba3d60c8a8fcc0cd052947de29c845b0ac614828fac563195d47ce1378316845b018c11651f183560b9a8f7c78b106547b617e828506451e8642087a08e831f543d387408e7f1fd439f51eb905e1eb28f4c26d0409479e37391e58e1a20b4420883e8f1720843c546e98d86115c278853b0dd11ca639487dea3c746142c847eb90821faa3d4c28d06391e7e3cf884b0f5120be418882e8e971d2c04c47d990821f62396c31d0e5a1e7a3dcc609229d1d3e06587b88e631d3c41d8730a39f11042bf4829813e02948e7422f845e1e3e04c81c70f1d1e064148780a3c3012404c91d1021d477e425879ea3bb02cc18d473990761ce28a9c6b30e1a454c41251db90761e3a8ecc74310721cda391c7c101321c8c3a647478e8e02628ebc09907021d1c3dec8290f79475619384a507091d5e4148756a3a31d5c41487468f73019c0bf91ce8ea720e43a9476b902a1daa3bcc27905c51d9e41d87668e8b20e43dc41c790761d12062c0c5038e02648e8877882ab01a40aa51d3813e0a523c1c0d702291d663ac88150f0521b60af886c82b301a406f8158a3a320e43a151cf807e021a8e6c09f01420c6a8e5c2e90de9207e34787278e4e207a8e4c06902b10c5621e858286270c540588312a38f02cc18b479d86b2156c248472b8e561e728e2c5010ded470e0f481eb0d81470628686f28dd311ec3ef86e90e531ca441a51bf8a8a06ec2c847a98f520c7a8dec6cb0c2a1b928ddc14102d546568ca879e8e4b20bc39287ad063946e6368837b095146de15282b2a34f06cc8d38316a36b1b6c17486f6a3671c5c379472d8e5a1ea28d8c28d15c146be22e8501235546b622e855d235703fc24951a98f521e5e4258796a34f02d42c051a58fb221043fd51a3837e0c7a8d0c6c30dd1467e2a88714a33b0424162519b8ee61f6e41887da8fd31fa4425876e8ec71ca43b151998fae465e42587e8a32b212c4155193819e0a528c8c7d70fc7212c3f1518f8abe01ec0e78188a31b1b5426f810909550a3e13a823683830a3c0e08322a317142c38c86f2a313195c2a883eb0831461e372858f230b20bc41887fca307175c3898490a3031b1c26a845508f115f619a857c87630ec46fb83ad1bd10ec68bf8dfb0762379a8bfc3c3075637b28bec05307321b741cb517b902a1d628bcc0a9015e00c28bbc70d101220c442144c78dba131c0298437073145d60298437072d45ce36c8578a2e3014c37986d70db20e7a8b7c441016d45b606e846ea2d7155c20f51698d6a1aec26451678dae1be23f8c8390fe1076e2ab842283ab076c04f81d4a2cb143c37d51638cca1c528b0c0cf0539457e138867c8afb01b421b83f0899b133435b84c68af315f40598578a2bb1c3418e883f10821eaa8adc6cf09ee1ba28acc55f0e29455e28f91558e1a1fa48a9c84b107945460f38236a29f1b0c37385cf105a201e4208806a29b090c8a5c70d0f26208442251498cca451e2ab8714a28b14e4290514381ba039c0c351418d861b3427286e8a27f1aec35b86010bf609ec102513d8d861b3c374513b975e0bf4567513988c2118c01851378c960a2434851358dfe0a8c18282f705e144ce0f38273041944c629c86fd0ac6116c28f512f8512192c121512d83f6088a372c6c30dc9) (ReplayFast.packedGroup 6 0x24ba75ac06700d23ad472c4e89a5221c82733ce67047e08ec7445327815202940368069264e16042984e679cce08f481c534180da019c20f4f8b8d864d02729c06b1f16394c0af81631dbd394e7c5806700d638240ae8e52a683479499fc6290dcd4cf6275933b88ae11ea999c06d00d2153c99953398d4e11ea8cec6d523394cde22a84d908f54cd62a486d50212136407684ab232211ea999c45f0a653c9638981889d6b4cc415e8eb51e4a059470e533180ce01a47c48ecb02ca38da40fc81f10493e3e412880b0b993e2e033806b00d238e47c581651d9922b67c788aca65f094c996c0a701360a72995d24d0c7d3b4635e82b49cb3019c0348e0f9c1e3b42162c6cf0589383e7078ee502c63962994c7a10f313e3e18288ca9da33b447c742c5858a4684395c72b106d4c9e036806924354c96394847a8def1b6437b5323804a029408a532182ca057472352b3a5661c8298fd2df08f14c7640387c90d56173a768ced102ca38fa707c15d02be383a98dc1631cc14c6613981e7040d4c5e35286af095107b60f681ef0d8120ee3f587fb0b210f862168327070a20ec1f053158aae103c38a5313819e069c05b5311887e0e72987c02d260e44e4081530d8c42186c60851ab8c8e4bf2307c60f0c2a182460548ed871200c246ec55909fa11748d548cd91ba23341a388ec91bb0d241a188dc9c230fe41fa8e10a6170bf4144915ca6131a3c397c72710650b26397837e85830b0435482c884df09bc14a51d18ffe210a13ac06b04ea02da398c6570c7903c61df847700b61cc4078471f81ca4722116c04923a1050e0688163032a050c38f810c83bf077c11f822ca60f16ec36f86c0823b06a406f811ca60b12cc972c43d07390a7e21b92e4849b0934066808a852f0a7c0508296a60705fc15a53018abe02140c652ff84de0c6a50aca1505fe2d0297ec5ad0b9d4bee22a84d308f520464088804a5f3155438a52f78aaa124297ac7170de94bce232852ea5e303640a852ef89221aec2eb52ed88be1e72975c45f09214ba638b92e78ca61c52972c33507310dde38b871486db0db400d8376a5c720943938690a5c31bcc35a85d8a5bf1f7c42152dd8e321c5296dc5390b214b662a7845f09254b5e1f5927aa5ab1f6440385cd0d5e11e2969c54706921022968c34123114b3e22f8496a59b1b8426752cb8dc20b82964c35f258f117424a52c58e3616a2961c45d09254b0638d8714a57f1f6c3d152bd8b6618ea95dc55107d614b295cc7751085460e1af9182a56f16dc01852b58fbe20d48d052b38fb611ea958c275062d4abe0e18592880f112c3248406a55b03f424b52ab8b6e16d401852978a8a4a5a954c4e908f20d0421152a788be14b2908c29124214a3e29d928ea54b47ac18f41cd839e073405b52a381fe0ad2950c6450e294a7e38686a323414a762d985d8a537479437247ef8f961fba94cc50d23654a5e030805f252b0bfc949c1bf02d94a4641791a0a51f115c291528d80ce032c05b528b8aa214ca796c32d079e0e5a795c04101111d4e79581950ea53cae7968f2b033a3ec2796c19b032e067c79647538332065c7b447398e721eea39bc7530e6d4a262dc863a817b02f41fd803910714a1e2ac818c8e5f1cbc02d52859d5a17a474e52838a9a155c0a98017011115d62ba84650a594a060d480df02a1169e33284208b47169c38885a2a4ff03940a8527d8352045293dc4650a9a15b4296527981b206840b98150a4ef02fc01c83ff00e9490632a924082ab05440aa80e70a5906960d281d8a4eb06cc2c0522d8b8248b2939c693053549c6033818aa4df157438a526d86720cdc360423180c6098c1778230a4d70cc41b75269854a0ac2933c43d073d49962148742a4c706c408a52618cae190292fd1a9063949762d985d6a4b709c414a51d9809e476292cc0b103a1495e2ad8714a4ab0a74929c65f04a9494632e915884fb06cc13e524f8206036c158524d8cfa492e2dc8640a49313fc22e879ca48f0c941bf52458ce202da3bdc1c900e61ce43bd524386620dca8b7c5470e1909f613e916ea48316cc320523f8b72180291ec6530c8148ee1ff8072a4733a742f38eaaa46f028404f8316a46b00bc1b852098e864822906c10d0e3e0512902c74b0cd31fd433451d5865a0e7a8bfc087244e02228a2c43f225f0cb41cc48bb8cb20942425c7b30e19212632387c8908f09f418b48458cae1c52420d1770ba520fe38687b3063d0cc619983310d810b9613e831885bf045c37082de85bb0b7435c82e49073017c45d44c7898e1322418c2652419208621791d481df034c077410b831e042a40cc18f2409205e1e2917e80b7011c02d451f8dfa147a2e8c6c50ba1174e36285d2828701840a1407580be01d20a2c0610289051e0308146870301341c043df80ca0f7a1bfc04d06fd0e160268384870701341c141fd809607f2087c049021d0436024810c87bb01941ee407380be01ca23ec6c708f91206363848088ff1b1c23f447b8d8e11ea1f0c06507c11b9e36186e685e31bfc17845238dfa148a290c6fd0a41205637e914485eb1bfc17a42f38dfe0bca375c6c30dd511e6363847890130bf489745d58d8a17522e6c6c50b99173e36285ce8fcb20c43f2479b90621e6a3b0c8310ec1200641888088f93210441f47b590821f223c8c8410f21)) (q (ReplayFast.packedGroup 6 0x4db423e48c3815e02ac02788c2912b02ac04e886903b202bc02788951187160479b44ab8956013c05580af0b023532255d3d70156027443481d910a61344029805127b20ae408488d7118624149e6850d07aa3f4c6bb8d671ade0d0489085e7057a0afc25593cf1ad94f66055809d03b202bc9ec85811ae94f66434889585c622529ebc0ab096a02bc2c08fd6a7ab014c0278d4f075a351280ac053009e0f1c1d78f79024a40529b2c0531aee0eb46b7511d80a618641bd8deca023193c9b2489785c6225a490c0af01561602451c64726b512ae45188fb1242242c2a08455021212aa7ebc0531eea44741e38dea9eeb0ebc1d68e009ec3198c38a48539ec23dd44298051213e08648944f7590a63d846fe4f4d80a6013c1d78f75024a404242bc45508f1214e7a68857042a12d41e280531fae4f5409483d710a50b8e36d82e905c54f56055809d03b202b40278f371e5e44848d9829c9faf1634098885a90af12d4055809d00a6013c0ec88571a8a34dc1d583d71179215e25a80ab013a076442b885b0b1a3d846ba4857815602740ec8053024e215c6ba4f4d896a02ac04e805303b23d3442bd12107ae215a7a6c051009e36747a68fd70252163442d4f85851a0c8a7aec05300a20eac1e28d9691a7083c1088db690af215c46d88f911a512d67c29121096a3d7242bc85b11b6214c47c84e710ad3d7605780ab00a6013c2c08f5d0afd4f3e1728602a7973d046c481251f954f0e69f81231a51236e9e188db120a13d446b48db89be138c46d53c390b6214c26d885891f3014c027845d0995234e46984ef09d6236a469c8f909ea234a890c0af01561b642c04f85896a44840278f7d00a63e1425091169f0b013c25a8053099a24147c288c310b23f4e055809d038607646ba4f85809e12d402984cd120a230c7c288590156027402781c303b23cda7c2c04f096a014c26688c3120a02ac04e81d910b2070c094901e9ec302bc0558053009e16042bf86d91ebb11942654d419b8a049c6a044b590d23d8425a8f849d7b047c6a048cd919a04940958ebc919b3b8c0908f308eb307f43ac810e90ff456443f44b5815e02ac2bf85810a0212d49e98f5d0de2233446fc5511089233602980510046004c1b793c32796406c80790091fa64f3c2f388d311be4ee446653cb80a6013c09293cb11794f0e0298d711bf6379c6ee83a711793e167b0886927a637e47c2812527853e16029804f1f0a3ddc79b83b511794f4e055809d03b13d8643480af0156027428385811ec24f540ec93d2a7ab0ba405580af0b024f640568319112a4f540278d4d057a37529ead3d9009e4f6c10c8f84a7a7013c6ba93db1e6d3d8643480ab015e141c2c093d327aa4f5c05580af0b02013c4518f6112154f6e055809d024a07649e153d981560274028804f1b3a3d3409281d91fad4f5e0298051224e445c2f3909aa7ab014c02886d7247d4f4e05680ab00a2013c18b82dc912b227c0e18894917b236c42981c311794f4615e90049d8704940958ec2a79f40241e0901aa79b24140e188c2a7973dcc9e4c3b51efd4f1e10c9090a78b359c10b8d689fa308641108fd0a78701447eb8d750432408a9e0c5530e2946467818d2904323bd2460c85711f2070c46044ab8956464423c53bfa05608646c353bd81fe0ada81bc215042240da171c051009e0a941714f5d809e3d746e181251fe94eee1088dfaa773014c02893b78b621802821c0531b82084482153b58fc61fe2399c7330f7e0ebc1bf800500b54ece31b86390bf54ec68d4831ea75f1aec35f81f0a75b45e41cc53ab887e0e629d4cfe9042a3f629d3c0b3014607629d2c679274716e42fd53a188224e7e19783f08a4f149c8e4539da38608120a3c51d028d0cf619e86c0a737027404d832f008600c234fc48d07ad1a6e34d870f0d3d4e6615c82bd06363742906c55107c615d20cac19501aa057408f920ca72f070c9cad2a50dd54a1e0c4928701b247229c9c1cd27114e460288207004e02da9c7c82d100e17323f4c7e902d94e3622e938b8dc21b029c3c64d270d1e76286879ca71315642d25387868a18842e644758d5e11d42e9537f86024dfa9c2c7130312061c01f808aa7070fac21053818b62175a9bfc65100e220943e5840aa6fb1b84262537b8e221c3c1f2841ea6f30aa407c82b484a71994042825286a30d441b18030a42f005c90b53778c9e0bf40fa828504914dd6020808ea49701b4035924aa6e709fc3475371901e1e34111481d900220729b7c6c309e61514744536d8fae1f8c255536b8152029c036806b0d6a1b5c9a853698a9203b499b5367a6ae17629b2c1f50ba9454e224868c9c5b16b436291529c534d9471683f51c514d961fc83fb1ee14d8e36b86f49ec304247b04927924e158c48f5361804e08129afc0a9014a01b403486b70b0214d29aec6bf05654d6e8e885908def141437b53418aae4d029acc06d00ce195c20f53578d7a0ac29aac7df08f14d4e2af841ea6a3190432186530cf94d3e036806b24814d3632d8ecf8b621762706cee31d9e057c70653418cba4d029a5c06700d6095275ac06700d6198c12a4e599ca639641778eb4a693019c035824ea68f142424853458cb21c528ebc06700d2157407f818a8feb1b748eb474b8aaa13f4961466b8cd61fd43a553439db6057c70252918c46) (ReplayFast.packedGroup 6 0x12ae1d783a91e3a0afe44f83a10046004c76182bf06de123425583af0c0512ae1d0802300260dbc24684aa912b123415a42bf90be227c15f85610742008c0098f5d091a3c7c1b985d9091a3b0444a86f10a293d767618f5d0c0634c27aecec3075e0eb469a4ec39d86217c44f848d0026008c1d083731e3e0afc2b0836f112a1bc428a8ec10bb13d3639486ea9d83014c02786bb0d6a133a44bc7150de2146242fc05110be370c760907e90bf217c1d7889690bf014c86c805310be3702789c6bf0d72133a778c6cd234134be1d790de921f0f1486c489f80a6227c19483b11bd9227e029885907623d3444f48a7894a243c313891090b30ecc42c489f80a60ec46ff4859875e0ed489142bf874202b415f88a710b23d746978f13075e0ea41d98ef11ee2442c2d4889f22c13bc6778910a9ee33d74789885907660ebc0289099042a42fa789c8591e263d727b6c21120b13c4e02983289a5f1c6c6978f6d00a63c4c85d83c521793db638d83af07663c4c85f4d2f80a234bc1d783b3042a4262697c2151a5d3d7642c88a7057e014c1d88ded074202b40288f5d1b3637dc1d18ddf1de236247b885a90e2a1d548b08f6c9ee301446cd871b1e263db61078db69ebb014c1d88f4d875637ea778c0230026123c72dc55706dd23e632f8714912b12347ae485990b2229c15f83a10046004c72d8ef11bf20e8c6f0848d06de3c7c47c871b112a3c4e056809d05393bc615f88a710b2396c77883a10b2a165c78983a31e993d7678f88f89e9b1c546f18f1f891a3c5a789ce5b10b20afc4538ef11bf5345e6f883fb1a2d3bc61d0802300260eb41d38ddd1bf212341b78f170b2e23e272dc859114e0afc1d080530046004c6f38deb0b2e396c1dc8f131bb1396e42c80531bd9341629d933a90cb083c6d94859914e014c027885907760ea488b8f730b32396c807485f80a601441d7904320f9216615f88a71de2165c2ca8d0509a23c7c27e850b091a216438a886500a6217c87f83b5221d217e32286cd075e0f1c372882d1056201c3f193170b9a195442f4f1f8742014c02887151e2e3c741d7908d0422414a78ec051211e084482a4f178046004c1b9866106dd3c567fa83af1fe13c4e246837306de198447c4ef180a6014477890950422416a778c3af1de13be6011801306e648c41b74ef180a2426c10890609a0b0e84029804f0046007c0098d05091a0dcc1b781030cc245642cf85971de204947bb83af1ef93bc680c83af20253416029804f1de20ebc8818f6d0b323412778d10d1ee2166409290089d83084482248a7914e248a697c05300a2424c7ae909086530ca41e283c722350ca688a83c922310afe76082bf00a634bc45383289d830afc0298d2f1e260f140298d2f009e3b0478b8f150b32396c7734ec380a634bc0288ef904223bc215fc4ab114e0afc194c05910b50afe25583b3075e013c78f8f1d0b323ba4761886883c707940f186b2857717a413387470f7a0e14007832b0652478415f82bb0dca1acc41544ab895634c247ac7290dc9229e2c2819511ea34c42c288f5032a014c4538de692430e9c6ee48a791ea229a47ec6bb0d6a132a47cc01f0026456408148a7832a0b8c05680ab00a2013c6cc8d49124237dc27984e709b623f448888f90dc24e644534921832a0e8417192071bba0e9c6fd48f5832a0e841718051124223d49038f4d1ef20ea4108908e9ef3014c028821121213d360ca8f4d0752014c82c4f4d924223d41d082e3240e065482a4f378b5a173247ac8f507660654028905f0422426247ac2e311ea065402991149df70ea48874e5b824a21a2301c3b51e4117fe30186b50bfd24860ca80511df6084477948c191823e440b18e5a918305940ae8e42832b23041dd83c5032a0e841718053009e21a449093d31e9a481c7b68d05824a401a490c86911820f1c0ca8053009e24840908f789243065446083c700a63c62482c3eb0c75230617188c111eb13cc27a886491af14a42bf48c180a60654055809d1182230e0ec8d6e91830e841718053032a37a428c804f1a8a111c6f683b91bb2481c697811f10ca2154310836510bd22f63328085084506562228447075a0ebc17183a1075637fc1d18de3240e34d47eb892109364f5405780ab013a07642bf9365023e065244fc7150eab008c009865d0cb60dc20cac3ad075e0b8c1d083ab1bfe0e8c6f192071a6a4f547eb80ab013a06540ec9364832b063c28d80d1032a04346b187550a521f146fa832707b9226e2a78714912b01446ce8d8b041e36e2429c4b51a4633fc0af8d20896b12d468281631aa112d60b2815d1a050b8e42984b510d20b8c283850111c602ac04e81d9202a4d949ea811f0956225444bc0531b820eb46e44895803e004c08180ad013a014c02880230de222546f68d9f1b1a0e8c1078de31b760dbc928829c912b014c02883ad1b06084c6cb44ab80a634d41d68d2e85c721a442993d7112a22f408482e30a1a225a171c89510d222f408484ab0242049442984d100a614441ea8341113e2304171889a9183115423e87d90ff6230244fc2e3113d23062a08590917b12ac4348895024204949eb885309a2014c46b89050a1a0f5447a83410a8216448d28480912b12ac9eb80ab013a21a40ec885309a2014c44a88c3117a04ac28683d511820d049e686d508aa))) (q (q (ReplayFast.packedGroup 6 0x4b8a83ec26b0539418641686e4a0bf06ec4c24875802221d20b5c1bf02d5417627384d31321416e26e89aaa0b3137474450538ab24a1a822c54b26fd08c627b9396832f065c11840218c120082399c0c30e653f467e893a890c70bec4314921876a2482821c53b2679051e0cc8146a02b15449c150138c124c32807c0bf2475402622a9334a00f19743504821809a2082077c12b01dd3f5e2aa93469b0707a46c1484d835a213205dc037017522f62af88bc9fa7155c9ac4f958db24d7a7c8c60723550b960d982e49efb150497d4f7981be49f27bbc65b2539042e024810a9eeb1c648b24f738d86456a7b8c6552579149e0d685268def1c6437b4f6d84e64542475c5390a8623aa7aec4411e3f09dc05b4f17887a12cc7964ef98896163a761c6fd12393b0639491409cb714242d04def905e1b9a6f5c4ff092136ce30681f50c9e4bf26d6c26d04151e2640387889b070b2c1044d138c8e1732634c6bd0c0128562d986550bb126b6348872f0dd525362208911836615fa485ca1505ee0bec514490985ee0bec515477d8efa4c6c7ca48fb8aaa124a474c9ad0a7e253246dc0cf0b45189e37086df0735184630e86110c4e32e246bc3af04b5216636f85b10bf50ec6314861318250ca619483b0902f0ca46fd88171bfd0ca642c8328918718ac3148c0c914f30541a28c4c913f181c30e861b1825183e606860f18110c5625f83148a4f039c293489788be14ba43fc1ad25e1218e29f91ba90bf1b04198885b8b7a00c242ac0e70a564722426c43911ad1dee32b85bf07d218ea3aac2950cbe0a7220bc0cf03a2076414a829d05c7156415fc71b11f10aee06b82cd02290986020808683c3136426f84e518d1013e32685cc80431b2c2d6938f0dcd0046027801100424f546a4419585d602be15282b480430084008804f075e4f22008c021015e0ea41d783b50022443a083c55b092d02be01080111e3d011635c82b48077114c23c40238a76115c23c40118022227c42f8021057e00ec43481210742008c0578dfb01d6041c02287551ae24f4c3a58599114e37e2083c10727a635c2022c1210742008c24487148047008c009837306de3c5c0ca80450b624ee476186ef0a2906563788519020f167c6b8404580a237ec02288fb01da21fa057c6ef0a16140417184a5015e24243128dfa815f01449dc890b1bf601162f38d988077230c15f401187420afc057811f032a216c083801110aa112443187552581004615f80af023e0654063818f00420eb41d783f303c234742088df5002200ec6c6401180420c9c1d783ad00a2367c15f811f109a109c06880451b1a077400887c707bd078601b877a815f02bc01083ad075e227c15d82611a3a105c0f04261913e0e8401083ad075e008c00983711a3a0274009808b0cc60782057c021075e227c15f885f01d6225c05782610e964d942cc88db075a0ebc6fa8f7507f2129447448db80de195c8b545699b3e36ec1078d8c85770ebc9b240af804202bc130c3af27a64d92057c2bf0042217c44f8897017e017c1d68427075e134407580af00a2011401185850e96142c9b28d9f199a333c2cc8f75033a129448882bb1c06344c1f8851b0c6e15a46d687f304c2026244bc3a1075e3c5c011806f11b6004c1b7840d112e4d94689c59f2629225e1d0889691b70e8478b802300260dbc055809d11b645ac2af81d326c9236e011801306de3c5c20f48658e4a1baa3fbd1d10b251df60b2815d1c911d76191859309571ffc3d844458d6e1afc173426785120bf4191425b9d820eec1e0911883c348849e941958b0a0652010c02100a601440f08f6d2121078601083c700a601440f09096845b154420f41e180420f1c02981c984224172010c053057e00840f08de904b635bc1168de70b0a014c0278d45031e034408f810d0eae1df43ae87f70156027400f8013018e07240ad816502ba344c6ad8089010e054c94186650a361c542cb8deb085215a2116c053009e351415f802104b635bc0c780d1023e04343ab877d1bce031c0ca81c902b605941168d12832b162c0ca422d80a608b41338da4845b031c029804f1a8a063c068811f021a1d5c3be80511b2e02ac00f806304c208b422281c902a205746ad4267813a004c043805100a6365c12588651b0502ee0b280bb00e5096e9e9805303c237a477c825b122218b46f6425b80a607846f4859f04b615641d084fd11b5096e055809d03a1078602988171bcd00860298de70042205c6f441078046004c2aa8e5a8043014c6f384ab057e013c6a283a10046004c4348109023e041c6b7859d0b3e16646f587150042199433183711eb90086214805100a6365c056809d1ee2008412d82671b6649cc6f740219ee601440298d97015a011401087470f02078411b8da49ee7014c03180651b4a18c46f24f71815a02740298013017e03246898db30116197414d41e183c2098488e81fc9df3167c2ce83a10a16236e77c8f5c8ef705943bd48c3823e21a2255c2bf0936014c0278d45074202ac04e88db1bd2145c1718de71186047c2c5885a857f0afc2558f5d80a63c7c6ec8de7077237b278fc9211bc60e8c6fd4f1d8772379a761c05300a21b743004921875a2482255c05300a212ac76183bb21223b0c1dd84ab00a63db2761c4ab057e014c760d0ff078e4412301c8330dd5) (ReplayFast.packedGroup 6 0x1384a6984ed09f226aaa69c4e117ea13c44c844e189ae13845fa452188ae14ec29054cf8dba17f24cdd4cf29a6266aa68d4d129a6267426a89c4a9a713bc26c8bf8a9a32fd462f84e31371533e62e89b709c62fca4cdc99b09aa270aa66c4cb24c61312a65cb8915ea04244be54c9865a0e6aa63c60b1985531636f85fca9871b1491d45218a4220f2a3fd47f0491530617582b0a97f1b5ca5ec7190a1e1bcaa5dc7190a1e16a2a5cc0a30b0552de2ae8492990327242728c80a9671374a5946e998e2328437489d6a96b13a427b89b0a96713dc4de54b189ba315a82cc6c320b152be36e86c110b716ec42d54ad8cba0d6420c54aba81a00c2a54c4e513a1529e27889d086a70d4c24b485f8dba217a301c6030b9d52960848f30a94713fc96146e9a3fe1ba2a50c39107a1527e14382288e831d0422747258c360a24392549da57a008a301c80b0c0526ee27884d71375526e3f1882aa9330bac15954978daa3212a4ac349068e2f7aa49c2e90561524664e853b18d5523e2a0853918c51ff640087fca91b1404961548b8abe5202a44c3471851472e38b86db239520ee29c84df107644c2a43c6d90a0e46ca3fbc44b0fed521628386f8a9070bf4a2254818cba0ddaa3fc795101d208e41186908f131e241145473a8e60c7240ec81d0d2117b60fd85eca8fb03fc0c6547b805e11baa3cc109026d0f3640687c3079951de936839ea8b31324265843d0afd515e2248404a2b704ec8ad4beb84f64e724c7d45717d6137c4c74bf7a8b22fdc26c8994a8eb028c2c054738e4e1ebaa38c629051a26b2a37c0e3023151b61468a9c8fcb1f94898438988ce0e2419f435b8cc20d6c2ef546b85fa070c9ecd3d90e1951a617486f88cb7196c2ec5467850e1a3aa32c4670d81518e2258629050e26b2a30d1ff08f5517e1ed8418a8bb0ba48db4521a32e1482a2dc1c326b5516626a84ef1375515e26d84f51355515607d82b4a887510ca29c0410315463622d856323195146146868ea3030a24347436386c6176a47ac6cd11ea4602a23c6dd288d513e13d8204a89b0e441eb544b87224cf293ec6cd24f9512632d85dea88f0e44300544583860c8a40ac4571029510e0c3818b0196022aa20c019005e0dbaa1fcbdb0a862fbaa1ec4e909da13c44ca543b98d613cc5fa543998d650de27b89b89e9b3d3423e5433a8662eaaa1ac285063950ce2798b8687c70f8c20c5431887216028adc53b22b550be36786cb166d3a263618e88a85b145c248542b81fe1574a14c497284f1afc15a542584d6033414c542389ee137427989909fff3ffc27284f917ed3ffe4ca84e11375161e2c390f50b1a400a2c3c5890b0e3ffaa10d00121e6162c87c527180d249c2a0fc1d9031150760c3818b0196076294fc837253d2c7636686cf1639506e35b84830de5506622e85010921505e30085fd087e0e5a941c6612505505609d8522a7db1bf49f6530d8f921eac19147ed88ba4c323f2c7e50fd9504e01f808682d715140b554118c9e0082a07c56316454c36280930ca81b1b7c2de86c0a81700fc06680869937502c64d853f14ed502e29c854514d9501635d86b7280950261b38422a80f501c29c85431875501e621853d193950161008604a5371b0c94d54038a9e117c24892d9065e50060218370a7ff01c494953fd8dba1b02620cc4114ae150c53b4c418a9615146204c3d987a150c2a28a52987b30f42a58a70a7f74fec621854b14f14fee2a1854514b14fe6631853d18511c9639286e6a7ef193c3e45355a6aa20329fac53b0a8e30ca9f9c64d06924c7a9f8c53b0a8e30ea9f7c8010f594fb622b931ea7d70d2496a53e983ee18029f3c1f5229d4f965468ad5021225aa9f1c5570b414f8613f86670d354db69b6880ca7bf151c41253dd86f6185427091a11066204c2f547b98b5a1b2c3dc53db8c1a07ec81852b78bbe17641b492b6a3fb47f435053d98f6647b29ebc46526f94f56067925905294c7e363931e82e301bc0b853d38fc21d9409c53cf82121f843b28132a79b1b741c884c4a79306e48f653b98a1e46ca9a3c6cb268d0cf619d833ca7531c5c34b539989ae13a46404a5f84fe1a82528c45308f5091e8a58246949f29449cc8a4f0a86297a9ccc5450a96307a528c5470a8215245285397972e152c5145383837e20fa9bfc27f04a14db63ef8480a6cb1b345de535f86060c729acc06f04ad4d1e30486e6a5bf19340104cada5be1202644ccad09a6322299ec6dd0bf54cee8bb85ce9c9b017c0308e4d1c8647ac030805f126a4c642f48e36a66b06fc0dc89c8a0bf417c51848e3860a4242008c01111c541663669058895712ac191523b8c8e48ea98dc02b23914c5e2338030a3f747ec8d053158d9e1b9a954c55f105a1f64954530d8db2131297dc47f257b1f7c4065155a2aa4a3a943c037107107be0f785d8a5070d6c9c0527d89ae3a22939c61b0d1d48ee30d92318f92481e41686eaa3d716c48c251d1837e05c28ddd2b902e146ae22687f6a3331b6428384c4a30b1b5c2fd505d89d6417240bc4690d810ca61948816a2b7115c947919908f1454623481112599448696a882ca23b0324904511ba3d61b9a88bc71b0b49440e05881d8a1bf461437550bd868e460285dc50f0b41426e1ae8422a12b06fc848d2a52279423e0d080b6a11b191c386507f851a)) (q (ReplayFast.packedGroup 6 0x36daadbcd89024e34e216ac20b040e0b548e155b5887214a49cf4f199e420ebc78c55b388724e7aad8c64b0c8e2adaad7c1512b53005cad455ad85460bcaac0c1ad02a155660d8811a9a535604aac8d28ab57018c0308e38a7cb4f940388b171352042461855a9805a0dc2ad3c65929e529ce5398955038628caa10c7190b51161e2c3942084e7079c1398204ab4b082c058811aa83b5074a9ac1a3030d037e06f9534930310dc19a839e929f26040e181bf129d26064c081bb1455568ead18bcb131606ec51c55a3ab4629e40dc89d0ab47070c0df895884e309c4905915eab4310d4215858eaaff1954abf559f8e1e0942acec6090bdd566e1f5928aab33035c08c559784f6082aacac1af0235564e27885491d114b6e2b192daab231ca477854df8e32537aa42c6d92909563e2aa871b1cb54f4e2a480ed09014bd617492f495bb154c1bb4a5f8fc21ecc52f832295a34f4c2404acd81fe4b624afcacd12c213a44af496995a22b742758968959b13dc2788accab1b156c211558b8b7217f2ac4d1390921561e1f7852cab0b11a4265558385f61f22949c2a30a8a0bec94983050ede477c17952318d86152c17f9230a8ef197433282968e6f470c104437f9b060e7ca3b802f05aa0822078c42d064e0dfa019c03301e102ee05d87370215560609581251d7555fe2d9863c912f153c44b4f41824a3d02abec307063955ee3319380aaf3150c3e4557787b618ea77cc5431df155d60a091f6aae70a8c1615177a2ee013a8dec4f323c646f2397c72f0dcd55c6090811f1aed55be2a4929aa64b4c94372556d85460c1416155678cbe1a5412b55438bee54320b5c2ff02d542ee2ab90baa9bf1b64ab354bb8ca6550a2d3c0850b4d52b62ab94baa61f156ca5652eb8e2e401a80ac657202934ae2a68d2a9147154ca6f47338cc616da20ec54f25d5106e017930e85931b14451400f883a1c4c20d4003824a1ccc1d7917b1032003c00182c8a7ef1b149fb531d8d8a4c72ab5c53d0e4155a60dc919aaacf14143795565851a4572ab1c04306dd4a9695286e6a33714fc22b80ed08f6466c431556184e24c4aaafc1bf0a8a1642302c63d1eda1812a0fc06900ce507aaaec06700da1082a95c4cb2a561322a8dd50f2a3553a6034806701360294a74555b860a0c722bac5530ae94fb629d93ecaab304ac08f8d3e8beb17d4360555788ae11faa1fc1b3062d15d6a7585330aea06b405b4bdfa87e15042a38bdeaaab1b7c30050598a8641622dbc5b70bb1554e0509102aaa306848e45529aa522f62747d07b042236f2201c4031d1d553e233833ea8cb1b84a32554da0ce37fc10890a0a63706340c480f52635552e1529306aa9313dc60f4ebd8ce609ac34e4d2b8ada4bca466c8cd1ad63af4695554786f63252aa2c6fd0dfe2dc2aa1c66f0c79550679a869a902f1b7440b531b80d200c2852d31b046d22264288059111140ce7338e7ba14a39ec1209032a83f026c052941ea187540c63585471885352e0368d4a9d5f41947578241218554fe2a08592aa7b026c0538294aa77033c0ec55398bfe533c8ba54df829a537a9c5c46527153cd605a8f3484d709ac138863caa6f09ac11b55358352045aa99c2850451474e05891d2a01f0bdc54d4f3581460a5201cc039201d3b1602c8dde9a970cbc0184d339a963bac69981251d890436068810c9a9754c46a5812b1e6954c608f81211ae554be19d83f0a86b0bf4a1a54b9813e52e2a96c279040d50c6a188532aa5710f41cc552997060c1459d55278d8648c216fc2a527150b7616f82dcaa4b157c1f484189e2b3c546b55523829614ba82ed05d1e11548617c82fd1691508e36f950f0d8140de19695129b5f36bc6bf903720513ffea118ffea15b42dc826823b21595246a479490aa3f038c360551d875a0f1c6e0551b8dc2205aa8cc6410ce608daa8bc5d90d7a16d42db82b52a2b03d40185513854e0aa4018550f8556543a25ec4bd09621b02a88c46529d5540656f8ad70ac62b526d7d5011b5d543e1568030a0ef42e46eb8215211536e66dc9077044236726dcc217043236e2a86c27b040d542e0e195098a865422a76d4ed283954262238592aa0f05342995505a6f20ad41538030aa0715042a18c28aa03086c1078d9299230c1417b9090931332444c4543d8dc211a415686c0a877157489c803101ee124aa19c55925812f26a80943d287506560ca82b6976350cc5c98bb109ce2f22a19d43309da13a45c65501983631f42738cb4a0bb3d9c0908dd2931f41744c754ff938e41c62b189c49b5f41c481b8daea9ef010ca7b836ea9fb0ab415a54fb810a4d4aa7ccb1b16c644d45d954f7854a0cc2966c113259953d617b82f4a9e7156496e54f181b6037436054ef834e1602a76c1a7030d169e2af85a687630ec46088617182d53ae2a9852ca9d307640c254e78b66539632c85d8a9c7522c1bb855307e1538659c83051701414e0e680b700f2414aa6fc46d0a5d537636686cb191d536e04282549713271c2778bfe89ab536c5c484ef09aa2602a6dcba9170e138c4bf53f9a7e24fe24c4c9891761324664884d7192213c44c04b8992fa13645c454d9887a0f5aa6bc4e5136932465d484e512fd277e63c89df09b232424c4cbbb09b22622a6acad309e225aa4d5c9ab09da534e278899c93572fd427c89b889c3) (q (ReplayFast.packedGroup 6 0x35409f80b9085f0a94a494381a6863b22193ce4f1f0e058c76d431180ce01a40c280a5013607642ac927081e3009400a810301e1051e05480a52666142c280857a81e3029404d81d100ce01a443b80a7014a0c44991887310e221bc42783051e92048477b40b9814e029400e80a901363d7c05c8147064e03c491f893681e3051c9999323014e029418c801d0152026c7af806d004a005403485e10c3203c429987110a9a154c2c081d7244a226445887bb02063962078c6bb070102e600e806d004e01a405c85350d7644fc1c040b9803a0294054809b014e3d7c10c8893063201b4035806901723e5c836906b0a3a22d44628305113902e600e80a50152026c0538f5f0432224c991806906321d4c023806d00ce01743a28f9d1f3638dc7948f99085e0ed405c84a504c61c8c0784745a646029c05283190442086400e80a901363d7c0368745210a3d2484190730a3a12941da829d11b2521c4814893814e029418c806b00d241bc84487451f3d220610c8221043e409a0e3c54505f61bfc0df930c827f01ac9a7892b0c1a187c49994bb127104f609e813f038d03569a780d490ef4cc4703815d10c3058c72848219182384a3f6c06700d61ef644987bd1a0e08ec68547bd847a08fc6be47bb9102186443b478f80ce01ac81947678d7231a2216c06700d63824702823b1c150c9e03680690d6e3e542a6853286371d5434b40d58636035419389291266472c30f8930870736541098d80864f1834497431b81aa218419380a7004e0834052806b00d2363c6a9831b0e8a36521c0c0a9014e01b40359350864f179c49b40d581aa0c9605380a5062d077e22e84fd0995074e246837281ab1784430806d00ce0174035806912822284991890d03a61d4c06a8d011a7a35346a3826308620c9c6a4804d017e1e3a0e9c8a1264624340548029014a01b4033801500d601a40a3933303be074c6848da7064a48742c087110aa248941ba88e11b510c96035806d1b4e019c6848029002a52fc1b983251b45074e0a393330bc201b40338029002a01a413182ef1a0635740e994bf06e63564192c00f124223420e9c06900da3574193842d028e013405480a50136017490e85810aa6126c0e983851abe35443e0874c83bf051c99980a900520294036801500d20c9490e85810e221544912837503bd0c969998029002a52fc1b981df924222c20a3c0a9014a15fca6f858281ab2284991890d0bc2019c035806901aa346c6b08dab05de098c0a387bb23b6077c6c5414780da37cc193842d07020eb46fc40d58bc201b4014801500d601a421884a501aa35746d382ef04c6051c1c28383064a0e846ed83730fda24520a3c06d00d6369c0338d150f76476c0ef8d8481ab1784033806910421eec3b388a50f7a340c17780d5028d229641087bf0fe61294218819b00d601a49018d548f7b178441087bd0862066c026805d00d2098c4528747017e357a486c5e100da01a46e78d57121a350c4528dd4921b01b46e780671a1e1b5c0148015121a52fc8c583731242372c00788d187f62342486c06d1b9e019c68780a90052029400a8069243a15fc2c087110aa24ccc91283751ba2238649083f911a12296252851d07c1228636b80a9014e01b403582e90dea1c3c38b924d26ae4612449cd091af609046d0486190c2250436b88930dea1c3c925489385d2029c01382051b2e01a46ad806b1b4a02940128115062235146e682ef1125218643088e10c1a22940538027040e365c0fd82e911412386306892a914b01ac03680a9014e4dac37a870f0e2e4caa430c93310c224a431283d711c1218649480a5004a189430f88e11262521c08b890d10c237046a281090dde4bd445252b78cc24adaafac6b90561175e33085d6abe7197c1bb5581805a11ac94595810a5928a65d58545145157c65378545193957be12a95ed819a0222af5c5a12bd31c4c34b52738c8e49caaf3c56d0b41579613994ceabc716b47c755e1819e095a616c6470c9230b2952c6cf2549577e27484f113995586ab08696937b13c44de54ffa9fe2742aeec6df05cd576e32c85b90c7917b636985ecabb3565c6d68698a6ff0bdc1829135063a08ac9bf55d7851a575618295d38dfe0bdc8ae55d180860652ae7c27903d308140f482b090ff4a2c43f852cab9b4b548305235803248d2ae5c03f011d572617e831cab8f0a9c15855c58cc63b3aab9c0eb0329546ea8d8030aac31104ab0507988be4aea40ec81d0ba940c60fd95728ad315a48188215042240fa818d031043641e20e5c58b0395570e22f959aa30f1b342b19186ab131574ac450c999864322adec74b0aaa13f4addc043092152ee2dc94ba991b3234add95bc8bbf19842ef55c18aba125a6f5c45d1bd556fe3379288991b0594ade4c7582ca057471b49db991a276c26c8c749dd708fc1fd8aca8e9b0644063874c9dcf1b4c0fd956c9dbb44d4182872c9db3156c24c4ed3868a013a765c6c70a921f22709ced31c25381e7658e069c33386476c815f1dd53b4e773815f1da53b2e765815f1db956f672b815d1c7956ee0b18f8c998756e4661472f8e5e1a42adcc6170c4618a465b4cc3998632f43098cb89987183430f8cc2a6c3189465e4f5fa6c202da6a0cd41026204947af55b7ab6e04c40928f56ab6f56e469f4f41ab6e04c47a055b9824e) (ReplayFast.packedGroup 6 0x15a62b48219042635fa2b4d029043e364a261cdad04e652ea255cfd1278a35da253c2e507c33f1410c8d6486ef3ce49e88fd885cb087c1098d6684fb15fc99380b6828f46440a38d35042a3bf20a3c7ed042e349a09fc569028e220409f8569028e22046be425b840e0b9a116c22d14b613bc51f422d89c6136451e420d96362d8c1828bb283c72dac59183051779051e2b4821d043e084c6c8413f842e35e2026c6531d790046329871700221bcc0268715113615548b9404d8e2e194c38a91fd0d2e19bc00886fb0de61adc16a86d90db60134261867105ca051c2a694f30b0606b45ca8c1516122d3c5268bff060a050409f8fb2828f1c5c329871500221bcc36d804d0d4209fc8b98add0aa2059c50a814703bb2e5417f82f71421051e0a387ab16122e54aad8b4e82cf1bfc5a7414797be2fd46078be90d8e19343e440118ca622d4008410b82ce4dda008c6530e2e00442bc889b0a2102ee3268aae8023194c05d925d09a201342b085010022042c6038bf517fe2674a458a4d01da46fc8d2904282172fd40858be90692303a008c04d11ce013428080bb231215dc32987170d421a5c338827f002248440a341c9838612ac2c8414795ba051c5ca418f85fa0bfc4f54147980e2fd455e8be9169e29343638651038d02ee32988b5068213440268561017615e4280810b933a301c5fa8bff2922008c3ec87fb0b22070c5ca40bb8ca60ddc32984890aa24a741b6404d8ca61c5c34b866f09860ca4459804d09120dda026c7170ca61a5c33784c3039202ec02683ad076a0ca408586ef1b85042e38b86530d2e19bc26181c9021606cc05d804d076a0eb46e891fd116608346cc85e7057a4bd459b410b8e2e194c34b866f0986072405d804d075a0ed419488b30ce247f412d820d1b32179c085849b29be15fc28d8a1507c20db41f58df082171c5c32986970ce219bc26188c1065102ee05d87170ca61a5c33784c30392042c1da83ad1a91042e05d87170ca61a5c33784c3039223441d78d4e81771c5c32986970cde130c1948671036212dc460404d8022194c38b86970ce247f4350866f0986072419488b3028e4c4c46883af1aee01346eb827d036603348e6825b1a3a0ae41168043142a34d41b683f30175013638b86530d2e19bc26181c911a20ebc459832923fa013415e8d9f11623722026c6530e2e1a5c33784c3039223441d78dc90e2e194c35086970cde130c0e48329002219c48fe88b3028e4c4c46883af1aee063c0638ccf199a109c026827f1162367c13281dd1ac606b412d80b7019a3474116805f00861d1c69a875702150776132804d00c220c43a3837b0946129c3c081fd03ba078c3c3822891a3194c38b869723fa19bc2618329116637ec87088b1118b427410890629183160445ac59506ed22ce38b86530d2e19bc26181c91242228488783a91bf522861d783a31bc5130e98292e509861bca12dc50b0a021602116d29d06da0dcc197916b045a15fa0a3c01500524d3c0a38372839322846f6825b0652194c38b86970cde47f486e88b10392425a458c20d09060b52450c0110ca61c5c34b867123fa1a8400e93130cde0ca44588de71ade0ee46ec8377018e12242ca8525041a37946cb8425114215fc2bc894d036206b424d8dcd1a8a20c46ad48b18ca61c5c34b91fd0cde096c1e38715091208349e348a18aa228541b64525881a1494ad9420d942a228410688a5803200bc1b948a18db61bd41038d830032490a44ec1bf10c5224e22e93fc91131b0c8ae487b8f26091243cc06d00d648f23fbc5430fed21de225859290e7115426b847a803b4d3c00e487188ae03b423d486da27a465489a47c58e364be21efc7c507bd1df63be8e18909f1424962442d80ce01ac92940f18a1223ea00ed291003a250205cc65d0d2d007600a8025017202a4014801d073e009c9d69225014e01ac036870f290e19f431f401d803a21c405c809b01e202940548029072e0764033802700d210b479280a700d621e225ac711283d03c60548029017200741cb86d710e2029401280f12666140422e9459085a0452078c01d015200a405c839701e210b636b82a505d20c9417084bb22cd03c605380a5004e0814216809b10e2075c033806901e212d4442442d802a0094081801d0136029443881d7109e1eec04d80a7052a10b23f6c21904423bd2216c06700d6093c3f6888910ee10b2427c0a50136075c0358e531dbe213c43981c310f51fb60358067049e01a46908d230fda21b467f401d8dae029c04d806700d6009c00e87130e221bd41748879840a095414a889111021fb200ec0b910e20e44449806d00ce02a405280250136076428686d7014e0074014801500d6009c98d810310f21bd43878717249a46dc15986bd1ebe17f243cc899014e009c174820511260054052809b03b2019c00e80292636143426880a900da01a42c0853110f236e2078c21901e12266053809b053a1d541bb4879924e53fc48188b310f2241c4a7919b11ed224e36b80a9014e029404d806d004e01a437986f92466160438882e9053a14c41028db9124e245243bc23f047a3bba438c0b9015200a44a094df072e52fc1cf486f8a9a1c523ddc65924951d4e33291588e8b1ae435e85fa8e47192c985457b80e2102a29ac1211e0904fe7d785e71f3103561da825a8173))))) (q (q (q (ReplayFast.packedGroup 6 0x3b476088729a83350488a4f6f8c26291a458cca502822a022bbc57507da02dc2bb88b09ea30c04038854b229609227a6c6c50d8e2fc2728c3eb10fe11b40818043007e4052711cc5f09e2271262ac6410c762fde13b867c935f5584350498f931e2fdc5f789af09c63152117c063045d074e02181d291b3394446c8e22865f117c27e856d1a5649ec19784c7a502131a7a4c4cb01ae533279ec109058d3ca60848f669e3706ac18c4f11890e0ad277bc1412b590aee22e92c30922010c1b8802d06660cb426284cb0362045415d938c9deb46a41614823837e208a777c65524b91e1637f82a30f093b7e3b586bb2b353b760248047026d3b6e0d885809db3306c60384dd17f13b46916923c9d930a943604ebd9d6e04fa68cc125024e3462001c42700053ade34a86930e2923b622f83eb10fe125a459c8b326fa044447649e79d6e27a417b89e69d6f0bf417c8a0e9d1b0c0417d8a989cd7014c81b4cad8d8e32b2731c15102ae06b42964e599bba0fe46ed4e539c523dba728c06f11b23cf41208f509c9f49b41cb4e37803200ac0814e258142496270dc02b005e510495b83729c3303ec07a885a9c2f010c9214e158dfe560a709c305172903ce23b80f29c23062401f81869c1b1c8435585cc81bb037498b4e0b854a552ca554e0985f64ae443143fb9cc60fec80640cb8196381601f80889be749b41cd4de98c46303a6f2c71b25cd3736a8986c08c2b190412a843b2741183e30786111b9a188430a8cb69b9b18446e68cbc9b9f15c445849058cae24126e6c5c30c22531a6dcc02f046e09dc3bd4dab8b821daa4a6c65f129936a6a3f85ce9b4f1bfc17d8e889b4b3f2c2e4900a8d1b112c3464da38ab652021f0c65d0e36451a172cda305ca0f846c5858b277d362e81782191b150b96172821f042636742c58d989b47368c7e790690b16418a6d1cda31b4a08447ec858b214536966bb858b1c01368e9dd909c9b430c140dc92a49b27194cadf94bb0afa4eca339c673248935fea8982b48bb73b442ed4d798692013a1b3c367020d246e355914e86c716c41b1485f8cae19bc05c87110845077e35386a30a924aca082cd79193a35fc65086cb19461b3c59386cd18fe1b2435282a5138e2f043118d8f15ae0ad40758d9314de06e417f82b1020a0b4c0ef86eb106a20dc3b187b302720c8c10d827f051a180c65286450e361a620efc6cb19461b3463f86c903bd041615281052bba0c0c9ca81df89f213c45ff8c630722077a082c0eb054a247c48d81050222365c26884f118c6117497b810110bd365e37581330ec620d26c9c6cd18fe1a9c46e8c6309e23d341a48341117a30ea6c7c62303ea193c14285cf0c06203c3d9878d23da04c41144d858a0651326bfc6cb19461b3463f86c91afe07dc2d889c70bf657141c88ad717fe18b427c8059269a329414386eb23de089a6bfc6cb194616c436694cf18fd35ee86a90a905de3eb26bccd791af618a46524d7b9af21b2c65186231af535e63658ca31af219bc6524d7ba69a32826bcc6670d9e2c9c15286cd18fe1b2c65185b9271a318c3678b27054a1a9c5e089c7051a13c4375882d10661f64393868f0e0e51826b7c0591b91359ea39868e9ac315246b04d6585125722520c5491481358607692b283c307846b084f109ee315241dc563107508f611e8e8d1cd608ec7434d6183c2320c6adc1e109d631726abc563192526de65786471965269e4d389cf136e134c4e149bb835a47224d3c9a7137626ba4d3c4e920b5267e4cf89a109d2269a6a9d50d0c79350649c83bb1bd133466688cd3237523de6a088f69aa30aa407a82b4848f0c0432880710a96091a6a6c3591db1177633185dc9a93135c3e34d478cb2576c128866726e535162ae942c8f8f11541a4854708f111f68ff847c8edb0bf49fb476b87d6498239ec10105691486387841887bb1bf43638520828b1994a7d4005885202fc1fc851d028a1db43b587c70e7a0f740028072847b08f4853823f207d08f6120823d2069227e06392648c1f183c809889f182d34f633e843b0c8134861f28d1d8cae4a2268dc32d072d343e13982549a17470c1034d098e3657a2683c65904ad1fce3f9856a8bf317cc2fc86c08beb17c42fa4cff8c6a1b02666c2ab280a503202dc0c10262016a646c7d5089d31a61d192468f030bdc76e47598b7218dc2fe47478aaa125a006ce1b001a33fa0cdc43f073d003610f8e048013066c02482bd00121d1c8f08781001a07f2004c00700121d625efc68522392abe070951e942306c408b49698142028c33e495f80f206324a6c65d270924e649c8ddf075e442a49cc3a3075237da49bc4f909e626ba499c93313ad24c63278930926729f46388b7b23363282498c64d159524ae27884f718c924a66468e0c924f088410d9066921b2f4c5be8305166d241e5998bd1060a2dea25cc4b9095e1b02481caad151a0c1454d476992e21da44c548f79fee35ac0948f3091cf16b4ace48e1825204bc0988eb691b3236411f823b1c49236670f823d1e7d23464af89689183543c96548b5822622ce37084c89163154ca91489b8abe1062440ce111e211f463e88f1b07f6385a3e8c3ff07ea3852228c43f2a8617dc017839e87bf11441ef87d09063098c90447eda63209523c3c6d70ce319bcac545698ad2411c84082111b91) (ReplayFast.packedGroup 6 0x35a479781291fcd004e056809d00a2004c055c295027d014e8c5850b0d6e23ea009c0ad245602ac20b801300a2007e2538fcf1aee08447ec4013918e21a40e1892303724c2c32f801f00261f14a19810310ea014c2878194a4574c2c32f922b25f14c2e056809d00a24c2614e813ea5f321a446380ab013a014449181d9038612aa97ac51b07e14bce331926ea12306e484852ef9a6e048c69152c981fe38d2962c6fd2ad543b68768f68a44702143328256a06b193481a508f89ae56442a4908ea2ef19342d69176a3070bdc80e405380a60f5a8a9c0ff26ba570272dc5551cb544b62aa85a09c2b14fc70a50c7920a1aec95d508f89ae215a77dc21b1b3532e68768f66982716b430385cc909f15544274beb8086514a4fcc2f905f627e246bc8d71972189460948d78c32183460648a1914237ec77d91188e8b1af435c86bf0c022fac3a248a191ae22846f649fd950a0c044fe503186be1434379870f0e224bba774d5d903f6367a72fc60d225938d62ae84988e571ad435b850d23051a2e3249152870316dc1044165860a40c4395924c82c705941c0415f8d16058c0af8ee88d1700340ae8e5e8d031a0434590c6982f155c911432780d2423a0b2c32702ca057471a48c3982e188c461862d1815305e9629361182d4b1630f88c286df0dcc1b786611d9d391602f80651c89209e4138aeaa58752e42d150178dc2132c47e86bf134d0fee1fd901695d30a141468ae8a5731b143638c6ea34b1b348d252b38dc60782953c65f24554a7e89c8496a53b324c1468bbc934f5194a8d41e183c2269a876d29d094a127c876529da1de128487c43dd85f60f727bdc6c108d711b4235803086770cecaa540e98d7603a2729c4cd08ca15fa714ce291ca638ac1ff8f7aa53719940ed52958a9a1c64af352918b52069c2d0527d8dfe2e0a93bd2771b761a146fd52778d021a0c6da51e78cb2170411a863c8a6b14d46de4f5d89ae535a634c6c323cd1ce6634873924ed31160358f5c97c72f8c6118347188949c64608a22a4cb158c5fc525d8a96151c51e460f8c1e438a5efc42b17bd44968928683217d496663e84eb196915be2a6856f0a6139fe031805f1cfd466e38d85570d42107c066826082d705ac2a292b89b530bf4327828503ea36a27b2c54706924db46bc449d893a127c7b24ae38d721af42fe4261883e098420c4ac9959231243288ae29593193c3268ac89c5b19347164f9784360c8a77ac64910793b7630585ad1da5218e1f58d1c83e308d42e081f090633bd418f4803837613ac8cd479f8d8a191c70a4773860a497c7734589a03a4ca477343dd88ae050437f83dd2566162470447618c8e3e5a1fbc3050f3e4072179c66f0171030e0dd84f70dfe1b0c0a088631c121dcc3b78777105e1d848cb91df100646843758edd027246fc2c986a70d521a1c1e380c30ace159429182f305ea01941fb8830a4a7543c01885c127191c86310864d0e41493636586170dcd109605f8424916b10ec1f845738ae622d275fcd2d02523afa68fc1271a3d491e324864718954916103931904da093a7f2c2330c7d1de6053950f0ef123067f28a388ef31b843bc88c0884b0fe4212483988ba4bda212c425107148fe2a29382a47b0c1441f40e981d2216a907c6ff2a4d480e664828d17b147fe14e824ea03b0c14ad64feb94ca15146354fe5860a2832776ceed2ae23ce2517ca2f1fca1a0c80e4a2f8d161a047f544c788ca131a514ca290a92150451751ef98f6150465951e389e2552250dc1c30372286a263c4c70a5947867828fed023e3d6a4d1c9a30c8e26928edc6390d8147160df92a492af27344c381bf12ad46ee6de9041043608448588dad20f546de51281c31485131e23284c725e5398e7318532a35303940ab44a98d9a116c2b186e5293612a28d2c6cf1645467e3668c7ea303192c8c04f9b8c9a3e6a438c53b10e122861d688a0a32b0f9cac048e78d96239a8c8c545252931a62138c68a2cf1614082514b8cca467a890c24b28490d4e2ad8352a23b019c907511589fe4b22880c65d275142ee38c90baa153153c95340cb82fe032a853c6532b7d425e02f95aa83531174ade41598352056220dc02908354216363927c8aeb11942ba50838ca65462840c65329c541be361929ea0db1944a31506b85fa4ffa82dc6cd27b93c7e36b85fc9337048ca9844e189c2266a203c543080d0f8e2a883e285570aaca064d41865a0cdc24b49398c76190421f8f1e8a43155c29085a884eb06ac13a466b833e19aa1d2cd4112720ecc1d583a51bb935066a0905b077e0edc6f3505ba1fe0f146ec4d419a824402823c5550a161c642d050438e364f8a81bc27904153e562d6860909ae3e5281ac543069213a4ae6503389ee437c8df47218d861c8494d88010d4a4e1a44dc51f07b6226a817d1210dd508be11782f490ef150c43b42bb8a020aec8e250298db2140437950278cbe49ba809c3051f5917be31286d506f616b40fd85eea01b1b4c818500b888e0f32778d1e31de13f462ae8dea879b3b4c1a283cc9f2b3e5442b4fc5a5361b94355938e9f670f648ea83d69f5f36cc9f791ec8d1b19243464fad854646727cfc6c725653e7698486e69f37151c9f54d618d8e3582262c3910dba117426245ed8b5a17b27ccc2ff2ac93e5e17f87209f2b4af42e64ec18a92)) (q (ReplayFast.packedGroup 6 0x2ae627e88388b8b4ea42a28bee858b17143c24161858a05847098b03161207743618167169e303c5268b9515722fc46038ed9247e06fc22e864d07ee2fa409d81412b362ffa55ccb95149a1b3c0b38ab909a22fe40db8c0b17d219342a5862318d12fe618f83f70f5a2fec4178bf922822672605c71b16092c0e58486cf16060b140ee8161169e303c5fa8a4d172a2f2426b8bf917f640743d1882f0f364d1cab68c1503ee1b743384bfb827605046958bfe97e329345ca9095180d2c0e1628b0316112c162ab85a8960707747098ab9949a2e54848899c91f7157497348e385f24fda162ce1316120b1455c48dd81fe50b447d42c5969e2e541628c0726ba0bdc47181c313390b165a7899d058a139446e42c585460b1408488dd91ba2fe255ccb091c2605843678167169e303c5fa8b9505ee094c5e48c07227a238c2a0882d036e3a243d093f70c9a56b455e8be90276265e042855f0311094e2ac8de482c3306c4618b0904a62d3c55c8e13132e05844168b0282c31e84ad68c19149a2e543cf81612549094e4618b0904a62ae45a780ff0aba384c58284d1285a124a5f6c71d22b12c16367855d0dca20b43d095ad0276061c0db88e317292c06139953895732d3c17b8b94953b09cc09f42f18cce533a129cc1b1186094c55c8c0b02ce303c5848c1917ea293436786472add094e4618253169e2ae454e8b0917ea2e545e484d716062fe44168d2b0f42514a129cb4f1572384c6078c1916122fd45ca86cf054644f4830882d106e2fa43d087b305e20c74115827f0512094c55e4ab99836230c54e8c0b0e161c246078b0918322fd49d086cf17d21b9441692d125a92a7660d88c3153a302c58486cf1e9a2ae46074a9d83ba230c60d8bed18162a7255cc16718322fd45ff86e50c8e14ec8f24a9d96021b3c3728a9d17ea3d340b38c1926fa2ffa54ec82d0fd61f640b38bf117f614ec22b8d050046549c54e80eb06822f7455c4b019e9a059c5838b05160248ea5f6cc1b17da302ea698bf497db303c5a78bff17ea2c0c41682f90fb21c2c38492d51f36115c682834101d62fa441687eb157a2f762af938694832904a4c8a3c96071b9c3678b0896032c0429d8b02953b20bc4168f4d02ce2a743e48bdd17da4b145ed4ab9957256c460554998a9214fc5f654938cf219ec05b4e13a8f62bd4a3d8e13167951fe33c93a5086e4a22a3dcb4f060a2c22a39cf671ba604948004cd180e23342a32c64f28d5518e0fa87b897cb13745f24c098c2e30223f4c7e90a4536862d5822b0ed51ef646c81290f79303689c84929697121407c885b0d81265e0ee8b4b181a2e3c52289971b422c12a30c1a302354d9e05180b303a12a769b38a9d17c139662ae92d90926118c9944d1784363f2a1face591a2e0fd41ff8d14a6534ca40c550658aba41929d8d5b71fcd3eb618281c327623eb28c3c539230d514e09d901ca83b06bc26740cd84a20954066829ca213037ca0e4a91a2122cf417e8a90a8773de4a0e542d81fe1afca4c54259c6e0ad2a11c6cd18d15056066808ca81b01c46d44e5f83ea36cc142880f0f1a397a94fc1b91f5d004e009929e988b004c62250178026405a7bdc0131ef511ae009846a81d3004c07449a78026269a929c01324a51de600987789273004c49c4577802615da13ac01304e926be00989ae9da3004c7684d7f802635fa70dc0131c35037600980dca727004c9c9485b8026216aa02c013295d38660098e189167004c4594dcd80263732705c0131c1519ce0098672a7ff004ca1152ab80264aaa13ec01304f94fbe00995889ebf004c7af4575802615d29f5c0132a2d352e0098d4aa637004c98d53e3802650ea9eec0132a254f460099504a78f004ca8750538026414a95bc013256d0d460098350a42b004c90a441b8026106a908c01324214a36009928c839b004c0e640b7802602da018c013006144e60099138a27f004c89f53c5837e4b6a9dfc1bf1f093bc617f81b906452f962b18ef0953b19343238be4831f063c512830115392ae6327864715712f7629d854717b94ece1a48a3a90d320343ef88688177193c05d53ad8a92151c51d53a98a921504521415582aa14c29d0c61b0e160d2483086a50d4e4d546895035a63e1a9c744404f8a8e0d2481a86a50d4e4d5402750619f364182889c4f122254e3e1ed90a6a70f02142d3818b07b65052302c5b90c09290629d8a40a57f050443892bf2b594e0e33294daa6fb14ec91d53738d9e31a29b5c0850315481e015947aa2273e6c903510985f20bdc54e4fb9a226442428e8fb8a6cf19243268c0aa6c3023c9ba803f092d4d7627b899ca6af004c235958700614d46360922d802648b26b3c28d1acd4d0e6bc92bd0f8d4cc61a48b86a65355440c653258cba076a8abc6fd22ad4c5e00980fb2a290c9e009808524460a44149855f2602062c19383e5028941f6067907ca6271c6c34b530b8402531297cc0d7022d2abe55781169cb3396468852cf8d461ab499252738cc64d9a915c6471d95427e32692c49d27162c749506581fe4a8c35f84929bfb41946fe8211213d371e10a8f4e9247160417248c79ad6371c2c58dc281870bec061430f8cb218f20fcc2a303f20c3c1614417882e0ad243ac60d1e6d21a626c8856882f1afc47d4295851a49ca056c54d1bc902762a792ce80a3) (ReplayFast.packedGroup 6 0x5596ab28768aaf3475ca159519254555be0908f82aad7288c29f8b70aacb06e4938556198e2150465754059cd65012aadd5f10a7214fc53c4a698a721514534435386a60d9aa71c02d0726538a1b3c2a7258a0d9c9ee44998922126423092c4a24b2e0417c8aea8d031a04892554b8c462de25eec34117b952cea598a1d05fe2d12528ca510d814fa62d5837927d152ce17b82fb1461077e36181df2b253206a598c8096ef15745bb55499896152c53e4f5d8a063d72aa1c35f2855237628488dcaa7331442a38c7aa95700bc19b913e898b13fc2624171a34247ec416827f0ee205c412b53cd8e8a0e2c9ee4c33a956152c6194f5d88ca15b49e64c5b9eba316c27889c0aa630d0484755238d9a1b3c58f55219eb604a46de54a386be51229fad2c503294e66a6092758d7e1ae49ce8ae29f131b8c175407780ee095a703c3d707b20e2c1ba4de98dc60bac9394c7589920f3c26748619c0e31d44308f8898434fd4610853d18c12a5e54b92748cd719ac6f44451a7321142590c6cb16412dde07f94a28c2f188c30b8b76aa3b31c427889d6aa3731dc27889dc9bd337a4530533d85b22ccc3048b36908f211c41f5035a67a40d4518515193020f52547c623151d27d68a889f505fa28ca8a8c2ff06022a9a495c92b22a1454e2ae9516856703fc8a982b32a330d841a793dcaa2f1b741c884ff08ba3d24a515515962e151c58d5513962e543e5d3830516b15416625854718e153ee5e585411765538e23394cca9b72cb42748b1aa9af0ac415b80fb27b9403e98b82b495df54848078aac950b2bbc17e82f715092bbe57782f9150d534ea698a650a8e2962a69c5490a9630a29cbd3970a92151c51354c7871e0f5a335c5490a8e294a21ac4350cd550961539424a98b1b741c888fd0c0152c635785d28bbf0d245d34369803a19842ef836927d552be0df91ec96431b343678b20993314f42a18c98a4af285c96c4f1d949a152c5f44c378a8a2932535c66524ad295661b8a550a7a29aa61bc54b0a7e30da458c8b1170124862ad841e81ab03544908f1d1bb14366a8e8dc3076a4362587c54b0a7e2c3a41cc74b10720e4c7a454ab94d214f4529503586022a92619c53f18651ca636791a10e5240d43568478a95315242a08a78a5171534731414f88d6053c945549b8e36401a54bc2f705fa2a5aa3ac86d17a1284606b8a108baf4d9c2d1435586aa175a2d2d3190b494ff6a788102a7c701f420f4c678b624edc1969416936b577c63384f713694eb6234811109954ea606b82e68b4b081c13682508533033c14c4595a6ce16920dac5950b3a06d29c3c5b32879497627484d71855354e1af8eee85b3285416c4a73a632354a4e5c6ff16c5211e53981b9037e272a0d5c1ab108d0f8e1f1858098af09b416a41d7814602cc0eb49bda4ba26f462b533d85fa0bfc4f94c59a6ea0f624dfc9bf18b213944d949bf89e2135c4df5275954a0be45a25151939213a44d84edb869e4f8a708c64d2af12a3e30b8bcc93cf279c9fe82fb06022a3a6f4c54b18410b6616c8d858c46185c65d4c098c4618b46044c65813a56bc44b4a1788be153c4a6ce6301b214ca3b3c09f28e91d26329866f0d2d03c60788495092e13fc2a7857885b30a9416c86df2476007433a810101f2216c2fd866f1b261dec98585f08cef0bfc50b46758dc606522fdc45f0d8117c689c93fe8b330d841ec4451a962319216cc6df24764e1c2cc86e30be2144c16c820108a237a22f8cde907221b7c91d85b90cde17ea16cc2d90b3217c493a82a50dbe3b6c17345f1a47637a41c885ff0ece19dc2f8943f2bb917c61c884b707ad0b662cc86e305b2144c6f48675040211462f8874908a20f5a3fbd16d03291d261528de90dbe00742fd838b0e9200c4a7882b48e9317d41ec4675a4761b7c33845f580860ad22f8c5f307ad0b666f483910cea1b7c16c85f50be216649c5944d09a21d24ad1862312651d263fb82b48beb1b7c1c885f526790b6635f82d9099d19d66f4839122a21b8c00e955510b657441ea45f5a75a0b4c93445999bd21b7c91d801d1b0a526c15286750e92080422885f107ae16542cc85f50a4e4ea4a19894d1c223deca5c47498cea0a9491d949b0cee37a46c286df287e0b9c0d88749022d106e00d841a8ceb48ec6f48d8529361c6c00e86750cee4e4c9d4549ba476194c9895201854a0b449008116a753526c31193a8a937188c64554998d7616eca29d2c50925466e32e919aa58b0404962542d8b0206b429953fd85fe279a6f4c62d1bd14f5e98b818c83bf0bfc0ef53ad8d7617cc26740b98e3602e241cc1a91071302eadd8492935f197482189af181520e61b888389c47388c26b84e513714ea64eb8c711d8229f29d0d3a1190a13dc4e253a189ba52a29c3c65328fd077e07681dea6fb0d3c0184be58a722f9291dc6232475238e37f88e2a55b157435f93c706c24ab280bc111202d4d762b693d6a5ab0d3420c4f518ca23d42962c0f90061358622a8d60a4bb139426b89b0a123152429d8a688fef0a9400e80fb1c3242443aec2012aa91a2632487f68d0f1a1c344875ca47f11ac705523b8c5232fa8f2c1bf17c9450617f8ecaa12303749fe501d88ce50125fdcdff2a9a249c8f490c48b8b4ea42e28a3c97f34eb492e8bda97e30d04a154bef80fe0dc2581c1611835))) (q (q (ReplayFast.packedGroup 6 0x2752763cec71ba54cee9ee8db92b613eee362933a9ad73eec6b550838ca6420c31d55bb805a153c1f78e62ab671da42bc94ff21f1285e1f78a1696df1bf437f8b6eab631af4a1893dcab5f1bf437f8b6ca98f16d42a89327006147d68fa8ca0a013325463e900915052546a6380b691d323a42a4853b12a1507635c86bf03665072ad0c5bf1df645e433e543187d2498292cd4310a5d334692c89e2988f2a0c9488c5306023342570c6ff16f52b16570864b0c92191c5624ae1ab422b843288c46ab4319343278ac6aae354d44b3556f996a329c2b18c94aa6b192c32789d4a7d7158c61853b5a85e1b9a9d5c27b0c854db68a283288a6b14d47ad4e8da49640724fcc9f91d1a28821c9c3930e8939ae6e18e6aa66b0abc70b4f239e4655bc6ff517d905a201c80840d3856a1af4a72400581a60012879c26d27393d3e0928f4e9ddb0b94603416382c6214a763d0f30776439a6fac32d22f9362628e8df487933bb41dec12b024a3b1a1dbc3b71b120f241de83c31bb94cc62d98655127140762dc88169e1f12e4300495583f6255240bc817203a00c2440c29f27563dc23e8c7d111023c3a1e2c5b911250ede6c483c5077e0edc6fd43c59bc60f1488753078ca61a8261ac3bb1869444601683729cc3082c09f427984f20b52717d06506d934667178d191cc136266c4911107720eec6ff51119bee0f0489150db8aba157c1b64fff81fe0db2580c209027d2666ab88d4e931b19bc8538b0129751816337860490c326644c6844b1329058e0b1821110c13b66828908b0422375a15ecd4f057a367a697c6bf134b118496282b4921f243c69749a1934a273422489a09387270c76c4f45a9920ca279dd0d916052696223844d1349270e7ff89c29c433cec7a2823f1c4134be86d8d2f1b89442e69e863c84ef09dc11b502d86522c0a77dc63d0c7e01b49164ddfa04237fc0928f829b13444488583c71bbd234e77d88d31b12085481e4efba0ea3bec81652bf80864ff284cc04306e5424e1b683a49f773eec7fa4d9b9b36424c1d79098a4ef00b400d8102a49f493c15b52659bfe44441dd912294a303ac1578a50a1c349b48bc8e4e87bb1b1c1ee48a197fe499460340d581aa22826e1c043056d320e21e8d1a939f49dc70149c3939e13d426d89c2939f273c2718c82921f243c6e183ab1b81243e1d9890e892b0ad435f84948d031a0489590c50d0a448a86cd0d91b9243841d790dc9aaf355c65943cd88920f32948c9e3196a06ec5414d579aae32928eec0b523b94246033806d001d3eee1dd8fee99334ed48c64c6185f64afa61ac3a91f752d2e39e8b4a92f325e415b4b9ba6da304a560d5f50de9181e30385ad1ec928b664c8c350a7230fa50cca650a7e318a4d7c71b135d0c562aa92f70e36563c1e99291062927be64584e513ad27b64f6854b0a7a27ba4f6c9ed0a7e2b02509ca130a9614f450c4a1396aa14fc5094a27945a2e6c29f8a2694c328e42a48bb2922f4244630853f14c121f6999887d0a7e245a518ca3102822efa5d5c5b5278d2c3e983885b27fd28165ce8349175525fe4bf84f709e22eaa501cb0f140614f4502532f96361524506530b930210625adc6e7105a20bc4038b5a9d6b246c634487780d6019c997468d8dfe4dca12fc8070fb21734357847e832713a4a9f40c58896192434688771df21a44ad0825f0326031264bc45517bd2f76682802301d62f72197d249065e2ae260fc345266128b62a5853d145930767bb871c94e30c143d44983992e14fc53845dd983e137460e43519d6a354415a86bd054e0d442ee497f92fe13a44c152b989e22eca15fc54d057d4ade0dd8aa2a55306e453a5295a60241f6911907d27054656483831ca30f0d5c9ee506b917a352c0a2505f8dc63eb617593bc86cf0d9ca60415d82ba460a728c21b1de12cfe0768549259e3b2a561c44d15852a4e17b82fd15252a7e54f82f9167d20e636e845d09fa20e22ecceb50cc6176435e8e4c823b046c08e95992a693936a2a93ea82bb05746484a75946a070c53a495392a64cd482f8bc286cf1afc1b349218cba2482604c2f71f59058637181608b130bdc2c4404f89d2013a46bcc0911ad3916282929482cb1b2c0b244a989ba12a248dc6a3123523b601388ec913f13dc44f4e1b89ba461a0e5c0c70395000e060800286ab0d5495b42b3a3ae0aca706c5bd2615304e3238c128b6b15448ca43558b6a0d52704c0611c89356e36192b8913714e444d413d80c204f25efc5412551185630a863c96b71b147064b438dfe382215dc6d905752d062a88e508aef097c5ef40f388ca15da01ec03d01e5246e380891a91db006470d489f8b0a356a132c55111d906660c9889e801309940044005833200124edc71b2bd521fe2a8887e937f26fc4ed41cb8326072a019c12f00652a562a2906a93cb393484b49539462254c0e18a7092f3010c927490985f6279233bc9090cee25e24b9c97315420be45a0497385fa0bdc54a494792e60bfc17b894692e7252417d897292f324245a1497792ee135c278897892ef25dc2728b5aab570bdc5ac559d85ee2d8aac9c65f0f890d4e35f82af06a5553e1c9954eab230784871558b80860dd2ac4c6dd0722117427f94ccaac71b0419884872ac5561e483864f1205560e58b854b1419559619195650639560651c854b174d) (ReplayFast.packedGroup 6 0x31f422a86c716761b5449e8a8313c62a6480480ed26d213643eb87e10f2e1f8c35987650eee07e416384ad065604d40b781e50862015402b813c908f3d0ca604759931a230a392c6530cde4c4a30bca1529820a9c35e86b90c2e32248418195179a52ec13987588c2f279c50a91a529820a9c35c87250ca6065450b87c52a8a31bc30b893113da396c423472593ce28548d294c1054e065450b89ef0e4a30ca67bcd8b043e084c6ce4bbf98ee2efc6384c8985d6279c5628313234a534c7118c8919ed27be4f38ac513dd327e5418c5315da2a6464f80711c3d3c9e5c18a83194e2a6464f81411e4d3b8633794bb214e09cc747c57d0bfd27be8d2954518d23a2431189ee9cb74694aa28f0727963a2264fccc103ea2bb2644c90703c6083484790850692321e37f8b5898df18142be90a6979b0c4c71b82eb04122f34a948c38979b08241758313179a30e67479040979b241c1068bcd0692544a5e6c9072b0e24340f1820d29a63e525dfcdb315a52ede10c907496f302945b9c09b014e02a49c8813e945b509410349ed987a28b40fa89ec96db0a949c685c125892d960508e0496bb01ac033809b014e47fa574c659245a01acadf408d811e023400b8ee086ef0cc448442bd9b1a0ddc57482bd1bad2ba61088f4e95572ba45ea8ae91555066e4c0819a94d3192c534419b833618fa5a2c34f1afd2afe55f8c250ca22b3a55fc64b0c922afa4fec4e920d91e663e487991dcd0fde17b83f69213562c15a42f993fa0be44844aab850e2aaa594ccb702ca2de2536c22b07b6490252bcb2914da14f452b4b298a9614fc61c436386c64f32074c6bd01d1207e361881e964b07d47dd4823851a208a590d5c704112c7ea6c8e5a900b21d45ae880495f732246374a7b845621b2518c3051f31284e1a49176940706fc1fb4617964252cc501898314260a8c30b8b452bf24a924c1c98315f628c45944a13a966284c53d84dd176e2d940b28c8694f746844158797058607ec5e6909514f5284e5e18ca902ca2dca501c9831642284c5018afb1463281c59291e5163d280e50184dd1461280e8d0882b0f2e2db45018a31976e0c145b24a03906a1ffc41687eb0ac647dc501830514612db664f8b6d1dce2efa509ca1317853d0e9a790ab1ddd36367e78f43024a3632710c10903f638825aec79720192d563738c69105a1bf435586ff2b5e201c5ae8d7916a931060a0858894d30a1c7ce498394d2260a516cc41145a30f28fdc28d23f5022e994808b28852d1e9bc958885f7558c51b82fb168d284e5098b72aa8f551c60d4b438a7e2d0aafec27f26b15366a6c8fb28bd70dec2f555fb98a6152c54148418d8a2102afccb4516e606fc50e433f867e00c2afbc6bb0b7e0dc424b55f5942e57c611a95beabdf032c2d4556385fe0bdc5104f2f855e558a770c09f02a134a631c800e934334a47708d6902423cba430c9a110c157ae090800c9d73049475c55e9807e040aac8c3e10a26564219fc46b067d578e49895e29b7348b46dc8030942f285c96252b9a572262aab8c6ff0d5a2d6497d8b6293e3070c4f84feb8d4a3eea76fc5ab04ed29562208c54943352a47f547d1943215243e84a27a3063b7c89a4a13860a2ca2501cb73143a557c5a247258e4a289a045c04101151c964f68a551426280c182872493e306e44f850efa1de55c2af3d5e70c96193c5e755e79552191c552544b96920bec51c54038cde16e4a254edf845604ec76f48478d8631a4304884717a5495ea019256abc7312c3288ae49e333c6469a55df8d8a578aae6c65d2b1b0d64ac655b385ee1f2438687ab0f4a4dfaa9acb4905462bfa97dc34925f635e2516c7b91459509e373882d18d24fdc3238aeaa7e7151c9f9518f810a0d3494d4f339e6604c40938d429e6735b40948f32a14b01fc6834e29a84e124a62ec5b90e623db42fe47d18a7629ba1fac7d107ea04847144c2f985e151c62e407b8cae157c04f807b231e107c1f590a4a79754a43b484e503c5423e938820d03c6423ca9453b3869e4b124efcc5b13bd3dae0928f6aa7631234a925145853e451431d4ffd9ed6047c8024f07a4e214fc5e0956b060a2c9a68ccf071b9604ac7fe4a99992a2a644f144c78a9a131a54cc1091675266668c93cb04824ec21e4c3c9133234d21decdd7077a4012408ca9910213ec6988869694a719445294a4591423ec251eca3d27662912a92d27721313ec678590031f6203bc6ea462f8b8218ba8c3c595073943bea9a864712c542ae1b591869f8b1a8c7e25049920e0d1c10649f78c8e193c4fb4f5b862656ca77dc519179243ea74ad4ff21dd18be916862f00d63bea045c08b265132f60918f5a847f42ac824823f1d29022e045809f239132b61a686572a492a6617c82fd168d204654c82f7155517ae2d685eb1022173a624cc492b9a32f223ac825195a4c7c40584749b7336e4a1855a196ea2f2c1828b2c8c5f48b431a862f014e568254fc25503061c52549ca93153d2f8663d864b15a52ade37e8b26817702ec5f08651156d0cfe1f7833eabb7375c87b83af21e143be6ea90ef075e43d21c3c335070e3152ae6c6470c9a313aadfd5ef04a1131e2b684c6ab7b186c02742778cae498413b863a99ef33dc7445521aa4243424d8c6c50d8e26c2624c6490c8e3122ad8c5c912a5268e4d186490c9a)) (q (ReplayFast.packedGroup 6 0x2b40f289070e1223cc23f41e5886207943e28b28815b191438482ab01862854056897905b21b841528839056a254c4959425272a1bac18188370f660c8c13f8d0704a200fc11981031d1a081c9d448398ca220e24bcc0ad0e120aac0618a15120e0c4c4bc89f30f5a20bc599892b227927ce18e89ef843a08846c04979942a030c1558709015a29f448388f39666471465748398186100e50a8ae4815b1b8c15580c3142a100c47980ad18e232844eb951d2ad22dea056c2a50dc21914695938b0b8216e40568ac5032a169441c48f38186285453e44038dc6030c50a82eb120e0c4c927819512f200fc20190ca88ff030c50a8a07262a20dc3d9882d0f42191450389f326fe2872218c7c516610aae50a8bd10187030c83d944b0185077e1a4847e8187077c0618f8f054a0aac16c86c314b22d645d388f3135210c44f78acb0e7a196415a95bf01d608d45a18a1693df363c8f686a5223522165b6874a818727bc442864503be3e3c15282ab142a2d6447995e3188626a439e82b52b7e03ac11a80c3142f285c61d49ef83be155432292c1211d171e36187ab0f5a27bc3e44171856a03ac0b841df83be293c1558f8f05b2171c6148c4309d2321ca9345c783be293c4428f8f054a0aac16c8a150c8a2e9c6148c432bc606fc27486eb056a20b407587d9267205c20efc2ab0b8e22145d38c2916b21bfc0ef89a8910b0aac52c45c78556296450a8ba71852578c8478b59057e30ec4d484f12ad10aae44293fb0c9a3e3c16c88850b8e0a9452e82ab2a8a31a4a9386cb27420ad41e280eb194632c45be80c313b90aae3268f8f05b2294c1a088850b8e568c7ea81d52666117c8e3809d083a4b145b684d1055641bca9394dd0f66332c7cb8b5a94bb29e44ac8a2309ee483a442c5c714ba14f42a58f8f054a1934ac0888512b229bc5aa86590e7a57d415a4b5596aa27ec3dc8d8f259e29fa52ec5c71f1e193416c8a5306820d1452e4b5583ea27ea52ecab90d8629745aa954518d21c3436694dd0f6627145de8725253a3bc25aac45f083a3f5c268816724622e5252eca2314ce1bfca1145c78c9a3e3c16c85c7149e294c1a48b6314ca2ecc63586ff286e48c22e3cf8f2662171c2a5853d0a8e29722e3cf8f266255142c2864d05b228543618fd514a62d5438688250b8e0d247e586a90d9a1b2c08287a50e4e2d8c5328bb318be31dc0a0940d28060bd45698c7b0456351a998d4d30c9a0b6452983491f962d8c5328bb30dfe48c463484d10d9a1b2c62f8c7707224d72967c5ab0dbe17ea900c5b927fd3f16326834914a53e3e7c78fc520f70bfc17b8a229f8b512c7c7c6231f1e3f1458b86cf0dce20b441b87a10f6623cc58b86e3011a41ec5ac51ff8a3615f27e2cba71f1f3f142a58f8f0c461b8c50686cf0dce20b441b87a10f6622140468a2320f719649bf4fc59f1e19343118fd514a607d41a08349068a3f1436793730dfe059c54d865914462d8caa2841d013a25ec268850901d6286c0b84fc596362c2457986ff20f631a27c7cf8f0a9628e27c7c64d15fe1b3c5adc62318d21bfc5a44a538d862d6c35286a31f1d1c86279864d0e420d147e248f5868e23d24f9ca5313e507962aa81e4a3e31aacab851e581d6097a2f6c60d0bd9471e22f95ba935f4d044d75177a69e4cc2885c0191afd053e00b814e835f06bc88547038e064b3a818c5bf28611cae395903082d70bfc0b540c38a8a030a6b0c4d91ac11fa629f87e8886b09a421a46158cb218520a7c0a5029d442e9009594a15716f4a4c4f4f9e9e4d5a84ac1f51fa9423e326864718a1420e00c802f1afd41eea178b47234941d66528a811c2a2e02804c6cf16353fae01680f51afd3f5648d8feb18d13f3e0fa931c9f970d241a28bf49f330d242ea4315883a0c527cad037027d3d3e034806d0a613d0ea0a930691eb13b447a4f27853a3ad6a5c88da9b3b36745654e5b8dc204442349458819b03342d2468b8d16515c33395769c3f02d48e34c6f88be153c63785fa9bdf157400b80fd265107fe0ff910a9b3b19443248aea9b17150c9714c9f994a008c63d4c8983f631da637d27f24b105561f589050aa2315422080b302a92f360f18e1306f624325b9d0cd219e0ebc6de44098a96102254cd04120f6083c85849ef8d4637ba130c3eb120a25a413049ed89d2529a066d31903fe03320aecb23177a299c0ae8b6a92632d8c5d98c7702ca2c6a423c1d52b463f2c7ea82111ae520e694091f125e11d6e38d886e8d1b3cd434e41df89e2077a334d5a30955185e14b813e8c0b0294a9e8b7288632e9c0dc89a8865713b4011416f8cd21d6a046c08d142a05ba163c2c70dfe31a435286cf1f7607d454642c795e62a6c36781f51d6907e65bd868d16650796a8b883882df578c16381e527f65524ac0958329a61b3c37388370f6620ac3cb882d100e279c55c83410baa05bcab2820f2ad907964f381e50dfe07e2163cd850c5a188c3148161280632fa0fcd5e318d21a943678b1715fe2834599940d15190796af189e716f62d245798a2316b22a6c311940d0d9e1aac634416f969225ec51193c9153504f63298604811b185c93e89f929820aa41508b831506314c57695fb00e205bc09e8119193e572c0469375013a3c9a0b7c6171506314c57680712bf62e0c93e89f929820a84423813d992a) (q (ReplayFast.packedGroup 6 0x5720b8c2ab017a1b14aa2817103261b3c373882d106e1e843d981bd0c8e09943e441bd970222c48c14193855655140b880bd0d8a2ce44548a0d15e62c9c323828d028214fc38685c7103e0c8c18e92e318d23f543d28269037a064421586a903ea07cc1174171817a2bfc367819282ab05542dc80bd015a24143b592d70cce08ac8d286e7105a20cc3d0872704c20b1c513817117010b1e3d082ab17ae28e45a495350f3e0bd4530813b2b85098659c8aff02e3191ca28415d817a1b9c4198727105a1e8440380ad02aa16e43b5822b120a199c15584dd086253e40ae8171144e288c2a482c682e32f5c5348aac82bb2ce457f9181151905560aa80bd285e1b9c4158797105a02b4155817102ba5514aad819318d2191c130415d8dc602f40aa871d015a15448a5815c82ab02b405e942f0dce20dc3d9882b0f2e20b4155817102aa55140c982610c8e31a4132cf070f5109866628ee71701064e5eb8a391782191c29f8f8a82ab155c32b83eb02aa1aec35e894d056905c640386c516722cdc5068af30c8e3cdc3cf8e1506824cbc1328b2682bb0aac05e942f0dce20dc3d9882d100e02b436286e909ba05740b8954520ea509c538956a82e31b9c41687a10cae098451385ab27ce2a6a0aecb371b662a3205ec6230dc60cac05e866f297608cc9cc40bd855650bc373882d015a0cac1f0815d02e20d9c05e88370f6620ac3cb8433032624348d18a7e832720dc3d9882b0f2e17341d088370f6620d43ff8833102620b43d08771015a0fcc938830d060a4a5c0df8b71116e0c8c5f285ed0e7a15dc9248193041910ce2198cb0817b20dc3d9882d0fd61f643b88239165a2c9c4548a0d037e0c7c1918be504ba2c8c9248af3041a536c0a08309102a4a3c01191910aca02f21b3c0ad0d8a2f4c51c8bc1179616b457f87eb285e2d24aba8785177a115c924893082e30574056832b07c250bc37388370f6620cc409882d0fb208e41f985c302c205c41b38567121a29fc8d18cb08acf02b441b87b310561e5c1f084330ace173618f81bf201a288a2b3c8370f6620cc4099271037e0c8c9f085ec886756848068b7486cf556c41b87b3106a1ffc4168771165a2c9c4548a0d15e613cc0df889d0282557c9ca832302da15942b3830705164a1a0b8c6e317a62bfc5e088cb0bda05c433389310ef60d9a195c6e30656107e33794bb04e62b8ca60432b93ce1734a1786e7106e1ecc4198813105a201c0ae867f2ab60cac374841f15be2b9c4fd888d111e07ec2f681bf11ce4a941918433061a09a414592048dd32f4c6d98aac8b9b0f84056441f8c9e3f3a195cab727ee2a3218ace750bd23a820aec0ad07d6429ca1786e7105a1e843ec83150dd209f48c48341065601f449892b32952215c0ae8480865702b48c4834104fa50bc373882d0f42201c2e1832b083e289c4f38bbf2952294c3278a9a883f02b413e8a29083e00844fa8a52883f193c5564315815a0fac853841f0dd201f42e18161285e1b9c4198813105a1e8405683150b9a289c5b585ef16f9173618a85c302c250bc373883310262f4c2f78bbc862b170c0b08b23166e16b405683eb0cae416c33383150c75107e05683eb214e50bc373882d100e107c3ac8db313e9107e20f80ad07d6429c8cd942f0dce20cc4098aad157a2b7c57380ad0f1e1c1c4fd85ed037e199c2e691bc8eb30fac853919b0dce20dc3d9882d100e193c3ac878f14fe52bc658478fa5a200823acc64f03ea36cc48d8b9114664dbc5e2441f815a0fac853919b065750bc373882d100e0cac546942f0dce20dc3d9882d100e36cc8f68a09037e2caa195cafd1b662a1a13ed2ed0a120caa03ec3eb0aa24c9c32b8465241a486c95d81ad083e01f413e86731fc91cf60f18b6b1dee299a380c5ad20b51ba638d88de8b9b1584863414f8b72195c2a883e307d616d468e876b046a00c40a793e329250be635286a30d9e2a345968a0d05f2193c2a28b2489bb1c04383942688ff193c84a44318ab6117c1f582651cc60d040158edf0b99100e1ac80c287c7020c1ae901486570fac32b845f24920d64854959b035a0f8a18ac3eb0d761af443f82b4855741eca2541f997960bfc53c41e59962013c63b4171868e0caa061c509062902b650a80c31896023650a80c3011a02b40f28171191632bc570905883cb285406194b282e32854061954902e20b6450a80c3015a023464586cd15c231a20b8c0c3142a552450a80c315c2285406180ad011a322c0fc90852476194c3e28c70815b02340618a150e12191438380ad054a07945e88a7d2bc6322c65786cd037e13740b841e5815a0a943248645011a030c50a95e3191632fc36682bf0f8a1ba2056c649011a0aac05680c3142a29f45bd8b33191632bc0df84dd192102b60618645142a2dec5998cbf02ca1f1465d89bd14f652ea046c2ab01862854056808d054a100c9c6847f0862079223fc2a5271a16fc43e88851879100e0618a150cd6023416c94b315c25474a9341e585b240d42e38a7d15ca0a1477889d6811b02340f28a1501865522046c6e3062628540618907011a222ca9e878e83cb285406186592966241c570888904fe2a7412840ad818602b422e81e5054a0b7c20184318e7a4de457444038ca2100a0f2c0ad0dc628540f28d850b722d1c3ac41e5942a030c15586450c92) (ReplayFast.packedGroup 6 0x263c423426f942a02241f080bb05d6566455e841d17f249dc1cd942504123d340c781670e2e04fc04791d31e6a16a42a68eb50b0609bc7098241141212747998990883b1c5c37986b7083a4bdc2bc88a103aa27ca047c1b71c4a464c46993d909a902260448a150c2e023a462c18d11e6062a30bd0db05d6231415a8d830c2e4a5471786f12689231686d82eb055e03fc70b836d11da1bb438a820928ee04fa047c089142a023a3ded53b01624582321cf23024604bc6a7408f85d650ac047886f0f7a1c6432182b51b060354972839d016a284c9c447bd931e14449324643811e0bac15783b70dde285a047c08f28560bacad3898f0a22090213cc98f0a222802127c2731b5a093a047c297011e0ad46c1813e811f267414b942b2b322af409f8273041640dc05080b11c26023c0ec8f330a2242b2047c29705d62af409f820904e6082c05880a103d6565ca79808f0dde09e439b86570c8621549c2423b9b1a42bc11d90b884f30a5c0bf8e130626399c09f82731cf5023e17587192b32267414b86f30d6e023c09f82790482384c799408f957a56644ce829702fe090454e87bc81132854047886f011253244cc88c513d5287638c91489407005c88849eb86263c644f595da918b21bc175805303aa0ad49bc83531b0604641e48861118a37ea4ccd4c90c2b4ec4194408f811228544cc808e8bdb0754116899c811f54941b688ed04120c4c09f829728ee0ad435f86bd055209ac2f68615023245848d49121011d2666175899900a6384c18981d5056a360cad184a69333285404482eb055e4ec402180f9091e121c4cc93510dda4d124ccc089090e566414b899d157a280c09f827305aa0284a0987bd1331280e7128e60933f0cf41f8486f8c5618643128cb6811f384c7078a4912963dbc1de4089942a023c501899f0a220bac37786f110de022430b8d83142f37cc06a4089a29203541ce839b016a028c00d829d0112341a437c86f210608224cfc2eb0dde1bc41578e371be6082406a886f8a223d3450b861722922fe44ce865910de384c189813f04fe129c0ee8e1302ce2e540dc899f22ba192451d44a7894e401250bce251427458409f4a09a112375410c90fc94070bac047850b142a280c04e8a07056a1afc35e84970e2603544c093110c75281e189857903aa228470989ed93da413c87495b121f9280e175808f0dde0abc080848501f24d42047c08f05d6125415a86b905521bcc08c871903aa263c1898a01045a27d63b48ec684830edc500408f942a0bac047824124ee0e6c1d289f50e32280a4fad27707360e944fa8a03931e28061898e1321f6413410f8dd293eb1bcc35a914913ea16a4389854d1402095c01f92c3011128061358f2693eb032c712865910de3c9c12b4241855e0bac20e82410e321bb42bc8df3074a0c4c70988a1209e43f410f8dd48483107417586f30d6e4bdc0ea8579076e2284ad189ec811f566415782eb0482107404786b71be6462c1d281d5114215e455e89f393da254c4ce81f51e81090614b8e371601023e14b810125ee1074248855b03aa15e404783b7157a22844ce8eaf048227b67e68d75043e408a1c1c05907060f224f5d2710ed203b410649938cc2451a120c131024e3d04adb82411a0125d64c9894b10a605044ba422d9a661354470822d03724bba4cfca4918222c1c5a68c4117f925b68db81bb03722e32429c96d132a25f44ba8a03129520860b18a011296291c51f8e2113d5057e429815f075e20824bcc979088e112456d497995862b1a4a6c509163d1a1614291b0867f28bc80d90250d0a3fa20f2c1e5067d1a361ce93110d1924c60df953e887310e42bf415f82be3e4c0af93211dad23ce0d0953a91cf0d7c7eb48dfa5ca26041cd83370a59232e992940b293512f615282df097a13041e948b78cb20fbc16382608ce7194c33986969163183466348a98d8a3842179c2f31b25228e36f94bb1eda19c244ec6ff1535222e7cd87fb2a1511d63628474911302c408b4885a57a4da2354d2f9221105462a78c6f0d524bc40a880172bed03f62ae80fd17d6570243ec0fd06c2570241cccb50a8231f240ec0df24b120561f5916a8f3f115c9f9460b8d8a151c50945eb8c1617aa3c7c36d01a91ab6224881c88eb11d435586ad26aa174a3c2cc53069231f23accfcb29111aa62a786a883db07b4adf4747a57624143b5959b0ece06b4622473daa8e331a354c45f24b117b632b92bb07d60b1a2eeccb50a86314a2e6d25d0bb915de56f854115a504f685391750279159ea49873089bb119c018432781d60c9a219c07f1bdd0cee19d90a68863020c1ae929a871303d48354387983e2e121b3c6bf134d0cae76d93ee84cb02f413286e3028a0fa4036832a861b235c2dc898c84cb099432b80bd28661b8c05e855f05d6507c1864265817a1b8c1328b5d028a0fa4195c2eb29ad099637182eb04ca3f4c18680bc8103157c040909a861b530415b80fb26750be635d922d029a566a163ca550c75099632b80bd0dc62fb20c4c0850cae157c83e938324464c040c48233046a036414e93532736108a130c55311463d3a117c3e9069a16fc1c441f393da50e20f2c38b070d06f689c935083271b8c8f1899e82e31aec3a3415d83ca31320aac64f164902f62e180bd247602f437180ad02e2055438e914b05f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14e175822d02a2004436b808f00a6176c1ab836b18ce120c12693d080a7023c175822d02a2004436b82b50d7e1af43a28053065a3cb4a0b8089816a4e72029c2a902321afc029809d020e022412781d5062615e412083c90c4a18ac65f41638e8a0ad2047c23b00221d1415386bd049e023c8ba8297027e09cc9d58204811f0bac1168511143a004436b81510de2083c047823b268a093c11f82a90a221afc3a29175251646a408c87130a6e45d4a3f9289072e17dc00d81632bda04fa0b1d5451a0e09fc189816324e20e0c4d88947134645744a4424f8d7a263211fc511054e38942ce9275040a284c38a8e25040a1a4c09f420f8dae176c63388ed040a09ec05a8f2d23d5023e116851105d61bc40a8801104761d14047836d1e2e3cb42ab8594811f384c26882a90a221afc3a291752516083c520811906263d340ee8167047e023c2ab8844811f023c4ce83bd03723f1c10f8d6c847f06dc2ce92a1107d08b60a882eb00221b5c37987110e320ad40ea86bf05521d14249811922ea263c116823e84831da4a7f886121e908ee15a815185d600441579599049e090437880fb01fe1b5c13c826f0d8252ac1b7851102a245b414980d482a31b5c07d94f304f20544709831301fe09bc36094ab22da08ec149d1751c9e10f42b79279271108ee36b826f04e6461489f827b004e569c55e93a5039a267411d89ef1fbe3d540928db084df1aec70c824d814e4e720a8c15128ee43cc136824d0eaa028c0e7826f272509e613c8e1902a204fa13cc6c12956505a120c24f01fe0902137c5271e49093e00882eb049e009c00a8025014e040c102826f0916226409f426f804e029c102809b24664c22127c2af05d6004436b824f169609bc93b94250dae04fc102827b016a0e5c9d1426fa4ee509436b91e90b72505a127c2af05d6004436b86f30e1e1c4438c8ecf048242ac36085fb090e0edc503424180220bac36b86f30e1e3b3c38c82af1c2e08461db8278831f02d4905415f8c8e3582008c01116f20546053809b2a7a03be216829c8113075470981dd01122284189857912ea3de47b48f0b023e400a047c94b147a3462044ce130626063a008c2eb01121c5c04788fb05d6090437780ef011e00440448717142a093c13780d50912120c47c873702a219741a986a10d2e47f436091f90c6624820a8c71704de03549ba95a902be05448e9930682bf0c4c08c81d502ae08440af9271070509be1cd8fb10e263502127c2af2762285a120c1b5002108462bc83130ed23a520dacf45076d03be175808f0a1602ec1948010811f00441758089142a023ca45836d01de14441db40ef942a022404782eb29160044171878f073a4c44aa0408f81de023c00882eb0112285410881b4847f398c7ad41b58a22263c0ea8717284a0ad410482a9023208b40da865d29021a342a891a9074a10543be8d9b12aa2512108c0ef00220bac0448a150e2e0f841b6821101aa4b948c342118e261a3406a40ef811e004417580890e2e285415a82a9023203bc0ea898f0a2208b40da914b1eb506d6288898f06da0c4c4fa40ef8112197c1758717142a28741b68fb101a902ee97285d70739023e0088a152a4a49dc1cd80d480230bac0448717002223e404780bb056a384c1898d8301de0b8c2a9857911422822077c2a902320c4c70981dd036a07544c78511045a3c248008dd301de214a0dac2a902321ae417580890e2e23e415f86f323520c4c32f87170d4206d41498672841f2bd44be8b3d170e28946308b8a8307090482e40bb811e0bac0448717002223e405d82e30aa6060c4c785110af222841278dfc8177023c50a9425041e144405d420f811e49dc0448011057e45b41758a1d284a0824157865f0e2e23e450a813f0526381412a80bb0dde33fc68440bb981e534460a860d17f5023e17580890e2e004447c855d011e123c2448e13062608fa047c2eb01121c5c00888f90aba28540478e130626083a047c2eb01121c5c00888f90aaa153c45085790aba29ac32f81012b7e09cc67b90691c0208448514011942a0bac0448717011e004486d92e6802302ec0478a1505d60224137836d140604641c385112936155c9ea8011222d0e1e1f085ec84df285405d83131c26023c17580890e2e506c029823f0dde1cdc09f91d31e6a160450488a120f23192120cebf025e048c6a1423fa5b20ad420b91a9031f07542bc8a448177023c0448a1505d602eca458ffe8177023c50a82eb01121c5c9d89525091e368c91a8209027e474c79a93d50b521604776408f85d60224047818f0112285404782eb0176384c189820f0a220bac38b82b5284a0f846c18f430552046409f91d327aa54dc93f8820841f014c04e81d50af222844f640bb85d6023c3778a15011202ec0c7d42b0a22194ca7940bb957a02ec0ea8511090a1cdc09f91d31e6a16041728b8d1802290c601929f132902ee55e87172316232c7a18e370412232c09f8e1306262674a9b823f147a4f5425381b9070e2e3a047c08f28565344120408f942a09bc24a8f4d0626384c0c7816701120ad41548d830232023c0ea898f0b8a3d9c826908721ce4004a65820f12a6172c8ae408f856a0aa408c8f4d07c202ec4ce8bf9045a063c0b38e252326023c4698ab1156613644ae426f811228541759599157a1074a12820904de) (ReplayFast.packedGroup 6 0x250e4a1895b037e25824c6c9f1256e27a2085c2fd0c9e1e44085931c90931b14424497d8c9a151c1a491e505691e6616c86e68cfb183414281f50cf91ab617b87988c3b191c30e83450d59176e1f585db257525d628c912892d3142c83249678a162b324afc4ed205d257638c95a08d27005c349449da97e12724abc65900a5077e2a381de92ab00947f5457b8a9615ea4a5c4f52a15135626a89da82330ae413240e181c204623aec5bd0eb91b4636586d0928b14ecaab4921804e442a33cc6791a4117762ee8c4692231bfc51848fb89e22cfa2d9c5b32bed0f7629d83dc8af719442bd43cd8c3a0f32479c54725f518be2dc862e91c313ac6bc83492939236e17494bf1197537c00848a1a91a226e3889028861b0c3446147cb8896362a345c6490e4e1f2c4058ed3068a16ac345477d8fb21fac3be48998cde44023a4c7170e9121f630c80591b3d21e67ac8dbb02423c0a3c3c665244657a412b46998e2e194c337878709861a6218ac3151d6500e605f803890c3326496d47e58fca4632062c0c50a1a278a062c0c510c22782046c3f3011921864308d5310f2275c304813d13b921e64308d5305b202f44eb4861a94621844eb48678a1a0ace17582b290c3218426886eb105a1fac43380ad10c21344375882d0fd6219c09e89dd13522fc496f486789fe4c3c1ed83eb138a44c44e348618a122742062c509018a2742372d579015903166a984d110c21b3431486e5105a1fac28484ff13ae191c4bd80c506b209f432b89c729fe116caba889b12b10316433886b0dca20d43ff88330e4e19fc4d484a70a8651c46d380c490c313fc4e248538a8e42f495e8edc908f155415d42cd81da06e45684119859a0462368c6d1192920e6ad1902086e70d541b94821838a54fc064832290033cd48e992148f1f1b6ca3444818c8e192c57286490c8e312c3238c7109022084383867f0f1e20b43ec87eb0efa191c2f68ca08efb115c5ee44818c8e19fc240880110421e3c41687d90efa29f44388ca09043191ca8e48018c8e31c2240c6470efa1204638477d8c8e275a240c67f0e0e13c43be878f105a1f6423d86a709011e3e91d86ea8efb191c3be448189e2468441687d90c8e1c1c8c4834109021df60768a7c8eef2c842b447419bae3dac802452f9ef25564a37852e8e5b155c2ac80ac8deb4ffc9ce469ba46e0b9a1e8c43f07a11a4e012802b202d1a366448b1a8ce7396c48880b104b5176ea16857887ff0f3c8ba403987fe1d0401c45b7821227fa2bbc5b7289d15063628647107907be86186570aee08e42a0949107d655842d9924103de09da2a0d4910bb6430c2bb83eb0d1a429c33994fb0a82289c3d188011b651a3633991ef0bb6430c2bb870b29f60a24342c3050e5a289a301c71726c5176e30185da8a8332c42a08c768c07180c50c90c30cae10bc5f64603a922472c301467396ea15045b146038c060b6441c4603a18615dc383870b1eee53ec41c9561050a07d4339882d03e61e443018da1048519f69b88db28ce70cac375461788d6541c01845778c2e15da319c14d08da566a30bd4911432430c2f6c3eb0289176e58d85411659175e0d3953a8b8b1b5c37940f781ee255a2cec1bf05fe1ecc3bb83232bfa47422cac7110e1e01e4af0895e8b0733b4ae9456faa5209944834535a496524a26ac71b0b4213542b78535246646d45ca8559149a15345848bff182a31045a745358ade135429a8c1a8adf1c6c89690430ade0f5c1ec843f065a45c417582a5142a24222b7c71b0b421c4c350871b225a410c46d83d707b2496c1968dc324e60dd226ac71b225a410c26a83a1269a4db4a2445358e3616842ac9043015913561d0836d076d023e0478cb8894f26a44f0844b13a11276a6f850f29b242ea24ac1bb0a8a164a244c51b0af110763259466882f0ba400844018dae472c20044158c5229a2200c71700221bd21dec685179e0a1c55243a58d6e1bcc1c3c70f1d9d0e0e37386cb18290cae0f98cd0842f41dc10b8221043241ca10bcdb1042e3652096c12d026234b207bca7503764aa45e340f188be21f4195803104c20f3c07b80f08117157496c94b71c6a118c045413da0be0cec1c386df0b7221e409e92ad0bf60c4209ec13d0b721b7c764413d8dbe16e443c866f08be117409e85b907050e1e85383e90b7219bc482887911460e0e70684330be10d4e16c8fd48623364c36f8ee0852747d46454127824e04a46bb427b8d8e4f7a13cc6c50ca2201c3c887c920221004124426f862614d2127c5091a9908fe1c886dd1e9107fe98c81ff14e5083e107823f12b509369d38969220619f2044c0b10111090669988e10482266c0968d368483238468f8d22847f0a341428966847708ec1468287154108ee5678285175d084626f84d918d5083e1438285130d05467999472811f12748764089813e0a72029c23304a900460a880530622004404492a3285641949bc82a70e8a0cb478b803122ea42a40208dee8113054417580110dae0ad435f86bd0e8a023c196941701120e5a047c05305d600440a8808f0a22083c15a874522ea0842116c22d20a242e410d8dd6845b27bc6d8821f2071084615a86bd0d7e1b5cad38297027e09cc9d5939c841f144415a86bf0dae083c879939d04f61a6a107c559056a3af4571408f85d61b5c37987190421)) (q (ReplayFast.packedGroup 6 0x42e311810a821b1b346a484d72569042e06580fd03de099436191a50dce20b43ec810b0b9a043437f9527162e30a4618885708aa0b12086c26516b1042e3268a5318d20d244e540fd84ca0bdc0ae95aa8197032c07e810b02860434a018153165a2c6cade8b3882a7170c91d815305ee05765b1804f16e9054e2e1923b0d9e07bc3268153139631a20a9c1ef0c9a0d24529861b136a1ca20a1c075268e4b7c416883706921e843d98ad3163619649bf8b62821b042c13285c31b0a0572085cb77017903f6065864d017a01d407e80151fa2454c1a08021154d03f60658bcb1766013c304861b17a6500c5eb40cb84ca2e9c05e8b7704ca032c58b8c4d268e20ac3cb8ee716b1032e13280751596500c132908f01961b8ca01871d03de196405e82652782188caa29373162d032e13295aa817f188447a407580ea032c13280bf01a303fc05740758196099405f80750c9e08e415281f50f7229fc36f8a3913ce0d4caad85fb0b56363c4ac40cb815a170c06580d101fa31342a1810b105a238c5be410b93ba3dcc27b933d0dd503f605f813d017e170c91d80fd068245f437584d1235a4e8207ed42b017d034606580bf188632c409e8cb303ea0a1c30e9579180d032e05f8bf12821022e07f8867011502fe11c8aef0dc6034406580fd083e02fa068c2d901a103f630d80d183de11fa065c1ef0c9e099406581f50c463f52065c64f05fa518c2e18bc5175a2e84547804e817f07bc32782390c4607d41328fd505fa44ec5e3804f174501d60fa815b017a0b64180864f1faa151403a882d106e1ecc0248bca80eb1b9c3528bcb1b1e2742024c10b23d901064a587fd1db900de035806d014e02a49954005800a1de41c68041091a00dc81640418082005455c81d480830e341758005002a1de41c68041091a00dc03a8b03062654a40244075817a303c18989070093433486883ab219d01060208015071a2ae445a4041800a010400a8779071a012460780bd183501263bc8e57002a08e424d8ff500923fc41d587391fee4ec47f740499ad600de1969400800b0e343bc80150e96032c45a81d505d601040028f151605001600a874b03aa1de41c6849b047212ec259800500da15f414f83c51cd60272002cff31e623fe40ce8ee301a2012472b8037000a3fd405f842507f2096403a873b0eae043408780fd1e36478207ec30b174d032e3a58041002a1de41c6845d258e4b64ad480cb0286054c0d981a101f906ce3bc92c72b52005496c845d071a01043a580cb028604520d0d1dd03ae02b4a948e0f0b0e29da0a1c0b3273e03f47bc88b503460bac002c9291dc63fd47fc8e571f1a00147f940fd899a37d426440cb8e96010400a838d0936032c0d881a7035a06cc1758929116a3b8c7fb8e571f1a3fb479881231182050a065c74b25b2117424992c70a4a1c4c2bf91cf087a032c47e863a81970e343bc92c72b52498a020c0150ef20e3402080cb1c0a027c0d08783055a2ae407e42ad891a500447b832d121e26720d0c38d05d501061c682eb0e9600543bc838d03aa010407ec8b51ad62c0a020c1d500ce56a491a80411e5600c404f832d022a23344ce95a31e2900563bc838d08ba157400a80ff0e9657040c5808501fa1b74a1d94ed099e0684196863c81fb00542ae80ff031602143bc845d01fa57048d7838d0cb216cc8a282eb03423cea00ac0ff002906862ae948d0e96307497940158aba52341c682eb08ba57043a58779268a1c747bb81a1002a0cb479d401588ba57043bc801506e106862ae948d0e964d1438e8f770cb20e341758779055a0214980955303420c6438f93530ade2c0c1e2829f16e523a617581d51ff622d694880bd12a50aee53587791ec20aea3bcc77906c20d3c07793d101de2ddc3bc8361069e492496286592be103be04d80a701de4d223bcc4ff07b119ce01784dd8cb2170411a84dc8c7b2fbcae04573ab46075400f44dd8c7a22d43204015802a1964937807f1bde16544ab80f2871b02bc22e82df0b7e170432c934b25890ab603e871c81b353f426e81110dc227bc1c680d908d215cc63a802500561fd4156802d06824b143bc8a15121219cca9689ec8ce7537c695846902220ab400b86e105ce315c68593192a8a0f840508e25244e330c8bf89e7024e08f447490ef12ca577c4b1438d89ba044437089ef004a005c015838d08d21fd463a80d9055a00b49628a15242e566c33949ef89ba13fc3708469022231d42818779142a485c06c82ad005a005c012802b13de0b9c4f89201040d27c605880b52b3615fa4f7c1b3059e27b68f9813e8ef30444156802d002e1de4a1f92ca89bb00b49c380f9213104c64a9861f01ed049e6ef81270261132e2d6860d02a90e361c6958509ba132a4ecc6dd29c5274e4e9860d0c2627524e9c9d30c3e2762250ce3109423a7a1bfcd2704263492105c20b016a0dfa4f5d46f01c21b024edc2731b5a09424a7c43d22e104c66a781311e711abe6bc86af03bd0f461e88bf68fcf4d0c4d4475198be151c61844fb94f2299c2b18a6e807b11dc01e84fb0fce1d42465c2e9297a232a2dbc94f037616da4d1cc19050e51b24cdc5010a1a105a4ccc28d050a2b6a4cac6ff05ee48f2425c2ff10963bc24c8c45d1e91263617b8f84928726344a1498f85d24a64280801092c30ba49dc85050021) (ReplayFast.packedGroup 6 0x2c0038001012e0174032805f008618bc01882c7065a178474e83850f7e1f048bd8735103238ac25b8ea70766016a03bc52900ba017c032806302463a0411981790ae9014e02786590246017403b805301e501de027951107de154c0918659029a017412a8235006204f44628076827b54441f7805d029a03ec018404f8cb2048c09e8767009e1aeca75863904a9013e09e8767014602842a986590296048c02f815329d6207412a863702f249e402786d71e3e1b049ce82cb1a1a3a4472b8e27024a3a4c42e404f8cb226043f6804e82f3154c2ca934482a7048c0a586590aa657cc032805f0a563aa431d8c5512261aa4032805f1c56129474e85f71d5639c410c8d14827b154caf981230cb2095c4ab829c8247048c32f8add1d861c5c81381ef010a22e446488f111fe05d417b86c7107a19342ec892c8247048c492893b010a04f422588f0827b018403280631f7a3e9412586371f523f0c3418fc08247048c3878717027a054c0a5814d00f201fc317863b0c8208d4622826082eb24740aed1df232e018403280630a4622e446486b129e9054e0918717124a0214030806500be23c40a991af1276247447f84070fde4a3a0a9c06100ca017c49d891d1226101c3f791f6828705642be86d91e26133c4cf80b310a904f64928123109a1c3c0ba813d005e00b42df83ef066a47240a18637230a169417241438e2e0224acf413d80ba048c42687170e1e01fc042813d2b3e050c130818f07e1050e03c808509ba479c0a583ed0a6a457a09ec17502fa01fc11a824b0c7200c48a180e50d821b6c36b86ed226636ba091c17d268900cead3803281bf39cc75885e91d3d00ce019813c807b0a9c15a403381be156438c94bf0a1e054c0199443007a048c0ba85a882471564032805f00c606340e78e811a2a4c644008e71042a3a2a01ec50f0e3256d42d0403392d2143c1d080df28ba53cc2ac858502b6017c0318033031600347bc803d024618c4741412380be018c09186311cf9048e23b88fe807b019402f8e991d4e38ac091803c8067143c0ad8091000e0184031815d02ea050c3188ecd1f4e3e8c0198d5482bb143c2ac942082870244003806100ca050a0a9c65729e5050e7df8d5d1daa00cc7da40dfa9e61c6406f813d0a1e050c0d98b05081e05cc704413d8e32537c20b8ac081bf03fca7986450ab21c640ae80df027a05cc0bc815303ae068414b85a92712141406a84012609075e02f8de50caa083c11d83bd00b20d1c68841a180ca017c0318e8b0c6239e20a9c05f00c6059c45f888711aa233c17e828510f609ea09ed4f300c2017c031813d01be15640ae94f30e3257bc282841700c2018c0a986311f41054e03080651f55037e0ae80f529e61c64030806528ee19740a98505082e037c0d084131f550686030805f1c1239046818e3b22ea30d44d140df82e605e406f81a1271214a44dd41a180ca017c72e8d151d1638ac092820e82a71974a3b85590366054c0d041b38ab205fc2d441a180c2017c7248e411a0638ec1df89a282bb53cc32b81438e32143c2ac94f32bde050c0a9c1730b51050e030805f00c604f671c86311c11013e49a805f00c6013c09e8e6d1cde18dc2f18e76809f24d4027805f00c63a1c31b8314827b017c2f285e71d4618dc73f404f80ca017c91c8e70809307d402440058b861b8c05e82650196013c2ae81530c9a04f400291d702ba35141a08b030c42050c2a184f3088e1bac41688350f6a1ffc20581a10b25050e2e180cb0dc604f402780bd04ca00148eb815d1a8a2c0c31081530c9a0d040108659163a2dd4373882d106e1e843d98143178a4dfc59541438dc604f402780bd0aba050c9a2413d82a6193403a80bd009e032c13281b315462a2c55a86cf0c420d14373802110662b64393813d15b625e414686908367054c03a804f0196150c0d98a890c422a1439041b38d9e02f455e85430c9a1574310834509e6111c373882d106a1ed43ff840b2a12068603781b728f9054e03a82651596032c2e186e3160602f4132804f23ae05742ae85c30dc6001406581530a2e302a0a9c0bd0dc6032c02782650b8600148eb815d1a8a054c27992352b5219646a5922d0c761904333822b03421c045d381b316ae21b458a41b3809e02f42ae93450dc6050a0d0cb9916a621b4586415d88c6117c2308673086600c20a9c04f0c4209942e186e3000a2c743738833102630ac58885ef017a013c13286e30aba4d1461f8143827a1c72027c265009e310c132804f18d6032ca4a81ef0b8619340b080fd8c42257a027c0fd02ba032c1328be901fa0d1c31084e90dd620b402788370f6607bc81787a10c8a099403a8acb162e042e9bf8b5881fb013c065826501fa2f6c585810b02ca2d42085c4f304ca2c2c89e88370f66308c0858c2502862d42085d4bb14f62d4207ec10b0c4203f2085c0cb0b86058207ec04f03de03f4390404f83de032c13280750dc62ec4085804f172e2a8457c8b870c9a307c32c86cf0c42111c01091a1175a20b441987b50d1610149c78bae809f09945d385c3009e18840b0410b81961b8c5d881ef04ca2e745028c6b171a1934310902e8197042c0a980cb04ca2e9c0868bb28197032c0858265017a1b8c5cc82b3176a2ea40aec623009d054e0a980bc821702f408581538dc60aca0a1c2f714e1))) (q (q (ReplayFast.packedGroup 6 0x30ec41895a300ee00e40498ca7143a2264aa28ad7001a328a049c3f300ee00e433f891904ca0b640498a6f012a3274082871b0aae1b9caa2882d0eda025e9a28ad6812b000417f84e9037e1bac9ca8835106e1ffc3d9955f104224c41918429033e0a049048099017e1fca049c0390cba024c03a8ad7193a021413282d909d21bac5ef8c9718fe114c48f82a505be17042df900e8127157c6f2803880ef00e423881ef0a6e379201cc00108e22464652864700ee329c30d828d00721c2c0f7948f0a8e459c99f872f1f3a20dc21589c70f6607047c287a904d21d343ea87a7089e0d1c010866c807332941468077194e186c3238093187600e453782ff0b8e0242049cca500ee329c30d86470692025c529403982b632941468077194e186c32389c709e21bac8179471105a20cc41b8341068e1e4439387b3117a0a5456b842b290600e49bb4077aa8a01dc2388657012629bca7981ef012a025e17b8b70812b195ca798c9d194a0a3442487ab288a271a049cca5051a191c17f8ecb0f56024677889c680ef329414693f10c8e1b142178b272baa2dc2032d1cb164d018e5e08239052e32940318c9d0c960bf414289c7038651143d5806500ee556c0ea8ce319ca51aa03bc2e9164e018c64e81c30c9601dc63181ef0d8e26545b8407793364192032cceb19d23f743e481d5277a07ba031c28500c63dd4859862b17fd018e17e828505d22c9c46d8ca30ee62dc2030ca151941017e258946e80bb017410a8221214101765db90c480b7566428382ea80a708647a3404f83f625c2025c6c722dd010617e84ca801b0c0426540098996331a003c04b008e089a000ca15001a0004004882d1192001c3cc86a505b2017c6d4892c801b223c0008009105a001c3cc86cd05b21bac489838d0019001e004882d000222ac36786e70c46001a019c4f112f5002600488b90f421dc4464806100c60bdc17a82a110d62324030805f25460ad444180eb037205a2004c8ff001200cc478806500c21fac947891d0bda010435f8b41056901061f585512b36398c43f80e5056900ce50a892d0f22232402f9377111d002600387b5001223fa006c8ff09e221aa004c06500be19349694007942a24b2000c8c90002001c447400180020bfc030805f00c60a140068009048a1c1c0b687750f6247b2006c00d000100263c987af23d900060008882800f001c000806100ca017c48e888311920bfc00488ff08ae00ca004c93f0012249438c80011106232417f8007123a0184032805f0aaa0aec489845b00671fa4006c1b910d5002600088830a8a001c464929702ea1dba003c8b90002220c49f8009000e153c49287192689001e004893f124a23fc7228913000e1e8c3ed936910d5001e49f88c900c2460c00340099192018402f9293127e001e21788aa80071b148464001927e00cc000842f1172223c4648aef00c222ac18295ad0f421eaca1a40018082048c0278e0900be01940318e8100023a5c91b827480030194027805f02460024756805b000238240ac8e2b00063aa466b8cd9000e025c049809500a6126c46488b911e2501c0ba830505ee043c77a816e801301040008123009e38240ac800300ca017c75481ab1d2e017436c8009099e11a4aa88e5d1d4a162c49240098936019402f8e0902b238ac75480631d0200245fb95f302f605dc0068e5d023e3a942c5885c8013024404b806500be17842fb80091ce10176091805f00ca013c70480410002056471580031d52244c252849f1d3a3a9c7968e9900ee0174abd829280ef382402f806500c63a045fb95f302f653fcaf58d1480bb017c0328eab0b9239a202dc12300ca017c027948b127617640018ea919b2000402991af119222e448e892d03de0bdc0ae854080830004091804f000619640a2805f00ca018c7408e0901664724073871f02b238ac7548041087e18d474e86c1094a1b6448940419c120564032805f1d523dc4944863b00a624b449a91690a0e249446488f111ca0104435404f80060004091805f009e02d4059843b086e0c5c03b805b0e3e21541f286390d82050c36d86d700ba24d2027c04f00ef017c091806300063a1484b8cd50002014c49288c9117224740a182f70a7205742ec948b125a150449d404f80060004091805f0c6e013c36c86db0dae24d44c0805da266014c06f404f8002013c958805b0e3e21548ed405b8246018402f8e3f119222e418288ab05d238f2027c637009e522c0c4404f80060004091805f2a5e15f49cf899f009e05640a1891300a6336c7188e9f1d361284251892500ca23ac0ba87f90b1e232447888b9123a0bdc1fe9156809f000c000812300c2017c72589e51c82013c029c913124a158c48e404f80c2017c8d7941d259a466471f800ba092384a001c0010246018402f800b035a069c0d88e09132e38cc70e857d1c8615e424d8d030006391a005c001024610e48b98e0923921c7c293802b0d8215fc02f8065016a110421e85b9126a4a141038e7080030004091866507d64d4a000c5532be6048c4928001127623c4030805f0896391a000c0650016048c02f80011cba49e4027807700a500062a995f3036e0534091800b0002013a005c84d00a500062328553031a019402f852d1a2a019402f8e5d00ba018c74082350cb2000498b801b0b7e553c45b40018936) (ReplayFast.packedGroup 6 0x57140ca8e1728024b14332934a812300b436f82a501224a8ca2a833106dd024601686df24d20ba4057809111863b3c2d886611e5d0246009802d269a1852016c2a500522254014926905d2004c15288ed0a2a1b8404882e7040e029c016409191da0a94192802d856a0ba428a86e10a320a9402180dd099e165c70b899329ed00a60098328804f0ecc8714025891a1452009c02d004e004c19682a5004a00a419285f5006100a6009832d054a189c013802d0052024c1cc82e705c217cc1748893065a0e64ae8836e805300941968627054a00a48704025865a189c1528025002e024468d94c91c3e0b9c2f985f106dd02461968627054a0244049c0b51c3e0e5412d4091865a50f40488398805b004c1968627054a00b4a8f809309820b7a016c013005a532404980918b620242016c4bb0026009c088802d065a0e642d882a50d7617e404b878f071a4fd4a9e813e812f1e3c84c8194805b0cb40149178804f004c1968627054a0064013802b005a16f40f592ab07360e6492180b501460e3405540939a3602cc08b402d804e0cb4152809307320e5c1e2802c80a356dc0284093804e028c059843722ee24e432b923481234de4501402d805600641b994408053010c0574013812200bc01682a500520cdc00d8b0f0672269c1ce80b5040e02cc05192e524da1b6c1db85150a2e155400980ff03a2445c9844091876e024470f839707320a942dc84b881230edc0488397016649a417486270a2a145c0498aaf25f205c2049d26905d2024428a839701520e6c31382a505ce17e41008d2e8123189c15283b7097612bc1738091073202d46854091854a12ec25c85f32bb9019663e8cb515060f745c1406397a2177c5d940618142028c82940398042329c217806100c62b5c4e38b2717820084653806517fe247ca5f86d701323274650803918c64704286877925321c4437c90ab18fe32944f5810909be187c7c1406180c62b5c0308077ab2e479c1044061964e328c0fd8bc116e20c4c182908b0c1a0182031cb271782008465380630e92328c0fd867d00c1008603b802115ae01d403040218042467c0328bff142a1de40488ca0804301dc64e86e300ca2ffc0498a151942188c06586e7054a20d441b8bc1056a1d8c3d9802101d6271c63184f7038655e409c8e5114dd024e03b806517fe247c50a8ca100ea188c0658ad70dce0a944168837100e024c65286471f22453c65185ab0dbe1b0404a89a5012102561008235275d024e03b8ca100ea2b5c32c806517fe024c04a95cd0ab60d64a148bc101d6021403b8c9d14de556c2ce409598760c4432687b91945024e650806517fe02466318093178101de5e08a15194201dc65291670dc601945ff8021051a4cfc63188372af21ecc0484077942a1c6c650807703ea1cb404b4077942a328431191670dc601945ff8bc100421b9c631882d0806201c61d864d25fa1c94651406580ca2f04653862d00ee1bac41a8763138e016404a8a6f037255cc09c409580ca02545938a1519422f0401080d118c5025650a8ca100ca329c316807705721b3c08c80bd187641847d68c6280cb019404a8099ab8a2b5c3a48062812b01dc1d08ca10d8a02546528647178200e46318099082e266c8d794df14de556c0ea95a3193a0bfc67391aa8133271c02c8ca11782025465286250072318c14680771b8a36ec28585010f7a32742bc88c6812b2f04032860324661b5c01c898f18c501969098ca30c320254032842f164e07ec65085ad00ee32941e68c3b17820a3433e822715ae1e2c0c487af0123024453740658e2e0264651861900c902666518095194216b405f809915ad02fe03b865f0cca32941e68c3a81331c3c6518095194216b430c8077074236cc40687c30132329432e8c3b068a402c1e58c9d06f20dec63f88470a0a424a04ccdb3101e1e340fa949e812b271c02c8ca30c32025459382e91b9102564e38ca30caa07ec15c838110f9019603282b91dd101de4e384f909ea138c6538c9d29be31fa01cc09317fe0d1c010809900ee00e40fa862515ae02fc64e84e7012a271c02c888b038630ec1938ad0817f2ffc1a384710b86287461d836d017e31fc2008853194502fe5ff8505138e2e247624093813207d456b80bf01260d041a48c3b117a025205fc0390042472c59380bf290e31fc22a809900ee172423c87e10eca183410f8ca3297e32744e381c328f1024e03b80390042521c63f8455017e11e43ee880b0e2e024c65185ad268630ec79b864f15ae1d4c04a40bf80720084a438c7f09b2271a049c7170dae0bca010c0770072329c0498c3b0c9a0d2408680fd004202fa04cc077007202646538093187619341a4810d01fa1ee405fcc7f17fe500c6514099807211c42e180bf17fe0d1c312809914de1c5c928836d20ad02fe01c948718fe472c59380df069230ec32e80bf23962c9c38b9233194657649ed40df8072521c63f807701be48cc65185ad0c1a271c43485d081bf00e48e58b27290e31fc05fc50f193a271c6048b70813300e41a38625013202fc3ee880b0baa174432685ad1876226465140bf89a20d1c9e989c68133189438b9233236a328c59385ad03f61744407878d2426089204ac099012a329a04cc0930159025601c8a6f05fe10bc5938699194655145b8860d0da607ec30582a3060a)) (q (ReplayFast.packedGroup 6 0x4b5c03e4123851e3db4222410f80d601b4930410d89da24da082c1470242371c43c40fda1be1642079c1d519a503969d391d881bf55bc948901e81af136c8dc40d5804a4ed2055c71929be105c9b1407f9b3a194403f40a9804a20b436195450f91009616c86eb004a388c01287990d961b3464785b9122a1b243528009054a354c3608c8b26ca00cc56a8d8f138900ce15280951349009601980250e96002407f9249015901fe3258c5080670394004803308ce16ec16f40338f321b2416c86eb09a20e449d68a1501ae13c405580df01aa1a9c352872d2a3a00cc21880ad135201fc47980eb265100ce50a82d90dd6035c27880a901aa02ac07989e10902262c9a587990d9213441c893ad01be00e429d86a310b600c410094cf051a199c01982f7103d03ce32c80d481af285416c80a918f60e4405580df01aa1e643528c7101ae4fe43e88665086202148c781db0682344c403881b05b231c44808bb3015231ec37584d10d26216c018829504020bc206bc2d9015231ec63889b912022ecc1c886eb0f321a8c0148a6501ae0bdc01940d7851a0a9432382d90f321a8c40f8667056a515470c8ccd102d035616c86eb0dc603543cc86a505b21bac06b80e501be00e49fc853b17662b4c4d589b92506363ca8e40df85b21bac7ae89aa81af0b6437580d709e203f206bc0e501ae03cc05480df18f503f607280d701e602a44f080df8c96037a079c2d90dd6035c17e92b881cb1e6436582d92a361baa06fc0a90f321a8c35282d90dd600240268391103e199c42c81552a39035e16c94d50dd503564688a1500ea52d406840a981521e6416c86eb0ca603543e286cb2a35035639280a985b21bac9d08025942a02ac1c682d90dd613443cc86cb01a213cc01280a915ce01d465d40d1995e02fe03a8ade8153117426283910fea1d743498113017e02a4999857e817f16649be94a081570b640f986ea806700cc5b1409983f6178435c86bf0e6e1834709908a800300040cc409780021d32049c0012411015e0008742809b209c143828d1559011e15f80388053191c362828d1095009604c8c0e80130a94004842f056a00a4026865f008e0b8c9518f770a322f2446b954d004a4c6489582510d2a2a7a023c009009a197c01482a5056a10bc009809300ae16943998e3711ae011a049c167142a564c1f08c0f11ae02b45c98cc714962f9c5f982ff0c15015e4ce81d512da007a026c029054a002415a842f0026059c60c8b5d076201340ee8057012604fc1388a15181e306c1c180ad105a1dec42492c516822902049c0cd248a081c3328b6480af00a41528057001101360148009054a013402bc1f10cb20332026c2a500120ad407a945516ba48b400482a528aa4a8c0098029085e0ec45ae89a70a2a138432c81ff2a9900a61528009056a10bc9348013133a57140148b5d11860134951945501ea38645878095134e1454270954d20ce37fc16982030436049c8b090c4809b002421795c50052230c009899d009a011c0ea896d0a322f24810404d8026002421795c50052306c3968013085e0a9415a8c1b015a199420d8b5d0dbe16e4a7886c1012a024c018803f084500a60048029057e1b7c1f08d928053002432f934b0026571460782a5056a10bc934899d005207544b6801f08360b4c10092c5213214645e480568053002432f934b0dbe0a9415a842f00264a8ca2a80f51c3214645e48b0f005200bc1008e0d0eba505c09f954d1d6e12fc16c818105ca3012014c009054a0ad432f934b06764c5a004c42f012e002438d802900264d340268c0e80af3694093404d80260132014c09700121c6c38782a5085e004c01481f7142a303c04c8b93157619f4663404d8132306a014c605027e474ca9d801f00524a8c72685191792235caa64009812e0a9415a842f24d2004c4ce8057027e002435a86e10dbe0b5c32d88d725ce01348c9812709161452004c057012e10bc00981671522285433892e7181e14dc0558009157502ae396809880af10bc0098c1b24d20b4c009899d05b2285460780ab04da464c02b8d8c8157004c50a8c0f054a0ad416c926905a626747b68abd047a07d43a78d8c813301d455e4097885e004c14b89a318360b6450a903f181e015e0fa8abc804b004c15282b1085e0ad44ce80470a322f240128dff2a9a249c2f082d3218a4c6409380cf04da07540bf9254808f004c4ce82a5056a10bc158838d01fe145c4e181d52a9a0b4c09340258002004c4ce8519179237fcaa68927008e015c16982cf218a049c77d80cf0f7a076433f81a7086a25d2009c02500260352016c1f5198100a650a8090804b00b400980250dbe00a493482d3276d00a615282b1004a004c01682d32aaa0ccc01481d3015d009621782a5004a0ad2013c9e317b206e45414025812e2854437802d00260a9401282db05a60cc486e8dc903a6009a012c02d0026009416890d8804b00b406b8097142a21bc00982a5013243746e482dd0766044c012860e813300b450a8013054a0b5c19881d30651025e0578043005a0a948e58a1511ae025c07f924306da1b8416b9590812f004c50a861481270cc49628e1681234a444a1807512a500b693482e900260a9401686df0eba02441988093056a010c1b792a3091a4b14035806701360294a9e81d1047a049c42840938662) (q (ReplayFast.packedGroup 6 0x278c6b08c7c832b2f64541803916de14fc0ca85571bca332401489e2832b2a0c01c8bd9196a4a445c1814107ee2cec004803f18fa200c4f1415f808205f41a18a15189504b66ac851d1bb5049ea5f8c8e822f00240d04107807e002206fc03f05f6278c08380df0ac226bc0f781d5010e07849488bd90392345c6b940df820e278c01f80272086227c0ea80df007e278c5ec85b503de49f408b8aed25762d041f1846d1242531a08bc6c528c9041e4f1803f020e009c2c2889f03aa1c7494880df22960a5c5558fe6820f00fc93e82fb0ac2041c0f7808703c24a441648cc8820f332430f819513c628440938e2526ce069c90f928d022d021e013803f020e274404381cf1969021e2e180bd2ab2021a083c027234e075421795592b42041a08bc6571029009e01f8027022e04b44bd8b752086168c0db815f05b200944bb882d106e1f643d982ab03a206cc50f8f85141d07465d98f8516bd06ce9b480ed0a922d9c38194c282bf0bec93e8b6116d228840af8b7e825b045c01f86ff03a20bec4f18cb52086168c0db812d176606cc5ea412d85f604b49018322825b278c3d587d9025a32520e8c027004a20b441b87b303a2251c4e886ff007e410c2d181b703a62ecc4a4922b130d074e7c289e083a3009c01288370f6620b416c803f039e410c2d181b703a219dc0e9929d0645074e5d98bb91456191c47d41d1a086168c0db8025105a1f640e88bb326d228e20e8c4e50d9a0bdc0e88ec123f631ea0e8d1fb1501073e012882d0fb231ac642936914f106ce5dd815f146d04b663e93691505045e21780278b8602f401380390aa214bc04390bb2b420754189810782a22742043c313020d009e0138313039e42ec0ea95a1022d009e28d803f0626021c01390bb18d60754a7f84fb2b4203b4784812d1dc9009e18989e305d615bc0138fed21a23c14a308cbc810f0c4cacc80872176041e4f182eb0ade5482043d59906260754ad08106807f021c01f4117ab46400a083c15129fd032e36a8f3c807f0d6c13e924903a200fc08b80cb0366041a08bc1d1036609f401c803f06b2156c9248c9b13c6354cab78cb5192a137c64a81d30c8a19944fc81170d8a33020e9d45f0fca20ec0dd8a0a83a30d647eb86bf007e53020d9c03f11ba550c01f924904fa15e40d981cf8626073a0d9c1b32add073e175856f21a506ce0658292822f1bf43e487fb196a46fc54141078042260a048cfcd1f0e14747e4403f807e19941ac8091007e1994ac680830ab60d64aae9429020e00cc248410781f20a942428b0e807f00fc043c3590a1a0f6201fc3590ab6195c20c83e92b1a55740438107007e4804048408786b2021c24283d8810f021c32b855b06b2093c422871d297602460d983d4810f0244abc855b06b2125c231865708325574ac683e9039e492404382371112048a043c6b70032079c043809f022d02461ac855b0cae1064aae958d07d200fc3a781d10f3a3f5c900931901fe502c77780910955074632b958d007e0d642ad84192aba0fa40e792490d6e44e40f39579007e021c4148117822e1a6a0e7c6bf278e00fc08341b386b2156c924930a822f4be408b8463092d06160d1818483631aec1b341ada0121b9a0d5c5510071068650a817a833f0a141468ac68333310ca578aca82f71b8c02081710c4209940bd836d02fa0bac86b417d8eb201020bdc17120be02f20bcc6cf15fd05d60108b3282e31b8c02082eb13ae0c346b74015802a145a055d4bf015505be27a804082d307d413c40c386820d14061804082cf002400841618dbe4804a7880e703150576224804082a70d1c020414b869252c40ef40b983ea54ca049c4290125008615c80bd17a20ae405e802102ca2dea010c2b9017a052c0a98a7d015a48ec2dc82b9214e52ec33780b907d632bc01081bf17ca57946454153857202f465d414b8d9e0ae405e86e7106e1ecc0a594b32329052e36782b9017a1b9c41687a119760a3465f94bb045644d45bd41439aa6002208ec45115f503be119826b243103762a98665010a0f9c1a684208133278c020800900b254a41898dbc808303745268b95023a050c0208603183203bc60780990e32052c38a8537133a059c014411d8286105c0a194df0131037604c814b29e6050a04cc009172a01040a187490132047460786c51612306414686472baa2d3a04cc0990a6e07bca3d80dc823b0104077c14b1d9d02666038041149a026450a8c0e813306fc04c85450286059c00187491831000e7c287b3000503760a191af01fe267420b811d04dd01060208c1481330bfc5ca404180122e5450a8c0f0d8a054c0b38b09169e1ab43238c190012050c02083130e2e058430685e1029603bc0ae81fb01321ddc15a84170db20374261908a81bb341c128803f046a037467f869c82c300247094041942a01020aec009161101060a98c0f172a059c0208abc82b307ec77e41538bc2002429b814b02861ddc20b871525ba1bc40f78c07235a30da0a6c6f30df61b6420b414b829a050c38995f31832052c1468b948297053433180091c26050c38995f31832303c30f86c50cca19145ca8be9169e0bdcae9814b0a7a151c78e803912ce2fd20a6cabd0caa194c60789a3052e07d40048e13062640e20a5c16717d21f2c6034143942a306c0048160827b0974064809280fb) (ReplayFast.packedGroup 6 0xa9401288370f6620b43ec86df0b7219e436080950172009c00b801b28aa020c218835d08de0ad49348d0703de09fc04484bd021a29445d9890b2b460c8a013c01304ca0a9433280370dbe16e43608095203a009c00985b9022e199401b80bf0dc600fc15286df0d82025405c87f6817f155c1f492d4804f004c33286e317da045c13282a5006e1b7c2dc86c1012a02e42bc803f03de00e437e82d903c2144c01382ab2b46530c6ab80fc81730f8c7bd408d8aa22eac235959b25761d1c2ed9281234e1ad405a8d0b05cd01d611a8daa80af156ca0440498a5a00e2009c08d017e188c05c802510661c9c009918101a1004e05c8025106e1ecc41987270f16023403a8585002601241f981170742188c05f8aef009a572419182690322034489b842b018e015c22740d18172009441687d9100e0a94046864f00ea16140098049022e00fc3118aef170231ec4f0901111c607dc278847301a200e2060c897007102fe04680750172030401c80bf004a20b440381171eba1ba205fc0c1007202fc05c8025105a1f643718bbd022e0a9401f898917661154068d189068211f2060c0bf0172004c57785c30406085205fc08d00ea161400980488173004c04680750b0a09940244093850655f2046c01315de1b8c3618117113a2a6c0468585000a00944168835106e22a43ff87b3155a2b2c01f81ef10921f24049864517da27da046caad1536045c1d080130c462bbc575804d15be2234323804907e6099401f8025106620dc4b594d50e4e1ecc0e08865135a0a547c28307006b10ac64680968027004c01a858500ea2a6c00980350b0a01d44fd8013006a16140468117017a009441b87b3106a1ffc03a867f15de2ab4049c5450742161437181bf111a0664191831f007e0a04145830915a62344498809303b1004e1298075113a004c05c80bf15de0a9495180750b861b0c060401384a601d44488a9b04a601d455685c315de02e4129807501a20fcc32980bf0fd61f6433f80d7002600e408b82a525460204a6a81ef15a60be49348a510569004e4468025106e1ecc41a87ff05b219fc29c896b09ee4abc11894450386164418485650025035e1f9802510561f8c16c86b70d6a1b8436f874715aa2b9c01c950117ca12a4898845b01ae386c0e2842706fa0f7a060d5e304021f2205fc82d004a02e61298004809300d40248073004a20dc3d988330e4e1e2c4168623054a02e45d9897d174d02e631180b918a225f463d40b9822e0e8405c8acb0512460489b8d6504ce10ac063844f04d2064402bc7cf000e015a05ccaef12fa272c569804d02d101ce0ef81168093188c37185c302f623745778049105a1bac37394d50d4a1a8c03981548093012437182eb15de1b0c14b80730f920134675407381165452024c64f0c8e094c5754035817e045c0ff80bd004a20b440382d9027a012401a89e9036640449689396806b01242e1802115de27ec05e8025106e1ecc419878b105a1e4440382d90c9e07d480894351b6647b414280b926ee246c2e782790486088c01a80c100e616bc131873f03f9012605e8025106e1ecc41682d9044a012405e813d044e15245694227913a00944168aef0b861b0c3e48ad32bc64b5c56a9531231108965d98549155a06ce012882d11c62d2209ec13d2a8a02f4012882d15de1f449fb89fa827b00e405e8025105a201c57785c3027a085439286e8827b00e429f9545017a009441687eb105e2bbc2e1876d036602a454d95e315d62b4c0a0928f07b6466a009c01302790856af381f71765083e56280a8840700fc08b41ff807e02b20fbc51b0a7602a20cfc4bd088a0b7a08cc117007e1b92045c6230b860ae4367811902f6001405e81f70ab23794373882d106e201c3d981ff01162b142ea8203041e0d245498063033e0c72107c97304760c745d94203857208341a4950e83ff170c37186230d9e046415c817b000a02f4373882d100e1e8441b87b303ee19640ef82b9062607fc175904083ff0ae410682030c9a3e620fbc6cf0c460ae437180bd000a15646f286e7106e1ecc4158797105a1e8408c81f52af207fc32c81f7041a080c889876884072d649bf8ba683ef1b8c15c94c105421b3c373882b0f2e0c4c16181f71f1230e20ffc2b929820a84189829712060b0c0fb82eb1531077615c80bd000a05ec08c8b5903ba077c5b181e7a22625ea0efc50920c90776314954a8343077c15c81a103ce541415c81a10d9e07fc0ee9135045655fc333841504032b2c2a38ad283bb1e843d581dc83ff0ae46f441e783de1b3c3198fd3144e4b5c3d1882f23420d544de41a196c6151c5ac826516f60d6c0d041df8d9e186c37388370f660ae413281dd8e1607742a38a7116b107765388b6283b747cc95888ba83b313a42c8410d89a2043402087f50722394a0ebc3430081074e15c877683a3497c8ce41cf81da4da426c93ce83931dac01c41b38d8a1d8200acbd9002a06cc0e48cb4802b00540e4c3e10311005600a85ed0071005600a8bd903920bdc5c14015810a00fc07f80151cb1072665a853917b231f4195877d0f560c8c13f922280270e8400941b38386278a0caca83032a452c0d9871d00fa325465a8b8317b2278c6048b3b001200fc28980de83672e0c93e83eb17b20bfc332927b0eb6325466492030c8e1a1459d8009007e))))) (q (q (q (ReplayFast.packedGroup 6 0x218c1ed81ef00e9015e08b803f0cae00cc04385b90dbe1b0401288330e4e0b6450a8005010602fc02b85b90e62218c903846f01c6048a041ca15000a00cc01288330e4e0b642dc808300ae2412041c117007e07bc01980870b721b7c3608453004a20b43f58a15000a00e490382930a3e0f6c13b4075815200e202bc66715ca107465f4033810e16e436f86c10cb21eec04586790066118c01f8e4f0eba06f40418056806700cc04a808b010e285408b800507c2155c3dd86590b721b7c36082d9017e10c403a846f016256bc48b809c81631eec2dc808502c101d603a80b88067285404385b90dbe1b043dd80050065022e3dd80870b721b7c3608a15000a022c0588033806626f2045ca150f7616e436f86c1000a00cc0458c2081631eec2dc86df0d82009441687d9142a00140199269056a2944638409da966549c2408cbe812b021c2dc86df0d82114c0128a15000a027405881ef08a202f4045c5b90dbe1b0423687bb012a022c91f40bd906a1ffc41687eb000a00e4149851f07b6429c6578c4b1df232fa058c7bb0b721b7c01986c081530a4c28f409d810e28543dd86590b721b7c3608453004a20d43ff882d0fd600143718117012a00cc05c81ef08a200e4149851f07b6429c5f68caf17a2557c53e40878b721b7c3608a15000a224c9c58087021e027408b8095134e10c4a2a892b12a624ca04fc5b9021e028405882330acd02762dc8893271600e450a80052b5e021c04e82d9142a00146578c7115ca14ec3928bd12a3a32fc17e84812a4d02762c28657004a20dc3d98a15000a1b8c08b940317da2f4465f89e7277e29f2043c5b9112628540028087013a045ca01803518e2312c57289fd197d00d650a8034813b16e49c5809c810f16e49c58087013b1eec33989a7011751540564087942a16e4449938b000a1c946108ac5152e02a203ec3b70081015627486eb106a1ffc3b1882d0fb215140029033037621c407693d326d2125409c8d9708f610a402a819d08b20d2c2b587f10f6d00d60028cae802f00146578005038647b45724013813a00e2002c017000a1b9408b40058c46001400b80350026022c57b4013800a00d40098659002e2c5c36786e7105a20dc3d087b30215001601a86e300fa00142a386231f8a0bdc0bc86e7105a0d242a3864d2ae6097a002c07d0c4600d45d982f70dfe193405e8013000a0b8c36181ad105a20bc3e4909f00722c6c0d08c7a80fb00d405e8013000a0b8c2e1807d03ba2bc203ec62303cd00d600b8087006a027c5ac40358dfe021c03e8025106e1ecc4198727105a005c361908f019a0bdc3e495030a8e54e44778093135213c40e0811707420a544c687a9006a51c2066c08705b2005c5d391131315027e012882d0fb2201c16c86e32ae61aba043c0171852021c04f8013004a01f4361882f213e00e41529455022e19645ae80d70bc24b7c1a082b512aa033491681f103ca4c5a06bc09f004a01f4361882f213e00e463b82a5002651545ae8955247e0254705409f802e02b203ec013002e02b42168025105a1f6416c82a5056a51544aa80eb00fa07bc04f897d10e6064c23d845318621b849a8409f802e0a9400982b501d60b6403e81ef23e200944168bb318d62d8c17b88a91851021eace8bb280fb0b8c0564061813e0182011c0dd046a18cc018401b9eba00e200bc0230036005c08b803f00260f84371851303c2462401c88bd03de09941528025105a1f6441b82d90cca0ad40758d05010e0f4c5d9859d06f212a452d4023822e005c00d9091231200e400988bd07c200fc1328025106e1ecc41687d90dc6500c01183e501ae01f45d9897f2ae6341206bc03f0dc20a9415a8787244e18e4a78407d8dc20a9413f82912422044c03e8303145a0b9a03ec31d06420bdc50d89468047004c08b8265002e006c84894030dc2462401c88bd007e0a9401288370f6620b43ec86650832003c041802300fa09fc148824b056a509476880eb040e044468282e71766242c9af407d8e22401a011c11707c200fc0f9401b822e005c00983e1007e09943718341003601f401c808d0656009441687d900462402046c34d06ba00fc046855f010a458c6bf80d1a62e559c8f3408d81b2040c6bf401b822e0d341ae8013002e0f8401f82652566006c2a883eb00ea4c9c30b814f0119006e01c8117068200fc1328025105a1f640118bb3022e005c00982650682009441687d90072008c00d83db028a0f8401f8c6b106a1ffc62f93c514c9006e1f08117007e31ac01c8025105a1fac8988c5e802f045c01f801304ca0094416880705b219943718037002e006c068802701ae03f4119810d06820d7409e83e507d6103420891630e3a05a40aa81cd263505a64df8c1313bd0556aa28039022e00fc1328025105a1f64011890b0fa2530c64f413d8026199408b803f04ca0a94012882d0fb2201c16c863b0d7616ac6898c5b056a062443f8c9e821b45442d38c17007e07540f08513107103f633280d1033618fc1ea86650822095206bc271007e009ca86813e81a300fc3bd9031069a02fc28983d08037004c08b803f0036009e0c49424803709940098665006e045c1178017003600c408886e1054a169417381db011204fa00dc66501060d742d28d0704aa255c04483171a52067a00bc0130cca00dc08b803f04ca) (ReplayFast.packedGroup 6 0x419581e727da3e7c0eb80eb06a2005ca3580ee83cf19442ec801683cb009c19593f283bf015417b807283bb14ec36386fd039629b48a641db85fa01ca0ecc06d029d072e29d9154835306a4929407580ea0a3403c4185805a005a0a4ce011b12358a050c35f001206141ab836b06be052405083872051028636b85b1003a0e5c63380b50141061624183a482931b5c9db91eb0b621d142bb870f28361b02074c85b029206140744049823e01220e2d3b30569070602b802500e2005a0dec005023e124a0daccc3297a1b6c0da8b350c3e2cba0dac6130c1a2cc2020c3a3008106ce1d6804083630ea402041ad875e01020d0c3b30081067e1dd8040833b0f1c020419b876a01020ccc3bf008106561e1804080b3016402041938c3201020c8c625008105ee1dc804082f30e9c0204175878201020b8c4ef008105a6226804082cb139c02041618c5601020adc51b08dd055e28d857e82ab146c0ab40398a6200e20a7c5330071052e1f58038827b15c401c41398ada00e2091c5530071047e2a78038823b153401c411988ca00e208bc1b11165024e17b8092822719340a540e5aaa60392088c2f70ee5043e0758642820f1bbc4b040a18dea342a03dc0a100f5036607680ee819b045c0668111007e0046004801101310336088810f0232041c06c8111021e13f40668f5d24ad041e088810f1572117427e836511ce0d5c26380cc81b3045c088810f0232044401f8041020e037408787070da2285400080d90cba005c01a93130cce00b42f540d981b2044a08cc32f0225041e0838117804a152c02b4107820e044e01c853f0049041e08782bf01b3041c1898095022200fc087832f0a6e237c02080d900c2285430890f0820f041c088c0250a92009a087c0330a8a0092086c01f07920434095811f1a72084c69d410d86fe087c75c410b836a010203ec3d900f9040e2238040818b1344a2d80c481fb3bc407740018002330200ac001002903c600081948133000404c40df8002037a016c00100590196000806481df00044f140e380024a4206ec001198d0366000873c81af000445840d580021e12066c00114ad031e00082fa817f00044fc40bd8002177205cc001189102de0008c2e8163000440840ad800249f2054c0011555027e0009202813b00045644095800254a2045c0011281021e000893c81070004613407980022e9203ac001189d01ce0008bd880c3000466440578002314a02ac001170500d60008c948067000465a4027800231f2012c0011505008e0008c788043000459d401780022bb2002c45f0071000650a8005002e046463884e90b0a07bc0108cbb249a20b43ec892f0046000432c86e30cea03ac07d80f51efa11ec9168c8b08a60b7c4ed82eb0ad1005e0118005195e01cc0028023004232ec00b882b0f2e2dec0008caf17a23b9c59982a528aa20dc3d982e3197e26340db82f70d962b84240951d1d12541401383892601005e00080230042001492680d519520b8cadc40078cb217048f3823501de34f2000c005142a00040108cbb16662dec0b28bd08003285401180010ca650cc01288370f6600145e8801713ad000650a80010232001454b9505011500060028a1500421b8c08c8025106e1ecc419878b05b2008c0ad83f30cae045c8ac83a1152e0a5c1de8bed000e16148608033137a43142cf85971fd243240638429089e1f3c3e980010efe072c18e830716f500ce08b865700461b8c08c8a1517da00141de829705b2140ca8e90c4804702b401983e1022e00fc1f9802305b20e840028a1518e229f44eb8055195d00ce0028a150046045c01f8025105a0b646388cbf14fa275c24094b311f5008e50a8022804300d40568a15000a00cc0b8805700c20aa435c86bf00420e4428194cc80c300cc37194c080432854002803302e2015c392952303be26f40108a15000a00cc0b8805703be285401a80052a09015e50a8005006605c402b83910dc61d14a604057806a2854002803302e21b9450a800500661b8c08e81ef2a46107c010c035004228540028ac515c22a5c7444035942a001401981710cae16e408780210dc6008c040933b2981008602b8021142a001401983110ce6018448380350cb216e4747863a80c316e413982050cf60c3a01ac6670069015e010803306262854002890702e21b8c01f80230ea6021402b871d297619bc853940310be09cc2ff829307fe04742bc90f880af021404f87bb0cb21c94030829d04ad008e002817480431eec50a8005006605c42dc80210ed60f8c011814e804328540198005120e0084333866f006b001465f8b7b17a248ec92382f71acd008650a800500661eec32c81710b72479c187863b045609cc1f780350dba17fc02b872500ea0084078845128ea2dea03ac0051665015e0198a15006a1adc00281750b72196431d83ed07de0c3c11991e70f761b8c2a993c10e3a07346e780b700f24f5a01ac5b900660c3c13985fc80670a940198a15010e015c03a8083000a320401a800518962b948368cbe811700145628025105a1b0c57087c88107285403a803300ae16e436f8005022e2b14012882d0d862b8454b87c90106077ca824083800a020c2fd866a8107001481a8c33041d01d601988a280af021c2dc86df0d82114c012882d0fd628540028117007e015c33790a70e4a)) (q (ReplayFast.packedGroup 6 0x1a5c1eb843f1f65008e306890680430a5c026903e803b137c2b1901e802f057483f4015885e0002009c013002a1c4c43b848f001a2d140b3401580021244388800d0de61b5c1ec810a802716646058711001a004600086f30dae042a000ca150001001e03481d8800300ec00a8027009200cc00a8025018e0334000803b00ae1934003800d006a004403986c5015a015441e91972aea047c00280170026124407580c500da05aa00bc007003a005c02a8015004a0124019800d006a033400086c5018e00ec02b864d015a20f48cb9575000a047c03981c704fe210c3e687750cbe0d049ac9191017e102200ec0150092038c012803b00ae08e4038801d0472061400a804901c600cc01280c7019a000401d80570c9a021c03986c5108620fc3ba87cd00422a542bd84430045012600a8025018e0334000803b00ae193400880730d8a001c024884f036e02b402a8843107e1dd40258017030a01c412382ef02d9012e00395930093005401d8026808f45d400d40118022001a01dc007007e00460068010802b001c9de800d002a059a01bd3bd005b00340b3402780e6009406380b900021b1406680ad0e1a1ecc07781b9013e0c8a011c6c5208a091c7a88841019216bc0cb4021804a005c02b8071030a01cc00086c5000e030c071801d050a3d4200ec0070dfa047c002936101e5006e0028048802b55e4003c02d00c2009c003802500e6035c05691410f560a3407e40078042001c03980d7005a005401380570036005c14481db0a8e1b1c04581df015a0154391804b04f6210c3d9879510161f7c13381b7003a202412482ef00de063407780eb01f603d40899337245a000401a81dd01bd0076003802101ae00b40138057003628540c2401b80e6015405682f700961ecc049827b0e4e151c3638087013e006c3d48f8520fe1a3c21580970f4e539c336860b0001001e32b802d002a001c0ef803717da06240048657010232b490086790b721b7c62e867b039a450c6dc875d0722056c0a5801d24c20f3c03d8951027a168a003c0090cae2fb40408cad006e077c4228a1500460214003937b263648842cd81171f65008e66180a9052e061481f4021805a018200ac055002a01ca00dc61f0bb2000200ac021002a00ec15182f703de025401680ef05d6008c04180750a76006a011c0ef03de00b42a3853d00460a3400dc09903a6074400d80b680770c4c04a802d01ae0bac67a809f2ba500561898095005a035c01d801501520a5c2c1403b8626025401681ef007619942ec887705d6535c8c788c321a900ee01680a9004e14ec088878101ba08ac2dc81c8805b0154016804705c6011c01d802d142a00040568073004e0054195805705ee1e7a023c03b142a356c00080c7015a035c06688430fbe009c0128457028203640e58b4300ca25147cf83db036e0d0406a84d10a4100ee50a8001004e1b1c016804703de02b432f80d7007601ccad98020807700ec01680470012030406382f70162077ca0f8079011a0342060c03b0d8e00b402381ef015a035c412880b0cbe015c0a5801d214e0d0443a80dc8163031c17b88bd00f100ee060802d0a8e1b1c05680d7069201cc17b827b0096210c40587a50fbe21d406e94bb045600ec89a8020807716e40238009054a500c36f86c103c200ea016c0f107c207bc03980f10162035c00b80270d8e0a1408c90a72976052c11586fd229a4d340164119802e07bc05880dd1eee000405684ca82030f840f740f181e2005c0128057004e1b1c0398285015a28540168f5081e302c402b8017004e151c7bb8001005a035401380d703be11d46f2832a81bf046416f40d781ae015c32680c081af035c50a8001002a03c2068c1e101be157c3a98085283e32b40a288bd01a20f6c0a5834122b6062a06fc51301bd03e61a0801c81af2854000864f002d030650a8000817f04ec1ed814e80db04ec2b080c0803b06ac0a58418801b0034036801d012a0c4c07782eb00b236f204ecfc1224e147488f400d9aa6003406b800d003a0e440b1400d80da1de400084ff01ba46b404e8705001902760368779030a01b427f91ad019a000406e85ad007e1de404e80bf01f22ae4ac7813906821bf442040f989fe46b4036800101ba16b401f8779013a04041a080f88203174c40787b3002e01cc07191ec81f301b427f91ad019a000406e85ad007e1de404e845d0922047c37e860d1f75035e27f801d08ba08fa05fc0bf09fe007422e823f017e01b43bc803f09fe03746a98001198646b4ae580d7001b033400b800d0049035e0e08cdc817f13fc22e94b7222a1d2c036801d168e330c47440bd834e055a057cdf10a3a37e2036c6d9003a11748d7806d015e537c3bc948703aa0a5c39b8668815f01b4280801d0db222844c8845d017a0cb4057912e80db01b405ec89b283101b6280801d0db222844c8839508ba03e4080848f280a01a403680a5264613248c5921c815f02cc3c1952a803b050c2178001071a00245bb80af085e02fc01f809d2b9603ac00e858503aa02f400b401d871a10bc0c280090dc202bc21780f9054a007408f8deb066200cc04581a8803b00245bb845d071a02bc080842f019a00fc04e80f90dfa0b7c2d58fbb003a382c06b41cb8d8e072a0efc1230aba009c22b86c700e61564019855f00ae077c37e853703ca) (q (ReplayFast.packedGroup 6 0x1ee01d801f0176047a01ac03500f5030e6ee910f033643fa05dc0c302cd02ae06680ce80f32ecc0a981d7173d01be00f8135008f007c056803b014602dc38780ab001a042c0238161032201bc65589d502de01646fb4047801a37ec89181a10332016488c910f190601e402340ab8076028c05b80ab017637ec89181a1033244648878139865a42640438880817705844f040ab80b2006c6fb4075887a0146008800d073e47542308490803f01d400f8050804307d40104075815a007c50a8d8700ea09b405580c11bf6005413991e9273a0c4c01781eb017637446ee85c9120d02ae00a8dac800302ac0004135829a0002096c7490001049e2e28000824b266c000411f91960002083c107000104764ae8000823312740004117943a0002089d0470001040eaf9800081fb569c00040fba97a000207cd4df000103d6840800081e752b400040f1a97e0002077d48700010396a45800081c7440400040dfa5d6000206ed2250001036e8e0800081b348cc00040d7a366000206ac50f000103462838000819f1bcc00040cd8e320002064c6ef0001031e3768000818b1b6c00040c38db20002060c6d7000102fe2868000816f1c5c00040a38de20002042c50b000101d66c38db5043a37ea028c0371b0d007e00f8037205608648314027800245c405a80a3031e10fc18d401f816e007c860821f2075007e000801f015a00ec13680151b5a09cc8f486d7297e0064015802f0b7a470c50a80bb07b2134437885070a1a016c013805102b607bc0f195a1041a048c99b87150fb251dc3aa87fb019e4abc042806300e902ee0008487257e562c9c1855f29020a5a00fc0150ed20c4c00f40b980024894a6c40b78442086c83140b38c2602be00094df024d02b67908d31043e3bca02bc0cf01c9014600a8313003e374201bc037213a087c6cc403784264eea00fd04b043e43da00dc17102de31aa00bc1ef0012015c00b8c7b13c2006c0af805903aa1ef46ee8db506da1764026401782c2020c67e8cfb131626a400b82f712f5006e4f08bd700b2070c6b84007806e0144000811f000a028424880a9069e00fc60581bd000e02bc05694212b4602c4387801b0dae07b4018801f01b617e200dc00d24ce006a058c001023e0014248834f001a17144a7801b9302006a057c001001a02ca056c0a107ae02a2023c00d1906011a028c001001a0144395809e80a300dc0548001002a02840de800d2b32047c0028491007e4dd4056804d052e02bc05880510167075438c94bf129902c64b581f513ad02be81e8e651e7e35f49f2812912b102b608f809c8153003404f40a180020034286809f82ce00ea01bc00101fe06f42868036813b4ba4000405580aa1a24618809998122d6202ac0551925002650a8caf0322002418995a113a2025e02c8dd6812b05c46e94029802a2c6c5d9809518d600a44dc8c0916c502560008015163600a424d8bb305fe00ec0b389b9297e06e4084868d041a0b043cd87ad0f520c8463d827f050a4a9c56940498002198c38c803b02ce143c970401782c2192400b4029805207bc29f809718bd00a60148a1518e100a65d98049012a31ac62f89b9012e1bf40144049812a31ac62f800100920ba4282809700022ecc58d8c7b246631dc6208b62812f00042828719023a04e42d04095812a191c5d981bf05fe000c7c2861f10461bf435587ab0896201c6148d130cae03e204acbb3037e1614000803b05d2317c63d948703aa26e41898059041a35b2049c16100b234d2046c1531735022e579810916d5021e021836e810b406c6fd81251efd020e02c81611bf502060b0819113a901c68318d8702ea415201ac17500690106020819d02f606cc6ec404180e2378c0208dec80f744640d88dfa80f301b489340759bba087c82a407380e601d403c807b02ea02bc6af407ba20e14747db4079833a05ec096407580ea06740bd8de080eb37e40ba910c80e705247dc819f013901c60cf81ad220901be00080a12701012e4e4861f139900ee934803b03d215a201dc03b2b9e15a201dc04b0ad209b401d406da0e22742034c98b051a2782032d40f1659018662681fb162d012e00a8a150095015e081816918a1012e483804b0322372402c87688097012c15b405598122e02025c001290a078c02495a1060603ac025805501fe1da4acc820d09b23df43eb87e10f2e1d9402b806115fe070c7fd8af324f235ea030c00100c2241a02bc1091ea63d8c0998135038608645a482ed01950156000948500925684938806500d2015402b40698002078c48380490046187c48686030ed256640ea80f7294901960009271120e0124ad0805500ae0186011861f121a180c59c4057809207547fd405583761da2025c2730ad10126000871922ca0004055800100120c4c37b80490a16419405d91bb00122f343b480591b81012600080090dee01241068bcd0ed201646e094c91b7e054c50a89068093002418991ba807736f4820821b216100d60bc8de6806705cc0ea40278d7612149fe40258002141ca62401380225664a3784928023000438886f30d6e1bec2ae8025002615540ea86db0dae047c2ad800d00220f5c1ec8fb3091e02d405180b3087e0a6c08d82412b460754244833f138227340ea8563003a129c80c402580021c440a680010e221bcc36b800d0e26) (ReplayFast.packedGroup 6 0x4e50a8013052e2ab45e8804d0185004e14b8007142a0134002801318e21b1400e4013800a07bc00a86c7003a32bc5728b3309d6070c32582fd002601fc0688c8a803b00140f780150c8e187c81f81f5151a575454d4007852e013400340138212115426c8f9f19e6338402d8cde80230054189800d052e08b2006d4e117ad001e02c81611b75001600a80050b0a001c00680a1013e004496481d4800f0014003800d0b0a00aa003c0a9017e001418985870026001400681e30ac6001a009c0a9000a0c4c01b876901520c4c002800d017e004c0de9599006e078c26f8051203d004e05480bf000a0c4c2c3800d015202fc01f8013000a078c26f801d00a33e040e190650b6d00fe054800506261da401bc0bf0b0d008645688ae8013323c4ee8b3716fa30245e94005801256840108009000a5682004c00d001200dc0108c84806f00340028c84801300dc0048005810a003c2aa80050b4201d4006809f00220f5201bc02100130034004802b8912001a004c005001a027c050801316ea1bfc189808f0162116c8328b2d03f20a8c002800d00122cb46a980db007e525c6578cb1188602f47164021800a155404285a8800b00cc05483d700660014028800d002a02dc0c7806f027d00160548d53002a033405b870f001e0e3c002806b00ce026c05280a723ae21dc9968f5f019212aa002c0a9071e0e2c007803f1aa6005438880cd006e02dc019800d01760a5c85580c700560a9c360800509124bd478892c918b2008413981550192024406c821d1fc23f8c72a8eeb1fb50366244902307f6042a064c297026208f44a14021852e003c255813112a600844a140c781521c4401984992a32071205dc0a9071600fc388870f006655e405d8d2f28a502ee00c95f0804f0cb401340b5a11636b411640ad807201b439985d9041215ca04ac0590129028e10b88d300631da410684eb2b4100460188361069e00440ea94e91afd0046018801109261adc07d4031869e00340078031073e499c08993a6807702ec01d4073a66a00ea02dc05b007501be105803a80db047c01d4065820e00ea031c0e10075017e6c1803a8073032401d4037818e00ea01ac2af007500ce051803a80631a7c054401f802a0c4a007c03b142a00c405184d1036e00040ea9553001e464c00f87130a6e15742af812302ee1a8400a80b515de00cc06890db006a47fc03940338dfa2b1402f80330f9200e422b87ab2b4200dc5ce93f31785017e36286c718e100e637e8ac500664d6c22b931f00ca01b402a8062803f005400f403587aa00d2019cbb304764c3200fc03b001e00c4000955303aa285405184d101820494a0f805f04e6081400c802b005e16f41538dcd056a1c54075817f0066191400f803901a212e4056403988a648a40f7806f2aa6464c9d394ef02b600e407a80d90dfe22744bd808b11b103661168903041a241c11e8f9f0c3e4492029c147020a0484110805280bf0004aa9800f232604fa007c03b0062049401d80310002028c0ea80c1274e0054037875301ce4c0c07487bd142a0ddc06c85b9268a196432086c1030209cc02f800f042d03a601d80310002075406093a7002a01bc051875301ce515450a837701b223e432f86a10302048c2eb953b1a1e53a40d180e91e1e003c07f83f51412042e9f58c4281ff01b450440e78076075415794e901ce4f74852812d0f79039e00a87450726039a06cc0c101b20cd43a2833c81b34bd40919344808f011c06c817b033e375a06ccdd102ea43da023d0e51b960674875400f801e1da41fa95128063011c06080cf019a1c3c06c81d50f7a00c40bf82568063030406780cd01b21ef400a955303aa011c01e82050b721804852803113b2039e1c5809e8063011c06080cf019a07542dc803d2b8a12d438893dd181a205c6e68031013e039c9b58e06808f011c06080cf019a075407f80c1019e011c3888e28817b14e429e8c4280ff33c4679930c80e303340ea871100e1011e0238bb30182033c0668387017a0364aa98299002a01fc5eb80c1019e03340378287021626142758907216d042e14380c383ea187c81f407f80de256c5528aa909d6187c48190fa808f030406780cd070e03640f781b7008e2b4c17e91ed0f5631c463d8be103ea187c98e40478182033c02380cd017a0364aa98299002a01bc0f781b715de0304067838701b201fc08586c7009a030c986410ba1de13ac57586470d0e0ef4862407f8d8e036414283230f56030c3e493f70c9601fc9418cbe818733cc67784eb0ed102f606c80c1019e033400a81ef036e31ac36380bd165a2b7c659864b132a2dd205ec0c1019e03345e54047802a030406c80cf052e0334037804d017a011c85c8195216902f66db90bf033a431205ad3a70179010606a80bf18d500d60208034815b229402040878246040a03dc08925fd01c6917943a80df47340d2402980522992023c11d02ca083201bc999064100b60148a62803f00ec00f802d008e00ec00f80bb015a00dc1578331010d00de00f807b00de144402380ad006a12bc01d8035055e01c42fc8036806b00d4061406f80f601ba023c07b008e00ec00f80bb019e00ec056801f021604d41cd800d027200ec056801f021604d41cd84af073202d416a803700e104d605d82af24d9042e01d80bb006a030c2468a152669)))) (q (q (ReplayFast.packedGroup 6 0x2434000865d00922774012ca15003e016404a803500ca07540c889531ad9003600a8025004e064c006803513c1009e50a8015032600ac0a98027142a064c015865d002a012401a897b12b225c472f858912d605040d58102806b007c04b402b803e0054483809713ad009e3b4805902e201dc16680e524e1009600c865d009200a200bc027006a285400a80530042009400b802b00e219344024035804e005450a8045006a008c3b4800b00b2378a01aca15008a007c0c9803502a643aa01ac193003e005401b8045003e00544b78b1300b2075c6e54027802a243400f80270076285402c8035008a229c6e54027802a243400f8a15008a009c6e5805913b9009e0eb8054802300440134005800a028a018c0050061002e002800a80f3001403c4077800a040203ac005042101ce00880b880e300140be406d8022049a035c00518d5019e00281ee80c70014a9c405f800a549202dc005284901560028be280a70014106405180225762026c0110ea5012e0088a5e809300448ac404780220372022c00506d9010e0028b18807f00145d9402d800a00b201dc005136500e600289b8806b00146364033800a31ca017c00518ed00ae0028c28804b001458d4021800a31c200dc00518bd00660028c7a802f00145b1401381de322a008c0b70001003e002813f04120064017837500f9000e7ca822c8003000400a80030022007c3b4813f1db2022400989d30f06003a008c0110003000400a831300061da41164001800a0054001876912f609cc13f818f01120a5c6d6911d0002285412a81ef13621914ae9898a8023000c00a87690021003e000800f0026005403d8089031e000c15a8ed90d7a02040259447124500460088013002a01ec044818f00063b644e98081001e0004012858105ca012a009c29729ca176435a806d0ae5004600180150ed20c4c10b4003803e000c00880ed002a03ac015800d24e2004cad0801b002e50ec0108169010500860688032802f0014388855f01ba005a00dc00301d6006c03182b48037027c00180eb003600540068021006a187c3098907121a0d8c15a40358006005400680eb00260f24007803b049a1ef402989ce806700cc067810f002a187c3098907070e2432019c0eb008900ae00d8003002a03ac01580f900da001c01c81831ba651840959000805708b400d8003002203b43de8035006628d200dc00301d600ac019801b007604fa01ec0d503a900ee007805f0569006e015803300221b1c00a800301d600ec189822d000a0a3400a89a11ef2061c2ac81230abe568401886fd2a26070c3448fe905fa006c481403b805600cc001801101da00541899271045900ce001801101da0054075808900f60a5c0698033006a0ad493882a9022a3ff430f8a7c8067000c075803a8057000c075802b006600d401dc0130f7900d600a800301d600f48f48089002a04346a88114806700540068313045900ae001801101da2a02008c005000603ac00880d31766005401581ef18d6070c63d8b1b18e21b14323899516c500a600280288057000c07580128023000c0758011002701140364011800603ac0228005176631ac0e1823b052e005400180eb0022134409793c3019e01c46b44011800a2ecc63581c3000a07bc11d8297176600541068313139625cc85b8ced22ba3f7c0198645157e45640ea4007800a2ecc26c8bbc800700440038015000600ec00995c5000a0c4c02c81610126375c039800b1bc5004e0028003007601b40f78013002a0c4c008800702c201646ff8dd7041a243404680ad120d000e00a8011000e000c07c80010092045c015800501f20c4c01a803f0d8e13645de80af03c630b467c8b2316d61d44356403f800a03f40144035800a187c30980b309b231b2015c003000e045c07c804901aa000400a8313002200ac78490fb2b3206d479480b280570014106890d120e181ca894003800a00540018bb30d8e2f2c2758aff16921bfc1518035018200ac5de84551efa042436a87d70f2e1f8c35980cb27d212b201ac007002a01dc0028007002a000c5d98bcb09d62bfc0088313006a006c48681fb027e42840ac87bd00b60af201ac01515fe00d45e98613006f07ec05a4035802a003cae28bd10c3e3c3401595990e8100ae068944c8037005430f8613120e571448640038022000c5ba8a15000a31ac36381ef002a2cb44db95d6800700140f780110386006c4e58a1516c631c417b8002803b001462f8b6318122c6a00dc1c3002a0044275801b003a3df43f087b30eca2634045813280372854068800509d61b1c0e181ef002a00440158b7b0c3e006c810402b851a0c4c37f82f7261a000c343890721f5007600284eb0d8e070c0f7801500222c8c5b5828d2baa1bfc17b864700aa0d6c645401b801e1ef412686808027001426880ab0035004600a8313001a08b4044818f00222f5c009800f2a7603e406a8fb2802700540068313003a004c07c80d50236054200ecd6d200a087c7e34013838632ca008c005002a0034189803b00b201b46eb8d2d045a00d43de8d6d008e03dc70b804306d249aa003c011142a001c00a8297002603e406a80f1009a00740da80b3021200ac26c8f012b323d5a015c005052e00540158ebb035e083477f402b852e0054acc8f3f043e34fa00ecf03218a56647ac81291b75) (ReplayFast.packedGroup 5 0x1f1c3eb879720262df2007ca15001600bc3638bd31976277400a8b3714fe15240dc81cf191e03bc662864712222df2004c00b09a203bc0128c8f09a201b401784d31961001650a800909a201b400a80050002037c00740058016005400484d1000a008c03d40058012005401385850062001200dc58500ea13ac00d400580160024268806d002a36b401385851b2a0014077801f00ea13ac64781fb0085007e005800501de0024268806d002a36b40138585003e35b4aa985d703aa464c07f8086803f00240158026800b0024268806d002a36b400280270b0a1ef4799802c800b009c2c280150012007c9918031000a015c6b6802b8b1a3742002c00b004e161400a8009003e1344036800101de569400240278056009a016c9dd002a013c6ca807b00d23642015c0470015009e00484d100220004012c00b00da01cc26a401180d6321426c89d08013002c50a80270022000406a800917a2004c6578015166630245bd40098016009c008800101aa03440048bbd17960094ad1802b0ac61224700860d025a2f4a015c1230139009600a8aff021200fc0e7813714721d7c3ec87c701ca2e9a004c009002a002c01380110082034400e400980161b14013801101aa019c0688009190a070c00a8b23004a30c4326899516d5009600580110002038c33380d1057200940968c8e8013002c00880d500ce009c00a8001001200ac1a487c7059a1f5c3f087d90f2e1ecc3b287fb005a2cb450681c323da4b6c0438a8c805b002c013801101aa04248098035026d00ae58b809918850026005801101aa019c01380150002034432e80e30cce00ac01685cb025a00241668025006d00b600580110002038c33380df04fe197406a8067004e00543628017006618340128049199e212c506402b8016004400080df04fe0354362802b005a04b401940378092283201ac1c316e900ce00a8067166e57545be402d8c1a1e2497e402b8016004400080e30cce037c13f80d5004e00540688709025a0024306802504522cb43c587af2889002600a80091961009e00a800b142a004400080d1138a00e44eb802b0cce038c4d4864d06921f1c3ee880b10ea009a015ca15000225c44eb8025004f04b44ee40258bc218340fd8e032b2e367a008c00b00da000407780d7018a009403788d300220f62012c3d70015008e077806d23ba3eca005c00b001b19fc000400b801a00044c5801f007e04b40058a1500460394022807900b2372a011c03f025a0094005ca15002a24340118769001601646f1804501ca49c402f80ed1a6900360068017825a0002006c017001a009c01680e50065009e00a8017001a)) (q (ReplayFast.packedGroup 4 0x3d940e78ba70232568a000c00b001a003c004860d002a00044f089710032004432f81fb00a20072000c00b001a00240078029002a006c02d820900022ce450680ef0cbe0bfc0dc8b2300964da2000c00b0c1a07ec0008a810022007600e90a101aa568a000c1b9000200760058011214200f47ec401b801600a400d8e5f13f62bac0dc80ef039e2b5200dc00b0052005459c8a0d151a03bc6d988851645006600a89711cbe25aa007c00d0012005400780070022006459c89e11cbe13ac57580fd1965004600584d101de0094008801b0072134c4e240078016262c5eb80ef000d003e00580090c1a16b400e800f007e2f5c07780e5177a4d0c5d3401d8016278401c80ef01ca1f9c4e2400f8016002430685ad000a007400f81b70256009c01180e50c1a16b400a8f65001e018433e4027801600646598f6501e6314200fc009003a002c30685ad002a3ebc00f80e5001e008e020802500d5003e00580ef001e0b8c64293431885007e3628b3915d601348478063003d007630685ad0d8a00542c281c300ce3ebc00e8b3915d60134847801f932a2e0200ec00b002a03bc072801d001603bc2c2800f0cbe021c028848911c24fac03090a2801f2b549a18aca801328540058015166e27740178cbb17a6003c0068cc501de00240728c8f189a) (q (ReplayFast.packedGroup 2 0x3e0058a150042312c2a380151666275c08486c717a22b94af1800f01aa32bc570946a801f01747a591d30235001e50a80151666001c5e8400d8016285400a8b3313ae00845e881b9039e004c003ccbf051a04445bd40018016002400a85ad0c1a003c014800d0002262c5eb8aff000e28e407780ed177a) (ReplayFast.packedGroup 1 0x5c0058a15000a002400a80011666275c0fd800d14fa001c07780130022039400c800f1b5a241c0014019801628540098bd105c6021c65781c310c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31185 : (runProg 6 (evenMask 217) (s31185,get4 s31185 0) p31185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h68 h76 h82 h84 h90 h93 h94 h96 h104 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31185 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7457,(R u1 Z4 1)⟩,⟨Z958,Z4954,Z958,Z958⟩,⟨Z1942,Z5687,Z1942,Z1942⟩,⟨(R Z2663 u116 116),(R (R Z6881 u68 68) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z291,Z4104,(R (R Z7595 u28 28) u116 116),Z291⟩,⟨(R u20 Z1187 20),(R (R Z5055 u63 63) u127 127),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2162,Z5796,Z2162,Z2162⟩,⟨Z2884,Z6976,Z2884,Z2884⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4588 u63 63) u127 127),Z7799,(R u90 Z486 90)⟩,⟨(R u62 Z1520 62),Z5444,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2271,(R Z6714 u68 68),Z2271,Z2271⟩,⟨(R u62 Z3181 62),Z7124,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z691,(R (R Z4829 u76 76) u96 96),Z691,Z691⟩,⟨Z1788,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1788,Z1788⟩,⟨(R Z2452 u127 127),(R (R Z6797 u68 68) u82 82),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3501,Z7287,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,(R Z7484 u116 116),(R u65 Z26 65)⟩,⟨(R u20 Z989 20),(R Z4977 u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1975,Z5711,Z1975,Z1975⟩,⟨Z2680,Z6904,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z321 71),Z4348,(R Z7628 u116 116),(R u71 Z321 71)⟩,⟨Z1235,(R Z5237 u96 96),Z1235,Z1235⟩,⟨Z2198,(R (R Z5827 u63 63) u127 127),Z2198,Z2198⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7020 u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z548,Z4654,(R Z7843 u104 104),Z548⟩,⟨(R (R Z1631 u28 28) u64 64),Z5476,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2318,(R Z6732 u68 68),Z2318,Z2318⟩,⟨Z3327,(R (R Z7165 u104 104) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z733 71),(R Z4852 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1818,(R Z5603 u96 96),Z1818,Z1818⟩,⟨(R Z2501 u104 104),(R Z6818 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3591,(R Z7333 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R (R Z7522 u28 28) u82 82),(R u65 Z68 65)⟩,⟨Z1088,Z4994,Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z5736,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6924,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4430 u96 96),(R (R Z7725 u104 104) u116 116),(R u7 Z339 7)⟩,⟨(R Z1362 u28 28),Z5260,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2230,(R (R Z5862 u63 63) u127 127),Z2230,Z2230⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7046,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z609,(R (R Z4732 u63 63) u127 127),Z609,Z609⟩,⟨Z1712,(R (R Z5511 u93 93) u96 96),Z1712,Z1712⟩,⟨(R u62 Z2360 62),(R (R Z6754 u28 28) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,(R Z7211 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z775,(R Z4873 u76 76),Z775,Z775⟩,⟨Z1834,(R (R (R Z5631 u63 63) u96 96) u127 127),Z1834,Z1834⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6841 u28 28) u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3651,(R (R Z7390 u104 104) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4032 u76 76),(R (R Z7558 u82 82) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),Z5015,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z5762,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2815 126),Z6942,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4496,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z427 65)⟩,⟨Z1390,Z5300,Z1390,Z1390⟩,⟨Z2250,Z6191,Z2250,Z2250⟩,⟨(R u121 Z3060 121),Z7071,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z656,(R Z4777 u76 76),Z656,Z656⟩,⟨Z1753,(R Z5549 u93 93),Z1753,Z1753⟩,⟨Z2401,(R Z6776 u68 68),Z2401,Z2401⟩,⟨Z3434,(R Z7254 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4902 u63 63) u76 76) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1897 u53 53),Z5657,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2613,(R Z6860 u68 68),Z2613,Z2613⟩,⟨Z3715,Z7436,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R Z7463 u104 104),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),Z4961,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1949,Z5693,Z1949,Z1949⟩,⟨Z2668,Z6889,Z2668,Z2668⟩⟩,⟨⟨Z295,Z4208,Z7602,Z295⟩,⟨Z1197,Z5210,Z1197,Z1197⟩,⟨Z2173,Z5805,Z2173,Z2173⟩,⟨Z2891,Z6983,Z2891,Z2891⟩⟩,⟨⟨Z503,Z4598,(R Z7806 u116 116),Z503⟩,⟨Z1556,(R (R Z5453 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2279,(R Z6719 u68 68),Z2279,Z2279⟩,⟨(R u62 Z3192 62),Z7141,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4836 u76 76) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1793,(R Z5589 u96 96),Z1793,Z1793⟩,⟨Z2461,(R (R Z6802 u68 68) u82 82),Z2461,Z2461⟩,⟨Z3509,Z7294,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R (R Z7491 u28 28) u82 82),(R u65 Z30 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R Z4981 u96 96),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1986 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u20 Z2684 20),Z6909,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4365 u63 63) u127 127),(R (R Z7650 u28 28) u116 116),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5244 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2210,Z5838,Z2210,Z2210⟩,⟨(R u57 Z2941 57),Z7024,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z555,Z4676,(R Z7849 u116 116),Z555⟩,⟨(R u1 Z1674 1),Z5488,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2336,(R Z6737 u68 68),Z2336,Z2336⟩,⟨Z3337,Z7175,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R Z5608 u96 96),Z1822,Z1822⟩,⟨(R Z2506 u104 104),(R (R Z6824 u68 68) u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3614,(R Z7348 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,(R Z7531 u82 82),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1102,Z4999,Z1102,Z1102⟩,⟨Z2042,Z5741,Z2042,Z2042⟩,⟨(R u62 Z2786 62),Z6928,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4467 u63 63) u96 96) u127 127),(R Z7730 u116 116),(R u7 Z344 7)⟩,⟨(R Z1366 u28 28),Z5266,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2238,(R (R Z5872 u63 63) u127 127),Z2238,Z2238⟩,⟨Z3018,(R Z7054 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z626,(R (R Z4738 u76 76) u96 96),Z626,Z626⟩,⟨Z1729,(R (R (R (R Z5520 u63 63) u93 93) u96 96) u127 127),Z1729,Z1729⟩,⟨(R u62 Z2367 62),(R (R Z6759 u68 68) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,Z7218,Z3386,Z3386⟩⟩,⟨⟨Z780,(R Z4883 u76 76),Z780,Z780⟩,⟨Z1838,(R Z5636 u96 96),Z1838,Z1838⟩,⟨Z2576,(R (R (R Z6846 u28 28) u68 68) u116 116),Z2576,Z2576⟩,⟨Z3672,(R Z7405 u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R Z7564 u82 82) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5030,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z5772,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2849 u53 53) u63 63),(R Z6953 u82 82),(R (R Z2849 u53 53) u63 63),(R (R Z2849 u53 53) u63 63)⟩⟩,⟨⟨Z436,Z4518,Z7773,Z436⟩,⟨(R u90 Z1424 90),Z5310,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2254,(R Z6493 u28 28),Z2254,Z2254⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7077 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z673,(R Z4782 u76 76),Z673,Z673⟩,⟨Z1757,(R Z5557 u93 93),Z1757,Z1757⟩,⟨Z2423,(R Z6782 u68 68),Z2423,Z2423⟩,⟨Z3445,Z7262,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),(R Z4924 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),(R (R Z5662 u63 63) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2632,(R Z6865 u68 68),Z2632,Z2632⟩,⟨Z3733,(R Z7442 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,Z7470,(R u1 Z18 1)⟩,⟨(R u20 Z973 20),(R Z4967 u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1957,Z5699,Z1957,Z1957⟩,⟨Z2672,Z6893,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4252 u63 63) u127 127),(R Z7613 u104 104),(R u7 Z302 7)⟩,⟨Z1212,(R Z5223 u93 93),Z1212,Z1212⟩,⟨(R Z2183 u122 122),Z5814,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2904 u64 64),(R (R Z6996 u28 28) u104 104),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z535,Z4614,(R Z7813 u116 116),Z535⟩,⟨(R (R Z1600 u93 93) u96 96),Z5457,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R Z2290 u76 76),(R Z6723 u68 68),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 Z3202 126),(R Z7147 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4840 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1799,(R Z5593 u96 96),Z1799,Z1799⟩,⟨(R Z2477 u64 64),(R Z6807 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3528,Z7300,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R (R Z7499 u82 82) u116 116),(R u65 Z34 65)⟩,⟨(R Z1049 u53 53),(R Z4985 u96 96),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1995 7),(R (R Z5724 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2755 117),Z6914,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4376 u93 93),(R Z7688 u28 28),(R u71 Z330 71)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5248,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2219,(R (R Z5846 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u57 Z2947 57),Z7035,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z564,Z4700,Z564,Z564⟩,⟨(R u65 Z1694 65),Z5496,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2345 u125 125),(R (R Z6743 u68 68) u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3352,(R Z7192 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),(R Z4862 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1826,(R Z5615 u96 96),Z1826,Z1826⟩,⟨(R u121 Z2535 121),(R Z6830 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,Z7367,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3984 u76 76),(R (R Z7537 u82 82) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5005,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2053,(R (R Z5751 u63 63) u127 127),Z2053,Z2053⟩,⟨(R u62 Z2792 62),Z6933,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4472,(R Z7737 u28 28),(R u1 Z389 1)⟩,⟨Z1373,Z5275,Z1373,Z1373⟩,⟨Z2242,Z6041,Z2242,Z2242⟩,⟨(R u57 Z3032 57),Z7059,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4743 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1741,(R Z5532 u93 93),Z1741,Z1741⟩,⟨(R u126 Z2382 126),(R Z6764 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3420,Z7227,Z3420,Z3420⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z4888 u63 63) u76 76) u127 127),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R (R Z5642 u63 63) u96 96) u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2584,(R (R Z6851 u68 68) u104 104),Z2584,Z2584⟩,⟨Z3690,Z7412,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z267,(R Z4068 u93 93),(R Z7578 u28 28),Z267⟩,⟨(R u71 Z1165 71),Z5036,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R (R Z5778 u63 63) u127 127),Z2136,Z2136⟩,⟨(R u117 Z2854 117),Z6965,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z462,(R (R Z4551 u63 63) u127 127),(R Z7780 u116 116),Z462⟩,⟨Z1469,(R Z5421 u93 93),Z1469,Z1469⟩,⟨Z2258,Z6517,Z2258,Z2258⟩,⟨Z3116,(R Z7088 u82 82),Z3116,Z3116⟩⟩,⟨⟨Z678,(R (R (R Z4812 u63 63) u76 76) u127 127),Z678,Z678⟩,⟨Z1761,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1761,Z1761⟩,⟨Z2431,(R (R Z6788 u68 68) u104 104),Z2431,Z2431⟩,⟨Z3452,(R Z7267 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z859 u82 82),Z4930,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1919,Z5666,Z1919,Z1919⟩,⟨Z2652,(R (R Z6869 u68 68) u104 104),Z2652,Z2652⟩,⟨Z3750,(R Z7446 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R Z7480 u104 104),(R u65 Z22 65)⟩,⟨(R u20 Z980 20),(R Z4971 u93 93),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1971 u104 104),(R (R Z5706 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u20 Z2676 20),Z6897,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z317 7),Z4324,(R Z7623 u104 104),(R u7 Z317 7)⟩,⟨(R Z1231 u84 84),(R Z5233 u93 93),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2188 u122 122),Z5818,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2926 u116 116),Z7010,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4645 u63 63) u127 127),(R (R Z7825 u104 104) u116 116),(R Z543 u76 76)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5464,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2294 u76 76),(R Z6727 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3302 126),(R Z7156 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4846 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1814,(R Z5599 u96 96),Z1814,Z1814⟩,⟨Z2487,(R (R Z6813 u68 68) u104 104),Z2487,Z2487⟩,⟨Z3574,Z7323,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7513 u82 82),(R u1 Z42 1)⟩,⟨Z1076,(R (R (R Z4990 u63 63) u96 96) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2018 71),Z5730,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2764 117),Z6920,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7703 u116 116),(R u7 Z335 7)⟩,⟨Z1341,Z5255,Z1341,Z1341⟩,⟨Z2223,Z5855,Z2223,Z2223⟩,⟨(R u121 Z2957 121),(R Z7039 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4724,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u65 Z1701 65),(R (R Z5507 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2351 62),(R (R Z6750 u68 68) u82 82),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,(R Z7200 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z770,(R (R (R Z4867 u63 63) u76 76) u127 127),Z770,Z770⟩,⟨Z1830,(R Z5622 u96 96),Z1830,Z1830⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6836 u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3642,(R Z7375 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4014 u76 76),(R (R Z7547 u82 82) u104 104),(R u20 Z161 20)⟩,⟨Z1129,(R (R Z5011 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u57 Z2091 57),Z5756,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6937,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4484,(R (R Z7749 u28 28) u104 104),(R u65 Z418 65)⟩,⟨Z1381,Z5293,Z1381,Z1381⟩,⟨Z2246,Z6079,Z2246,Z2246⟩,⟨(R u121 Z3047 121),Z7064,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4750 u63 63) u76 76) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1749,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1749,Z1749⟩,⟨(R u126 Z2390 126),(R Z6771 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,(R Z7246 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4895 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z5652 u63 63) u96 96) u127 127),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R (R (R Z2608 u82 82) u116 116) u122 122),(R Z6856 u68 68),(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R (R Z2608 u82 82) u116 116) u122 122)⟩,⟨Z3708,(R Z7421 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z287,Z4088,(R Z7586 u116 116),Z287⟩,⟨(R u71 Z1172 71),(R (R Z5041 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,Z5786,Z2157,Z2157⟩,⟨(R u117 Z2863 117),Z6971,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u90 Z476 90),Z4562,Z7791,(R u90 Z476 90)⟩,⟨(R u62 Z1509 62),(R Z5433 u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2262,(R Z6595 u116 116),Z2262,Z2262⟩,⟨(R (R Z3121 u116 116) u122 122),Z7100,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z683,(R (R Z4817 u76 76) u93 93),Z683,Z683⟩,⟨Z1765,(R Z5574 u93 93),Z1765,Z1765⟩,⟨(R Z2448 u127 127),(R (R Z6793 u68 68) u82 82),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3469,(R Z7276 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u20 Z922 20),Z4935,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1928,(R (R Z5679 u63 63) u127 127),Z1928,Z1928⟩,⟨Z2659,(R (R Z6875 u68 68) u104 104),Z2659,Z2659⟩,⟨Z3758,(R Z7450 u28 28),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,Z7458,(R u1 Z5 1)⟩,⟨Z961,Z4955,Z961,Z961⟩,⟨Z1943,Z5688,Z1943,Z1943⟩,⟨(R Z2664 u116 116),(R (R Z6883 u68 68) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z292,(R (R Z4119 u63 63) u127 127),Z7598,Z292⟩,⟨Z1191,(R (R Z5056 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2164,Z5800,Z2164,Z2164⟩,⟨Z2885,Z6978,Z2885,Z2885⟩⟩,⟨⟨(R Z488 u76 76),Z4592,Z7800,(R Z488 u76 76)⟩,⟨Z1553,Z5446,Z1553,Z1553⟩,⟨Z2273,(R Z6715 u68 68),Z2273,Z2273⟩,⟨(R u62 Z3182 62),(R Z7126 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z696,(R (R Z4831 u76 76) u96 96),Z696,Z696⟩,⟨Z1790,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1790,Z1790⟩,⟨(R Z2453 u127 127),(R (R Z6799 u68 68) u82 82),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3503,(R Z7288 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3832,(R Z7486 u116 116),(R u65 Z27 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R (R Z4978 u63 63) u93 93) u127 127),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1976 u104 104),Z5712,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u20 Z2681 20),Z6905,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z322 71),Z4350,(R Z7630 u116 116),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R Z5240 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,(R (R Z5831 u63 63) u127 127),Z2204,Z2204⟩,⟨(R u57 Z2938 57),Z7021,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z550,(R (R Z4670 u63 63) u127 127),(R (R Z7844 u104 104) u116 116),Z550⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5480 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2320,(R Z6733 u68 68),Z2320,Z2320⟩,⟨Z3328,(R Z7168 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z736 71),(R Z4853 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1819,(R Z5605 u96 96),Z1819,Z1819⟩,⟨(R Z2502 u104 104),(R Z6821 u68 68),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3593,Z7335,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R (R Z7524 u28 28) u82 82),(R u65 Z70 65)⟩,⟨Z1098,Z4995,Z1098,Z1098⟩,⟨Z2032,(R (R Z5737 u63 63) u127 127),Z2032,Z2032⟩,⟨(R (R u117 Z2771 117) u125 125),Z6925,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4434 u96 96),Z7727,(R u7 Z341 7)⟩,⟨(R Z1363 u28 28),Z5261,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2232,Z5866,Z2232,Z2232⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7048 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z620,(R Z4734 u76 76),Z620,Z620⟩,⟨Z1723,(R (R Z5512 u93 93) u96 96),Z1723,Z1723⟩,⟨(R u62 Z2362 62),(R Z6755 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,(R (R Z7213 u82 82) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z777,(R Z4874 u76 76),Z777,Z777⟩,⟨Z1835,(R Z5632 u96 96),Z1835,Z1835⟩,⟨Z2560,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2560,Z2560⟩,⟨Z3658,(R Z7391 u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4038 u76 76),(R (R (R Z7559 u82 82) u104 104) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5016,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R (R Z5767 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z2816 126),(R Z6944 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4510 u63 63) u127 127),(R (R Z7764 u28 28) u116 116),(R u65 Z428 65)⟩,⟨Z1391,Z5301,Z1391,Z1391⟩,⟨Z2251,Z6305,Z2251,Z2251⟩,⟨Z3071,(R Z7072 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z657,(R Z4778 u76 76),Z657,Z657⟩,⟨Z1754,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1754,Z1754⟩,⟨Z2402,(R (R Z6777 u68 68) u116 116),Z2402,Z2402⟩,⟨Z3437,(R (R Z7255 u28 28) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1899,Z5658,Z1899,Z1899⟩,⟨Z2619,(R (R Z6861 u68 68) u116 116),Z2619,Z2619⟩,⟨Z3716,Z7438,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,Z7464,(R u1 Z14 1)⟩,⟨(R Z968 u84 84),Z4964,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1950,Z5695,Z1950,Z1950⟩,⟨Z2669,Z6890,Z2669,Z2669⟩⟩,⟨⟨Z296,Z4232,(R Z7603 u116 116),Z296⟩,⟨(R u20 Z1199 20),Z5215,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2175,(R (R Z5806 u63 63) u127 127),Z2175,Z2175⟩,⟨Z2897,Z6986,Z2897,Z2897⟩⟩,⟨⟨Z514,Z4602,(R Z7808 u104 104),Z514⟩,⟨Z1558,Z5454,Z1558,Z1558⟩,⟨Z2280,(R Z6720 u68 68),Z2280,Z2280⟩,⟨(R u62 Z3193 62),Z7142,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R (R Z4837 u63 63) u76 76) u96 96) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1794,(R Z5590 u96 96),Z1794,Z1794⟩,⟨Z2463,(R (R Z6803 u68 68) u82 82),Z2463,Z2463⟩,⟨Z3512,Z7295,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3858,(R (R Z7496 u82 82) u104 104),(R u65 Z31 65)⟩,⟨Z1023,(R Z4982 u96 96),Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z5718,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u20 Z2685 20),Z6911,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4367 u63 63) u127 127),Z7652,(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R Z5245 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z5840,Z2212,Z2212⟩,⟨(R u57 Z2942 57),(R Z7025 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z557,Z4688,(R Z7851 u116 116),Z557⟩,⟨(R u1 Z1675 1),Z5489,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2339,(R (R Z6738 u28 28) u68 68),Z2339,Z2339⟩,⟨Z3339,Z7179,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),(R Z4859 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R Z5610 u96 96),Z1823,Z1823⟩,⟨Z2507,(R Z6826 u68 68),Z2507,Z2507⟩,⟨Z3615,(R Z7356 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R (R Z7534 u82 82) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5000,Z1105,Z1105⟩,⟨Z2044,(R (R Z5742 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u62 Z2787 62),Z6929,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4468 u63 63) u96 96) u127 127),(R Z7733 u28 28),(R u71 Z362 71)⟩,⟨Z1369,(R (R Z5267 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2239,(R Z5971 u68 68),Z2239,Z2239⟩,⟨(R u57 Z3020 57),Z7055,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,(R Z4739 u76 76),Z629,Z629⟩,⟨Z1735,(R Z5526 u93 93),Z1735,Z1735⟩,⟨(R u62 Z2368 62),(R Z6760 u68 68),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3388,Z7223,Z3388,Z3388⟩⟩,⟨⟨Z782,(R Z4884 u76 76),Z782,Z782⟩,⟨Z1842,(R (R (R Z5637 u63 63) u96 96) u127 127),Z1842,Z1842⟩,⟨Z2579,(R Z6848 u68 68),Z2579,Z2579⟩,⟨Z3675,(R Z7407 u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4047 u63 63) u76 76) u127 127),Z7569,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5033,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R (R Z5773 u63 63) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2850 u63 63),(R (R Z6957 u82 82) u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z440,Z4523,(R Z7774 u116 116),Z440⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5311 u63 63) u127 127),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2255,(R Z6495 u28 28),Z2255,Z2255⟩,⟨(R (R Z3097 u28 28) u64 64),Z7078,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z675,(R (R (R Z4783 u63 63) u76 76) u127 127),Z675,Z675⟩,⟨Z1758,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1758,Z1758⟩,⟨(R Z2427 u63 63),(R (R Z6783 u28 28) u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3446,(R Z7263 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z853 65),Z4925,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1905 117),Z5663,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2634,(R Z6866 u68 68),Z2634,Z2634⟩,⟨Z3735,Z7443,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,Z7471,(R u65 Z19 65)⟩,⟨(R u20 Z974 20),(R Z4968 u93 93),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1960,Z5700,Z1960,Z1960⟩,⟨(R u20 Z2673 20),Z6894,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4316 u93 93),Z7614,(R u7 Z308 7)⟩,⟨Z1224,(R Z5224 u93 93),Z1224,Z1224⟩,⟨(R Z2185 u122 122),(R (R Z5815 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2908,(R Z6998 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z538,(R (R Z4619 u63 63) u127 127),(R Z7815 u116 116),Z538⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z5458,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R Z2291 u76 76),(R Z6724 u68 68),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 Z3207 126),(R Z7153 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4841 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1805,(R Z5596 u96 96),Z1805,Z1805⟩,⟨(R Z2480 u64 64),(R (R Z6808 u28 28) u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3531,(R Z7302 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R Z7503 u82 82),(R u1 Z37 1)⟩,⟨(R u117 Z1053 117),(R Z4986 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1996 7),Z5726,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2757 117),Z6917,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4388 u93 93),(R (R Z7695 u28 28) u116 116),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5249,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2220,(R (R Z5851 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u57 Z2948 57),(R Z7036 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4704,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u65 Z1695 65),(R (R Z5498 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2346 u125 125),(R Z6744 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3355,Z7193,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),(R Z4863 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,(R (R (R Z5616 u63 63) u96 96) u127 127),Z1827,Z1827⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6832 u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3619,(R Z7368 u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4002 u76 76),(R Z7539 u82 82),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1126 u94 94),Z5006,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,(R (R Z5752 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6934,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4474,(R Z7738 u28 28),(R u1 Z392 1)⟩,⟨Z1375,(R (R Z5276 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2243,Z6043,Z2243,Z2243⟩,⟨(R u57 Z3033 57),Z7061,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,(R Z4745 u76 76),Z647,Z647⟩,⟨Z1743,(R Z5533 u93 93),Z1743,Z1743⟩,⟨(R u126 Z2384 126),(R Z6766 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,(R Z7228 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R Z806 u76 76),(R Z4889 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R (R Z5646 u63 63) u96 96) u127 127),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2585,(R Z6852 u68 68),Z2585,Z2585⟩,⟨Z3692,(R Z7418 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z269,(R Z4072 u96 96),Z7579,Z269⟩,⟨(R u71 Z1167 71),Z5037,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2141,Z5780,Z2141,Z2141⟩,⟨(R u117 Z2855 117),Z6968,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4552 u63 63) u127 127),(R Z7787 u104 104),(R Z466 u26 26)⟩,⟨Z1470,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1470,Z1470⟩,⟨Z2259,Z6519,Z2259,Z2259⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z7090 u82 82) u104 104),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z679,(R (R (R Z4813 u76 76) u93 93) u96 96),Z679,Z679⟩,⟨Z1762,(R Z5566 u93 93),Z1762,Z1762⟩,⟨Z2434,(R Z6789 u68 68),Z2434,Z2434⟩,⟨Z3454,(R Z7273 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u20 Z868 20),Z4931,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1924,Z5670,Z1924,Z1924⟩,⟨Z2655,(R Z6871 u68 68),Z2655,Z2655⟩,⟨Z3754,(R Z7447 u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R (R Z7481 u104 104) u116 116),(R u65 Z23 65)⟩,⟨(R u20 Z982 20),(R Z4972 u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1972 u104 104),(R (R Z5707 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2677,(R Z6899 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z318 71),Z4330,(R Z7624 u104 104),(R u71 Z318 71)⟩,⟨(R Z1232 u96 96),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2189,Z5821,Z2189,Z2189⟩,⟨(R (R Z2927 u104 104) u116 116),Z7013,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4646 u63 63) u127 127),(R Z7828 u116 116),(R Z544 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5472 u63 63) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2295,(R Z6728 u68 68),Z2295,Z2295⟩,⟨(R u126 Z3304 126),(R Z7158 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4847 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1815,(R Z5600 u96 96),Z1815,Z1815⟩,⟨Z2490,(R Z6814 u68 68),Z2490,Z2490⟩,⟨Z3575,Z7325,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R (R Z7517 u82 82) u104 104),(R u1 Z43 1)⟩,⟨Z1077,Z4991,Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R (R Z5731 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6921,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7713 u104 104),(R u7 Z336 7)⟩,⟨Z1355,Z5256,Z1355,Z1355⟩,⟨Z2224,(R (R Z5856 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u121 Z2961 121),Z7042,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,(R (R Z4727 u63 63) u127 127),Z599,Z599⟩,⟨(R u65 Z1703 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2354 62),(R Z6751 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,(R Z7202 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z771,(R Z4869 u76 76),Z771,Z771⟩,⟨Z1831,(R Z5623 u96 96),Z1831,Z1831⟩,⟨(R u121 Z2547 121),(R (R Z6837 u68 68) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7378 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z163,(R Z4022 u76 76),(R Z7549 u82 82),Z163⟩,⟨(R u7 Z1135 7),Z5012,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z5758,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2809 126),Z6939,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4486,(R Z7750 u28 28),(R u65 Z421 65)⟩,⟨Z1387,Z5295,Z1387,Z1387⟩,⟨Z2247,Z6089,Z2247,Z2247⟩,⟨(R u121 Z3048 121),(R Z7068 u82 82),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z652,(R (R Z4771 u76 76) u96 96),Z652,Z652⟩,⟨Z1750,(R Z5542 u93 93),Z1750,Z1750⟩,⟨(R u126 Z2391 126),(R Z6772 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,(R Z7248 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4896 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),(R Z6857 u68 68),(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,⟨Z3710,Z7423,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z288,Z4096,(R Z7588 u28 28),Z288⟩,⟨(R u71 Z1174 71),Z5042,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2159,(R (R Z5787 u63 63) u127 127),Z2159,Z2159⟩,⟨(R u117 Z2864 117),Z6973,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u90 Z483 90),Z4570,(R Z7792 u116 116),(R u90 Z483 90)⟩,⟨(R u62 Z1510 62),(R Z5437 u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2268,(R (R Z6681 u104 104) u116 116),Z2268,Z2268⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7102 u104 104),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z685,(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),Z685,Z685⟩,⟨Z1773,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1773,Z1773⟩,⟨Z2449,(R (R Z6794 u68 68) u82 82),Z2449,Z2449⟩,⟨Z3470,(R Z7278 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4936 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1931,Z5681,Z1931,Z1931⟩,⟨(R Z2660 u116 116),(R (R (R Z6876 u68 68) u104 104) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3759,(R (R Z7451 u28 28) u116 116),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R Z7459 u116 116),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z4958,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1945,Z5691,Z1945,Z1945⟩,⟨Z2665,(R Z6887 u82 82),Z2665,Z2665⟩⟩,⟨⟨Z293,(R (R Z4120 u63 63) u127 127),Z7599,Z293⟩,⟨(R u20 Z1193 20),(R Z5208 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2166,(R (R Z5801 u63 63) u127 127),Z2166,Z2166⟩,⟨Z2888,Z6979,Z2888,Z2888⟩⟩,⟨⟨Z493,Z4594,(R Z7801 u116 116),Z493⟩,⟨Z1554,Z5448,Z1554,Z1554⟩,⟨Z2274,(R Z6716 u68 68),Z2274,Z2274⟩,⟨(R u62 Z3183 62),(R Z7128 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4832 u76 76) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1791,(R Z5587 u96 96),Z1791,Z1791⟩,⟨Z2454,(R (R Z6800 u68 68) u82 82),Z2454,Z2454⟩,⟨Z3505,(R Z7290 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3833,(R Z7488 u116 116),(R u65 Z28 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4979 u96 96),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1981 7),Z5714,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u20 Z2682 20),Z6906,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z324 71),Z4352,Z7634,(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5241 u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2207,(R (R Z5836 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u57 Z2939 57),(R Z7022 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,(R (R Z4671 u63 63) u127 127),(R Z7845 u104 104),Z551⟩,⟨(R u1 Z1663 1),Z5482,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2323,(R (R Z6734 u68 68) u82 82),Z2323,Z2323⟩,⟨Z3333,Z7173,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z739 71),(R Z4856 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1820,(R Z5606 u96 96),Z1820,Z1820⟩,⟨(R Z2504 u104 104),(R Z6822 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3596,(R Z7338 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3877,(R (R (R Z7526 u28 28) u82 82) u104 104),Z88⟩,⟨Z1100,Z4996,Z1100,Z1100⟩,⟨Z2035,Z5738,Z2035,Z2035⟩,⟨Z2772,Z6926,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z342 7),(R Z4440 u96 96),(R Z7728 u116 116),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),Z5262,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2236,(R (R Z5867 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7049,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z621,(R Z4736 u76 76),Z621,Z621⟩,⟨Z1724,(R (R Z5515 u93 93) u96 96),Z1724,Z1724⟩,⟨(R u62 Z2364 62),(R Z6757 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3384,Z7215,Z3384,Z3384⟩⟩,⟨⟨Z778,(R (R (R Z4875 u63 63) u76 76) u127 127),Z778,Z778⟩,⟨Z1836,(R Z5633 u96 96),Z1836,Z1836⟩,⟨Z2566,(R (R Z6844 u28 28) u68 68),Z2566,Z2566⟩,⟨Z3663,(R Z7398 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4042 u76 76),(R Z7561 u82 82),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5020 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z5768,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2818 126),(R Z6948 u82 82),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4511 u63 63) u127 127),(R Z7771 u104 104),(R u65 Z430 65)⟩,⟨Z1392,(R (R Z5302 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2252,Z6307,Z2252,Z2252⟩,⟨(R Z3092 u64 64),Z7073,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z663,(R Z4779 u76 76),Z663,Z663⟩,⟨Z1755,(R Z5553 u93 93),Z1755,Z1755⟩,⟨Z2403,(R (R Z6779 u68 68) u82 82),Z2403,Z2403⟩,⟨Z3439,Z7258,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z827 1),Z4922,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1900 117),Z5660,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2620,(R Z6863 u68 68),Z2620,Z2620⟩,⟨Z3719,(R Z7439 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R Z7466 u116 116),(R u1 Z15 1)⟩,⟨Z969,(R (R Z4965 u63 63) u127 127),Z969,Z969⟩,⟨Z1955,Z5696,Z1955,Z1955⟩,⟨(R u20 Z2670 20),(R Z6891 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z297,(R (R Z4249 u63 63) u127 127),Z7605,Z297⟩,⟨(R u20 Z1200 20),(R (R Z5221 u63 63) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2177,Z5809,Z2177,Z2177⟩,⟨(R Z2899 u64 64),(R Z6990 u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z515,Z4604,(R Z7809 u104 104),Z515⟩,⟨Z1559,Z5455,Z1559,Z1559⟩,⟨Z2282,(R (R Z6721 u28 28) u68 68),Z2282,Z2282⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7143 u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4838 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1796,(R Z5591 u96 96),Z1796,Z1796⟩,⟨Z2472,(R (R (R Z6804 u68 68) u82 82) u116 116),Z2472,Z2472⟩,⟨Z3515,(R Z7297 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,(R Z7497 u82 82),(R u65 Z32 65)⟩,⟨Z1044,(R Z4983 u96 96),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5719,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u20 Z2686 20),(R Z6912 u104 104),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4368 u63 63) u127 127),Z7656,(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2213,Z5841,Z2213,Z2213⟩,⟨(R u57 Z2943 57),Z7026,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z559,(R (R Z4691 u63 63) u127 127),Z559,Z559⟩,⟨(R u65 Z1689 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2342 u125 125),(R Z6739 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3341,Z7185,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z746 71),(R Z4860 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,(R Z5612 u96 96),Z1824,Z1824⟩,⟨(R u57 Z2509 57),(R (R Z6827 u68 68) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R (R Z7360 u28 28) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3895 u76 76),(R Z7535 u82 82),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,(R (R Z5001 u63 63) u127 127),Z1118,Z1118⟩,⟨Z2047,(R (R Z5746 u63 63) u127 127),Z2047,Z2047⟩,⟨(R u62 Z2789 62),Z6931,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4470,(R Z7734 u28 28),(R u71 Z363 71)⟩,⟨Z1370,Z5270,Z1370,Z1370⟩,⟨Z2240,(R (R Z6021 u68 68) u116 116),Z2240,Z2240⟩,⟨(R u57 Z3021 57),Z7056,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z632,(R Z4741 u76 76),Z632,Z632⟩,⟨Z1739,(R Z5529 u93 93),Z1739,Z1739⟩,⟨(R u126 Z2377 126),(R Z6761 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z7224,Z3390,Z3390⟩⟩,⟨⟨Z788,(R Z4886 u76 76),Z788,Z788⟩,⟨Z1844,(R Z5638 u96 96),Z1844,Z1844⟩,⟨Z2581,(R Z6849 u68 68),Z2581,Z2581⟩,⟨Z3677,(R Z7408 u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4056,Z7572,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5034,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z5774,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2851 u53 53) u63 63),Z6959,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨Z453,Z4530,Z7778,Z453⟩,⟨Z1458,(R (R Z5312 u63 63) u127 127),Z1458,Z1458⟩,⟨Z2256,Z6497,Z2256,Z2256⟩,⟨Z3104,(R Z7080 u116 116),Z3104,Z3104⟩⟩,⟨⟨Z676,(R Z4801 u76 76),Z676,Z676⟩,⟨Z1759,(R Z5560 u93 93),Z1759,Z1759⟩,⟨Z2428,(R Z6784 u68 68),Z2428,Z2428⟩,⟨Z3449,Z7265,Z3449,Z3449⟩⟩,⟨⟨(R u65 Z854 65),Z4926,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1911 117),Z5664,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2635,(R (R Z6867 u68 68) u116 116),Z2635,Z2635⟩,⟨Z3737,(R Z7444 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R Z7472 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z976 20),(R Z4969 u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1968,(R (R Z5701 u63 63) u127 127),Z1968,Z1968⟩,⟨Z2674,Z6895,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z309 7),(R Z4318 u96 96),Z7615,(R u7 Z309 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5225 u93 93),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2186 u122 122),(R (R Z5816 u63 63) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2913,Z7001,Z2913,Z2913⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4620 u63 63) u127 127),(R Z7823 u104 104),(R Z540 u76 76)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5459,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R Z2292 u76 76),(R Z6725 u68 68),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7154,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4842 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1808,(R (R (R Z5597 u63 63) u96 96) u127 127),Z1808,Z1808⟩,⟨Z2481,(R Z6809 u68 68),Z2481,Z2481⟩,⟨Z3534,Z7303,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R (R Z7510 u82 82) u116 116),(R u1 Z39 1)⟩,⟨(R u117 Z1056 117),(R Z4988 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1997 7),Z5727,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2758 117),(R Z6918 u82 82),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4392 u93 93),(R Z7700 u104 104),(R u71 Z332 71)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5251,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2221,(R (R Z5852 u63 63) u127 127),Z2221,Z2221⟩,⟨(R u121 Z2955 121),Z7037,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4707 u63 63) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u65 Z1698 65),Z5500,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2347 u125 125),(R (R Z6746 u68 68) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,Z7198,Z3359,Z3359⟩⟩,⟨⟨Z754,(R Z4865 u76 76),Z754,Z754⟩,⟨Z1828,(R Z5618 u96 96),Z1828,Z1828⟩,⟨(R u121 Z2541 121),(R (R Z6834 u68 68) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7371,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4006 u76 76),(R (R Z7541 u82 82) u104 104),(R u20 Z155 20)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5009,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u57 Z2086 57),Z5754,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6935,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4475,(R (R Z7739 u28 28) u116 116),(R u1 Z398 1)⟩,⟨Z1376,(R (R Z5284 u63 63) u127 127),Z1376,Z1376⟩,⟨Z2244,Z6055,Z2244,Z2244⟩,⟨(R u57 Z3034 57),Z7062,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4746 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1744,(R Z5534 u93 93),Z1744,Z1744⟩,⟨(R u126 Z2386 126),(R Z6767 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,Z7239,Z3424,Z3424⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4891 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5650 u96 96),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2586,(R Z6853 u68 68),Z2586,Z2586⟩,⟨Z3696,Z7419,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z270,Z4074,Z7584,Z270⟩,⟨(R u71 Z1169 71),Z5039,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2145,Z5781,Z2145,Z2145⟩,⟨Z2857,(R Z6969 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u90 Z472 90),Z4554,(R Z7788 u104 104),(R u90 Z472 90)⟩,⟨Z1472,(R Z5431 u96 96),Z1472,Z1472⟩,⟨Z2260,(R Z6533 u28 28),Z2260,Z2260⟩,⟨(R (R Z3119 u116 116) u122 122),Z7096,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z680,(R (R Z4814 u76 76) u93 93),Z680,Z680⟩,⟨Z1763,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1763,Z1763⟩,⟨Z2438,(R Z6790 u68 68),Z2438,Z2438⟩,⟨Z3456,Z7274,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z877 20),Z4932,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1925,(R (R Z5671 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2657,(R (R Z6872 u68 68) u116 116),Z2657,Z2657⟩,⟨Z3756,(R (R Z7448 u28 28) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R Z7482 u104 104),(R u65 Z24 65)⟩,⟨(R u20 Z983 20),(R Z4973 u93 93),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1973 u104 104),Z5708,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2678,Z6901,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z319 71),Z4340,(R (R Z7625 u104 104) u116 116),(R u71 Z319 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5235 u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2194,(R (R Z5822 u63 63) u127 127),Z2194,Z2194⟩,⟨(R Z2928 u104 104),Z7016,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z545,(R (R Z4647 u63 63) u127 127),(R Z7830 u116 116),Z545⟩,⟨(R (R Z1628 u28 28) u64 64),Z5474,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2310,(R (R Z6729 u68 68) u116 116),Z2310,Z2310⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7163 u104 104),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1816,(R Z5601 u96 96),Z1816,Z1816⟩,⟨Z2493,(R Z6815 u68 68),Z2493,Z2493⟩,⟨Z3579,Z7326,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R Z7518 u82 82),(R u1 Z44 1)⟩,⟨Z1079,Z4992,Z1079,Z1079⟩,⟨(R u71 Z2021 71),Z5732,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6922 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4422 u96 96),Z7714,(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5257 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2225,Z5860,Z2225,Z2225⟩,⟨(R u121 Z2962 121),(R Z7043 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z602,(R (R Z4729 u63 63) u127 127),Z602,Z602⟩,⟨(R u65 Z1704 65),(R (R Z5509 u93 93) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2356 62),(R Z6752 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,(R Z7203 u82 82),Z3376,Z3376⟩⟩,⟨⟨Z772,(R Z4870 u76 76),Z772,Z772⟩,⟨Z1832,(R (R (R Z5624 u63 63) u96 96) u127 127),Z1832,Z1832⟩,⟨(R u121 Z2548 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R Z7383 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,(R Z4023 u76 76),(R (R Z7550 u82 82) u116 116),Z194⟩,⟨(R u7 Z1137 7),Z5013,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),Z5759,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2812 126),Z6940,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4490,(R (R Z7752 u28 28) u116 116),(R u65 Z422 65)⟩,⟨Z1388,Z5296,Z1388,Z1388⟩,⟨Z2248,(R Z6095 u116 116),Z2248,Z2248⟩,⟨(R u121 Z3058 121),Z7069,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z653,(R Z4772 u76 76),Z653,Z653⟩,⟨Z1751,(R Z5543 u93 93),Z1751,Z1751⟩,⟨(R u126 Z2393 126),(R Z6773 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3430,(R (R Z7252 u28 28) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z5655,Z1893,Z1893⟩,⟨(R (R Z2611 u82 82) u122 122),(R (R Z6858 u68 68) u104 104),(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3712,(R Z7434 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z289,Z4100,(R Z7590 u28 28),Z289⟩,⟨(R u71 Z1175 71),(R (R Z5046 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2160,(R (R Z5788 u63 63) u127 127),Z2160,Z2160⟩,⟨(R Z2876 u127 127),Z6974,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z484,Z4582,(R Z7794 u116 116),Z484⟩,⟨(R u62 Z1515 62),(R Z5438 u96 96),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2269,(R (R Z6683 u104 104) u116 116),Z2269,Z2269⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7105 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z687,(R (R Z4826 u76 76) u96 96),Z687,Z687⟩,⟨Z1779,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1779,Z1779⟩,⟨(R Z2450 u127 127),(R (R Z6795 u68 68) u82 82),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3471,(R Z7284 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z943,(R Z4952 u93 93),Z943,Z943⟩,⟨Z1936,Z5684,Z1936,Z1936⟩,⟨(R Z2661 u116 116),(R Z6878 u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3760,Z7453,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3776,Z7461,(R u1 Z12 1)⟩,⟨(R Z966 u84 84),Z4960,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1948,(R (R Z5692 u63 63) u127 127),Z1948,Z1948⟩,⟨Z2667,Z6888,Z2667,Z2667⟩⟩,⟨⟨Z294,Z4207,Z7601,Z294⟩,⟨(R u20 Z1195 20),(R Z5209 u96 96),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2171,Z5802,Z2171,Z2171⟩,⟨Z2890,(R Z6980 u116 116),Z2890,Z2890⟩⟩,⟨⟨Z500,Z4596,(R Z7803 u104 104),Z500⟩,⟨Z1555,Z5451,Z1555,Z1555⟩,⟨Z2276,(R (R Z6717 u68 68) u82 82),Z2276,Z2276⟩,⟨(R u62 Z3191 62),Z7137,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4835 u76 76) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1792,(R Z5588 u96 96),Z1792,Z1792⟩,⟨Z2459,(R (R (R Z6801 u68 68) u82 82) u104 104),Z2459,Z2459⟩,⟨Z3508,(R Z7293 u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R Z7490 u82 82),(R u65 Z29 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z4980 u96 96),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u7 Z1984 7),Z5715,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2683,(R Z6907 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z325 71),Z4362,(R Z7641 u116 116),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5242 u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2209,(R (R Z5837 u63 63) u127 127),Z2209,Z2209⟩,⟨(R u57 Z2940 57),Z7023,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z553,(R (R Z4672 u63 63) u127 127),(R (R Z7846 u104 104) u116 116),Z553⟩,⟨(R u1 Z1672 1),(R (R Z5487 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2334,(R Z6735 u68 68),Z2334,Z2334⟩,⟨Z3335,(R Z7174 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z740 71),(R Z4857 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,(R (R (R Z5607 u63 63) u96 96) u127 127),Z1821,Z1821⟩,⟨(R Z2505 u104 104),(R Z6823 u68 68),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3613,Z7339,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R (R (R Z7529 u28 28) u82 82) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1101,Z4997,Z1101,Z1101⟩,⟨Z2041,Z5740,Z2041,Z2041⟩,⟨(R u62 Z2783 62),(R Z6927 u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4466 u63 63) u96 96) u127 127),Z7729,(R u7 Z343 7)⟩,⟨(R Z1365 u28 28),Z5265,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2237,(R (R Z5868 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7051 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z625,(R (R Z4737 u76 76) u93 93),Z625,Z625⟩,⟨Z1726,(R (R Z5519 u93 93) u96 96),Z1726,Z1726⟩,⟨(R u62 Z2365 62),(R Z6758 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3385,Z7216,Z3385,Z3385⟩⟩,⟨⟨Z779,(R (R (R Z4882 u63 63) u76 76) u127 127),Z779,Z779⟩,⟨Z1837,(R Z5635 u96 96),Z1837,Z1837⟩,⟨Z2570,(R (R Z6845 u28 28) u68 68),Z2570,Z2570⟩,⟨Z3670,(R Z7402 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4045 u63 63) u76 76) u127 127),(R (R Z7562 u82 82) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5028 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z5771,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2825,(R Z6950 u82 82),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4512 u63 63) u127 127),Z7772,(R u65 Z431 65)⟩,⟨Z1393,(R (R Z5306 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2253,Z6335,Z2253,Z2253⟩,⟨(R (R Z3093 u28 28) u64 64),Z7075,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z667,(R Z4781 u76 76),Z667,Z667⟩,⟨Z1756,(R Z5556 u93 93),Z1756,Z1756⟩,⟨Z2405,(R Z6780 u68 68),Z2405,Z2405⟩,⟨Z3443,Z7261,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z849 65),(R Z4923 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z5661,Z1902,Z1902⟩,⟨Z2623,(R (R Z6864 u68 68) u104 104),Z2623,Z2623⟩,⟨Z3732,Z7440,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R Z7469 u104 104),(R u1 Z16 1)⟩,⟨(R u20 Z971 20),(R (R Z4966 u93 93) u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1956,(R (R Z5697 u63 63) u127 127),Z1956,Z1956⟩,⟨Z2671,Z6892,Z2671,Z2671⟩⟩,⟨⟨Z298,(R (R Z4251 u63 63) u127 127),(R Z7607 u104 104),Z298⟩,⟨Z1202,(R (R Z5222 u93 93) u96 96),Z1202,Z1202⟩,⟨Z2180,(R (R Z5810 u63 63) u127 127),Z2180,Z2180⟩,⟨(R Z2900 u64 64),(R Z6992 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z519,Z4610,(R (R Z7810 u104 104) u116 116),Z519⟩,⟨Z1564,Z5456,Z1564,Z1564⟩,⟨Z2285,(R Z6722 u68 68),Z2285,Z2285⟩,⟨(R u126 Z3201 126),Z7146,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4839 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1797,(R Z5592 u96 96),Z1797,Z1797⟩,⟨(R Z2475 u64 64),(R Z6806 u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3519,Z7298,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R Z7498 u82 82),(R u65 Z33 65)⟩,⟨(R Z1046 u53 53),(R Z4984 u96 96),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),Z5723,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2746 117),Z6913,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4372 u93 93) u96 96),(R Z7658 u116 116),(R u71 Z329 71)⟩,⟨(R u90 Z1317 90),Z5247,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2217,(R (R Z5842 u63 63) u127 127),Z2217,Z2217⟩,⟨(R u57 Z2945 57),Z7031,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z561,(R (R Z4692 u63 63) u127 127),Z561,Z561⟩,⟨(R u65 Z1692 65),Z5494,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2344 u125 125),(R Z6741 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3351,Z7191,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),(R Z4861 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1825,(R Z5614 u96 96),Z1825,Z1825⟩,⟨(R u57 Z2516 57),(R (R Z6829 u28 28) u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3617,Z7363,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3976 u76 76),(R Z7536 u82 82),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5002,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2052,Z5750,Z2052,Z2052⟩,⟨(R u62 Z2790 62),(R Z6932 u82 82),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4471,(R (R Z7736 u28 28) u104 104),(R u71 Z368 71)⟩,⟨Z1372,Z5274,Z1372,Z1372⟩,⟨Z2241,(R (R Z6023 u68 68) u116 116),Z2241,Z2241⟩,⟨(R u57 Z3022 57),(R Z7058 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z638,(R Z4742 u76 76),Z638,Z638⟩,⟨Z1740,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1740,Z1740⟩,⟨(R u126 Z2380 126),(R (R Z6762 u68 68) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,(R Z7225 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z799,(R Z4887 u76 76),Z799,Z799⟩,⟨Z1846,(R Z5640 u96 96),Z1846,Z1846⟩,⟨Z2582,(R Z6850 u68 68),Z2582,Z2582⟩,⟨Z3689,(R (R Z7409 u82 82) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z247,Z4064,Z7575,Z247⟩,⟨(R u71 Z1163 71),(R (R Z5035 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2131,Z5777,Z2131,Z2131⟩,⟨(R u117 Z2852 117),Z6964,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4549 u63 63) u127 127),Z7779,(R Z461 u26 26)⟩,⟨Z1461,(R (R Z5418 u93 93) u96 96),Z1461,Z1461⟩,⟨Z2257,Z6499,Z2257,Z2257⟩,⟨Z3107,(R Z7084 u82 82),Z3107,Z3107⟩⟩,⟨⟨Z677,(R Z4807 u76 76),Z677,Z677⟩,⟨Z1760,(R Z5564 u93 93),Z1760,Z1760⟩,⟨Z2429,(R Z6786 u68 68),Z2429,Z2429⟩,⟨Z3451,Z7266,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z856 65),Z4929,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1914 117),Z5665,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2637,(R Z6868 u68 68),Z2637,Z2637⟩,⟨Z3738,(R Z7445 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R Z7477 u116 116),(R u65 Z21 65)⟩,⟨(R u20 Z977 20),(R Z4970 u93 93),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1969,Z5705,Z1969,Z1969⟩,⟨(R u20 Z2675 20),(R Z6896 u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z310 7),Z4322,(R Z7616 u116 116),(R u7 Z310 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5229 u93 93),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2187 u122 122),Z5817,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z2925 u104 104) u116 116),Z7003,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R Z541 u76 76),Z4628,(R Z7824 u104 104),(R Z541 u76 76)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5463 u63 63) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R Z2293 u76 76),(R (R Z6726 u68 68) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3301 126),Z7155,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4843 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1813,(R Z5598 u96 96),Z1813,Z1813⟩,⟨Z2486,(R Z6811 u68 68),Z2486,Z2486⟩,⟨Z3572,Z7320,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R (R Z7512 u28 28) u82 82),(R u1 Z40 1)⟩,⟨(R Z1070 u93 93),(R Z4989 u96 96),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2016 71),Z5729,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2761 117),Z6919,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4417 u63 63) u93 93) u127 127),Z7701,(R u71 Z333 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5252,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2222,Z5854,Z2222,Z2222⟩,⟨(R u121 Z2956 121),Z7038,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4708 u63 63) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1700 65),(R (R Z5502 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2348,(R Z6749 u68 68),Z2348,Z2348⟩,⟨Z3372,Z7199,Z3372,Z3372⟩⟩,⟨⟨Z758,(R Z4866 u76 76),Z758,Z758⟩,⟨Z1829,(R Z5619 u96 96),Z1829,Z1829⟩,⟨(R u121 Z2542 121),(R Z6835 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3632,(R Z7372 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4010 u76 76),(R (R Z7544 u82 82) u116 116),(R u20 Z158 20)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5010,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u57 Z2089 57),Z5755,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6936 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4478,(R (R Z7746 u28 28) u116 116),(R u65 Z415 65)⟩,⟨Z1377,(R (R Z5291 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2245,Z6077,Z2245,Z2245⟩,⟨(R u121 Z3046 121),(R Z7063 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4748 u76 76),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1746,(R Z5537 u93 93),Z1746,Z1746⟩,⟨(R u126 Z2388 126),(R Z6770 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,Z7244,Z3425,Z3425⟩⟩,⟨⟨(R Z808 u96 96),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z5651 u63 63) u96 96) u127 127),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z6854 u68 68) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3707,Z7420,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z285,Z4076,Z7585,Z285⟩,⟨(R u71 Z1171 71),Z5040,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R (R Z5782 u63 63) u127 127),Z2151,Z2151⟩,⟨Z2858,Z6970,Z2858,Z2858⟩⟩,⟨⟨Z473,Z4556,(R (R Z7789 u104 104) u116 116),Z473⟩,⟨(R u62 Z1504 62),(R Z5432 u96 96),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2261,(R Z6535 u28 28),Z2261,Z2261⟩,⟨(R Z3120 u122 122),Z7098,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z682,(R (R Z4816 u76 76) u93 93),Z682,Z682⟩,⟨Z1764,(R Z5572 u93 93),Z1764,Z1764⟩,⟨Z2440,(R (R Z6791 u68 68) u116 116),Z2440,Z2440⟩,⟨Z3458,Z7275,Z3458,Z3458⟩⟩,⟨⟨Z917,Z4934,Z917,Z917⟩,⟨Z1927,Z5673,Z1927,Z1927⟩,⟨Z2658,(R (R Z6874 u68 68) u104 104),Z2658,Z2658⟩,⟨Z3757,(R Z7449 u28 28),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,Z7483,(R u65 Z25 65)⟩,⟨(R u20 Z986 20),(R Z4976 u93 93),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1974 u104 104),Z5710,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u20 Z2679 20),(R Z6903 u82 82),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z320 71),Z4342,Z7627,(R u71 Z320 71)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5236 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2196,Z5823,Z2196,Z2196⟩,⟨(R (R Z2929 u104 104) u116 116),Z7019,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z547,(R (R Z4648 u63 63) u127 127),(R (R Z7835 u104 104) u116 116),Z547⟩,⟨(R (R Z1629 u28 28) u64 64),Z5475,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2316,(R Z6731 u68 68),Z2316,Z2316⟩,⟨Z3319,(R Z7164 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),(R Z4849 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1817,(R Z5602 u96 96),Z1817,Z1817⟩,⟨Z2499,(R (R Z6816 u68 68) u116 116),Z2499,Z2499⟩,⟨Z3589,Z7329,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R Z7520 u82 82) u116 116),(R u65 Z66 65)⟩,⟨Z1082,Z4993,Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z5733,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6923,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4423 u96 96),(R Z7723 u104 104),(R u7 Z338 7)⟩,⟨Z1361,Z5258,Z1361,Z1361⟩,⟨Z2226,(R (R Z5861 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u121 Z2963 121),Z7044,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z605,(R (R Z4731 u63 63) u127 127),Z605,Z605⟩,⟨Z1706,(R (R Z5510 u93 93) u96 96),Z1706,Z1706⟩,⟨(R u62 Z2358 62),(R Z6753 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3378,(R Z7204 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z774,(R Z4871 u76 76),Z774,Z774⟩,⟨Z1833,(R Z5626 u96 96),Z1833,Z1833⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6840 u28 28) u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3647,Z7384,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4026 u76 76),(R (R Z7557 u82 82) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5014,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R (R Z5760 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2813 126),(R Z6941 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4494,(R (R Z7759 u28 28) u104 104),(R u65 Z424 65)⟩,⟨Z1389,(R (R Z5297 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2249,Z6127,Z2249,Z2249⟩,⟨(R u121 Z3059 121),Z7070,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,(R Z4774 u76 76),Z654,Z654⟩,⟨Z1752,(R Z5548 u93 93),Z1752,Z1752⟩,⟨(R u126 Z2394 126),(R (R Z6774 u68 68) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3433,(R Z7253 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u1 Z817 1),(R Z4901 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1894 u53 53),Z5656,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R Z2612 u82 82) u116 116) u122 122),(R Z6859 u68 68),(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R (R Z2612 u82 82) u116 116) u122 122)⟩,⟨Z3713,Z7435,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z290,Z4102,(R (R Z7592 u28 28) u104 104),Z290⟩,⟨Z1182,(R (R Z5050 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2161,(R (R Z5795 u63 63) u127 127),Z2161,Z2161⟩,⟨Z2878,Z6975,Z2878,Z2878⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4587 u63 63) u127 127),(R Z7798 u104 104),(R u90 Z485 90)⟩,⟨(R u62 Z1516 62),(R (R (R Z5442 u63 63) u96 96) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2270,(R Z6713 u68 68),Z2270,Z2270⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7119,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z689,(R (R Z4828 u76 76) u96 96),Z689,Z689⟩,⟨Z1787,(R Z5584 u93 93),Z1787,Z1787⟩,⟨(R Z2451 u127 127),(R (R (R Z6796 u28 28) u68 68) u82 82),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3472,(R (R Z7285 u104 104) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z954,(R Z4953 u96 96),Z954,Z954⟩,⟨Z1937,(R (R Z5686 u63 63) u127 127),Z1937,Z1937⟩,⟨(R Z2662 u116 116),(R (R Z6879 u68 68) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3762,(R Z7456 u104 104),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31185 ok31185)
