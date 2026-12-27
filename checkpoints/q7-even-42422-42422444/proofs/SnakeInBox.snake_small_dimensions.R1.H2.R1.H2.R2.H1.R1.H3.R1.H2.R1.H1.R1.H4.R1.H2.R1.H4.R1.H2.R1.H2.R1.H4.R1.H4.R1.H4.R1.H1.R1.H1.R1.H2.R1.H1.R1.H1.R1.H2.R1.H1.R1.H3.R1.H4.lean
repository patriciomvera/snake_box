import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s33055 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359091) (lf 108863999836230) (lf 90117)) (node (lf 819750800901554310) (lf 15435874328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 8855464081656258527296) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288167125515646877738) (lf 909801896888844296) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 614411) (lf 837769595577647158) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 1008892085552283676) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 125358016593996) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 101164465848332) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 1026915280154820652) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 9150621013826612281444) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227913) (lf 891813891356016662) (lf 3227913) (lf 3227913))) (node (node (lf 10478164998020038606860) (lf 1026915279751708696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15235342531) (lf 7379562422871689527354) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564942040) (lf 7969669054559328321544) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522881) (lf 101166210482214) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3473789) (lf 7305793463174249873470) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 7379517370382741323804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118760746303624) (lf 954873077937373256) (lf 118760746303624) (lf 118760746303624)) (node (lf 15906676941) (lf 7010429357724455305228) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835717) (lf 12214919222) (lf 112711552835717) (lf 112711552835717)) (node (lf 1080961229026328720) (lf 7379517379178834346028) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5704933443) (lf 14227783764) (lf 5704933443) (lf 5704933443)) (node (lf 16712130791) (lf 7969669061156398088212) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 1035951068926492768) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 837769593363054646) (lf 4094009373) (lf 4094009373)) (node (lf 136354006204616) (lf 136355548954736) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195157) (lf 909809593470238742) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 105558888153112) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 8855392020763685584954) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604257418583777348) (lf 7969741112153366380552) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3342667) (lf 8191327237512327004198) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 126452897726488) (lf 972885278631592004) (lf 10000343173)) (node (lf 11068532865974057410572) (lf 864776896133988380) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 51132727140365) (lf 8855464086054305038408) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407076245678) (lf 6493947545257412608012) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 1116998270033264704) (lf 1433739) (lf 1433739)) (node (lf 1466517) (lf 8412580083304722071596) (lf 1466517) (lf 1466517)) (node (lf 119311307530389) (lf 1080980466318524500) (lf 119311307530389) (lf 119311307530389)) (node (lf 140754200232120) (lf 855785094202769428) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 86871553228934) (lf 1080990363466727526) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911309471) (lf 9150503894947532996662) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321693) (lf 118755108388952) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 7969759136447480545306) (lf 3375389) (lf 3375389))) (node (node (lf 15100780689) (lf 1008918473160097816) (lf 15100780689) (lf 15100780689)) (node (lf 8412670170696942895236) (lf 126456320278586) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 792708306576998408) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178841) (lf 855785096081817648) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 8412634117704157593628) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 954875278302806092) (lf 1695823) (lf 1695823)) (node (lf 132507124990128) (lf 7231889365801174908940) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 9731940489) (lf 112159246434380) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 112161729380396) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 1117024657037197398) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018081) (lf 972858890352525332) (lf 17249018081) (lf 17249018081))) (node (node (lf 10404224882845061103626) (lf 16644104312) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 17248559295) (lf 1008906379203444790) (lf 17248559295) (lf 17248559295)) (node (lf 1576312652513853518) (lf 6124985639985762959368) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3408183) (lf 6494019617145101828134) (lf 3408183) (lf 3408183))) (node (node (lf 12013887651) (lf 7114244120) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177349128326) (lf 9150503900445091135552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032807) (lf 855758701360300040) (lf 8121032807) (lf 8121032807)) (node (lf 3457381) (lf 96764003221552) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 1071965575314260038) (lf 155659)) (node (lf 8486322024707295297670) (lf 16107044888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874249) (lf 1116998268758081600) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742821) (lf 999873890375827464) (lf 7315742821) (lf 7315742821))) (node (node (lf 1663115) (lf 954863185621057590) (lf 1663115) (lf 1663115)) (node (lf 62126769446957) (lf 1026906484061798428) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 1080976068272013388) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 7969885229540465754124) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 14228217940) (lf 1220629) (lf 1220629)) (node (lf 94905178115550791936065562) (lf 1035922479409578028) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526963769417) (lf 15301689444) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 101165136936982) (lf 3195149) (lf 3195149))) (node (node (lf 14832345243) (lf 11543085080) (lf 14832345243) (lf 14832345243)) (node (lf 1613893) (lf 7527172404258653405242) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 7010456377123196321800) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 1071957877524906022) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 9060401163) (lf 8781532989073698357310) (lf 1335443)) (node (lf 6862972516324592599178) (lf 8412535038512355262492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291179273090748661770) (lf 954873079279550536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1957999) (lf 666609716033650700) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 918836587893719098) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 8855256905078282829868) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 8855446078252865290324) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 6272640663966070390804) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 15033171979) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 8855301946572114755638) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832722075) (lf 765696606900404250) (lf 14832722075) (lf 14832722075)) (node (lf 3211543) (lf 999881587628425238) (lf 3211543) (lf 3211543))) (node (node (lf 1564831) (lf 918844280247222296) (lf 1564831) (lf 1564831)) (node (lf 125907840344261) (lf 1116994970223034426) (lf 125907840344261) (lf 125907840344261)) (node (lf 129757741859012) (lf 6494019600652427411464) (lf 129757741859012) (lf 129757741859012)) (node (lf 3178833) (lf 7305703380186586021930) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155205) (lf 136348502523928) (lf 108858631127110) (lf 1155205)) (node (lf 11611234445) (lf 105563585773596) (lf 11611234445) (lf 11611234445)) (node (lf 130305886871749) (lf 9150620998433449492552) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856716849) (lf 7969687071156861091852) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695879) (lf 918844284475113544) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 105564659515436) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237829) (lf 136353669906516) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007709) (lf 7969849205141493235732) (lf 1007709) (lf 1007709))) (node (node (lf 48929945346069) (lf 15435874315) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299262110) (lf 8412670160794827784246) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843421) (lf 5682227753418909384712) (lf 1843421) (lf 1843421)) (node (lf 3522845) (lf 101165405372442) (lf 3522845) (lf 3522845))) (node (node (lf 123155906789520) (lf 13690830872) (lf 123155906789520) (lf 123155906789520)) (node (lf 56630687899719) (lf 7527172407557188288576) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 8781442887394336833544) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244383) (lf 972878686393663536) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1677860873) (lf 819749699241558060) (lf 1677860873) (lf 1677860873)) (node (lf 7449468967) (lf 8265096193911231774748) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 1008918473160179788) (lf 7449747535) (lf 7449747535)) (node (lf 958515) (lf 8191120057635816423436) (lf 958515) (lf 958515))) (node (node (lf 11879456905) (lf 112157300195339) (lf 11879456905) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 8855392013067104190508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 8855464099248444571744) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248821441) (lf 6494001593950499291158) (lf 17248821441) (lf 17248821441))) (node (node (lf 102814874558611) (lf 864776894657298456) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248559281) (lf 8486529194683838267446) (lf 17248559281) (lf 17248559281)) (node (lf 15101321423) (lf 7305577260705321746440) (lf 15101321423) (lf 15101321423)) (node (lf 3391803) (lf 765703203097755686) (lf 3391803) (lf 3391803))) (node (node (lf 1876131) (lf 1026943867054456856) (lf 1876131) (lf 1876131)) (node (lf 57729259987013) (lf 8412670166292385923136) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161893) (lf 8781505937789120135176) (lf 7584161893) (lf 7584161893)) (node (lf 3359083) (lf 882809992917844030) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 122058139484240) (lf 1106053)) (node (lf 7046832137) (lf 7084324429206577840156) (lf 7046832137) (lf 7046832137)) (node (lf 119310502125765) (lf 136352327729216) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584194637) (lf 999873891047030792) (lf 7584194637) (lf 7584194637))) (node (node (lf 42333143932933) (lf 1026920779927552054) (lf 42333143932933) (lf 42333143932933)) (node (lf 132503030849709) (lf 1080949679992946716) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 131955086458956) (lf 62128917192777) (lf 62128917192777)) (node (lf 958549) (lf 972854492306014220) (lf 958549) (lf 958549))) (node (node (lf 83418980732527781374738436) (lf 126452897726550) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 104466155389082) (lf 1116987273641803820) (lf 104466155389082) (lf 104466155389082)) (node (lf 103971162662587912732344344) (lf 1080990361923174502) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326221) (lf 8191210135125922136086) (lf 3326221) (lf 3326221))) (node (node (lf 14832345237) (lf 1116992771199516696) (lf 14832345237) (lf 14832345237)) (node (lf 55531042086981) (lf 8265060181606887161914) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 8191047997842755108872) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 855775195645329446) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 109960223064088) (lf 972881980096708670) (lf 1089541)) (node (lf 837765199679471754) (lf 100066027552796) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980291) (lf 109958277021768) (lf 13758980291) (lf 13758980291)) (node (lf 13503516619794991923246) (lf 5682272791614206427148) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647179) (lf 1080966174479351866) (lf 647179) (lf 647179)) (node (lf 1466531) (lf 8412553061706957799468) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 1026937270387376212) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988130267224) (lf 7453232284685629177876) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 47830836387863) (lf 125353654567012) (lf 47830836387863) (lf 47830836387863)) (node (lf 11732417495893667069982) (lf 900819986804178998) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060556353738) (lf 855780694075883568) (lf 122060556353738) (lf 122060556353738)) (node (lf 3408153) (lf 7305658335394219212826) (lf 3408153) (lf 3408153))) (node (node (lf 14966579355) (lf 1026930672914726936) (lf 14966579355) (lf 14966579355)) (node (lf 125907571875973) (lf 1008908578226700346) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 7305676339897124077576) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 891813892698193962) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1613957) (lf 819740903148535836) (lf 118754235842640) (lf 1613957)) (node (lf 15906250925) (lf 8265042150715703230492) (lf 15906250925) (lf 15906250925)) (node (lf 121509793800333) (lf 13422641224) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992464) (lf 7010510422517748121612) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842271574581133446) (lf 1035937874518523976) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 8855337969871575646252) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990910679573217476) (lf 125351439925334) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 892989) (lf 882786896194338836) (lf 892989) (lf 892989))) (node (node (lf 10330573011789929414664) (lf 136348770959466) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047702576) (lf 9150539923744552026166) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305045) (lf 7010393326728413020168) (lf 15101305045) (lf 15101305045)) (node (lf 3522857) (lf 8191210137324945391642) (lf 3522857) (lf 3522857))) (node (node (lf 2886000675) (lf 1035944469373550616) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 8486403099391829803072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243941) (lf 101164197216264) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408225) (lf 7305766433879904206896) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79174032212100) (lf 954857688062918700) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819243183) (lf 9150539909450900865052) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 8412724216084984234060) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 7453277316283856453644) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 116557292945492) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1026915279752052780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 126458870415456) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 8191102048734865047574) (lf 3350935) (lf 3350935))) (node (node (lf 12550660251) (lf 1026906483658555416) (lf 12550660251) (lf 12550660251)) (node (lf 5033730115) (lf 125356540198966) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517712) (lf 6124994647185017716744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 7305703377987562766374) (lf 3277119) (lf 3277119))) (node (node (lf 125355869618308) (lf 15033171992) (lf 125355869618308) (lf 125355869618308)) (node (lf 44535120453641) (lf 1008911876090413120) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642313) (lf 7969876220142187741192) (lf 66528037642313) (lf 66528037642313)) (node (lf 3285391) (lf 104465953521726) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 118759604682840) (lf 1597573)) (node (lf 58827831877675) (lf 774704904928591900) (lf 58827831877675) (lf 58827831877675)) (node (lf 118760746303684) (lf 8486421118188385828936) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315497005) (lf 6124985642184786214924) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017446539126980612) (lf 1080963975187660854) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833297) (lf 131951865233436) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461298454544) (lf 1035944469373567060) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147447) (lf 6272568606372032331796) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 1106006) (lf 10537312403) (lf 10537312403)) (node (lf 4094124077) (lf 136350985551916) (lf 4094124077) (lf 4094124077)) (node (lf 136903762026697) (lf 136354877866086) (lf 136903762026697) (lf 136903762026697)) (node (lf 3260687) (lf 882787995705966614) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 1026922976333217816) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943860034904068) (lf 8265096210403906191418) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280644) (lf 7010510420318724866056) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162443) (lf 8191246172719034187814) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 123154362794008) (lf 7969885260326791331908) (lf 1409392645)) (node (lf 11068532865974057410602) (lf 8855274910680699322396) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 44535388921925) (lf 9150593976835685220424) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957436235950) (lf 7453160222693544607756) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1302673) (lf 12483387450) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 102266124582956) (lf 12282388627) (lf 12282388627)) (node (lf 102762974708232082422267924) (lf 1035944469642133588) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140754200477912) (lf 828755799856988180) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 84023517546404981246148614) (lf 1117018061242564708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115691405471) (lf 7822338321638029361206) (lf 106115691405471) (lf 106115691405471)) (node (lf 122059885199514) (lf 104465953628222) (lf 122059885199514) (lf 122059885199514)) (node (lf 3195163) (lf 828755800259641370) (lf 3195163) (lf 3195163))) (node (node (lf 12953313437) (lf 1117002666804314136) (lf 12953313437) (lf 12953313437)) (node (lf 125908377182341) (lf 1026922976736215098) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 765686710423339016) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490133) (lf 1071957877793341482) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 1035913685262712860) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 9150485866255372320796) (lf 3288719403) (lf 3288719403)) (node (lf 1062962225558880396) (lf 954875276960628812) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192107185) (lf 7969741114352389636108) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435957261) (lf 1117002667811340360) (lf 5435957261) (lf 5435957261)) (node (lf 135802505339063) (lf 8412634126500250615852) (lf 135802505339063) (lf 135802505339063)) (node (lf 990910679573102740) (lf 1117019159478976598) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2105565) (lf 7969885233938512265236) (lf 2105565) (lf 2105565))) (node (node (lf 32437673631771) (lf 1117024658312331376) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691389105) (lf 1116992771199778870) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832803997) (lf 630578719991365640) (lf 14832803997) (lf 14832803997)) (node (lf 3440941) (lf 7969903251635556663322) (lf 3440941) (lf 3440941))) (node (node (lf 1859747) (lf 14227767320) (lf 1859747) (lf 1859747)) (node (lf 927851487757353094) (lf 8412634137495366893632) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66528037642343) (lf 1071957875511640072) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539297) (lf 8781505959779352690736) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1138699) (lf 1116987274916986924) (lf 1138699) (lf 1138699)) (node (lf 16040452267) (lf 1080949679992782876) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 123158993305676) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 116555346771979) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 8412724198492798189612) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106505241) (lf 131956428636256) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 7969786155846221561878) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 864785690750451736) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 12214681654) (lf 14161584323) (lf 14161584323)) (node (lf 15101321437) (lf 7010438362724686807048) (lf 15101321437) (lf 15101321437)) (node (lf 3408193) (lf 855785095410728998) (lf 3408193) (lf 3408193))) (node (node (lf 6912663591) (lf 1117018059967332376) (lf 6912663591) (lf 6912663591)) (node (lf 48933703852101) (lf 8486511185782886891584) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930564976683) (lf 7969885227341442498568) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408241) (lf 972885284000301124) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 972886383511928902) (lf 155653)) (node (lf 1035923583015338118) (lf 131948912394264) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259970569) (lf 9150611986836148224064) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288176132714901618730) (lf 8191264170624869285896) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1155211) (lf 900819990092513334) (lf 1155211) (lf 1155211)) (node (lf 4362477615) (lf 8855446047466539712540) (lf 4362477615) (lf 4362477615)) (node (lf 62127843434573) (lf 1035940071595622476) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 7453340366678639755276) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1117009265149542484) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 8855464070661142249516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426865737) (lf 126459138850916) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 101165136740374) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663780156267462668) (lf 94565113888792) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161633475) (lf 8412580091001303466042) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 8191029983444245594120) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 972878685722574886) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3506557) (lf 882809985938522174) (lf 1204363)) (node (lf 102816082665643) (lf 7527091322972686172188) (lf 102816082665643) (lf 102816082665643)) (node (lf 118760746287240) (lf 8265096218100487585864) (lf 118760746287240) (lf 118760746287240)) (node (lf 15906676909) (lf 7231790286609372577804) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552966797) (lf 12214255627) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855301943827497320592) (lf 7527091331768779194412) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5704933395) (lf 8412724220483030745172) (lf 5704933395) (lf 5704933395)) (node (lf 16712130743) (lf 675621314945531924) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295474325) (lf 1080987064931844192) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 8855274924974350483510) (lf 1564735) (lf 1564735)) (node (lf 136354476007624) (lf 747674511809495052) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227925) (lf 972859988790345750) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 1026926274868150296) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 9150539925943575281722) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676963) (lf 8191102041038283653128) (lf 15906676963) (lf 15906676963)) (node (lf 3375437) (lf 972868785957175334) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122437) (lf 126453166161944) (lf 8781560015069509140550) (lf 1122437)) (node (lf 11879686315) (lf 8412580074508629049372) (lf 11879686315) (lf 11879686315)) (node (lf 100344827939109294114947084) (lf 9150611991234194735176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974385) (lf 7231817308207136849932) (lf 1974385) (lf 1974385))) (node (node (lf 1695883) (lf 12886007872) (lf 1695883) (lf 1695883)) (node (lf 1515669) (lf 864785693569187884) (lf 1515669) (lf 1515669)) (node (lf 121510330785989) (lf 14227947604) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007723) (lf 972878684514615316) (lf 1007723) (lf 1007723))) (node (node (lf 100066162565254) (lf 1080990363735162982) (lf 100066162565254) (lf 100066162565254)) (node (lf 7084410014100092207262) (lf 112162400469046) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6241820749) (lf 118755511042136) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 8191120065332397817882) (lf 3391773) (lf 3391773))) (node (node (lf 15101075613) (lf 1026932871938015256) (lf 15101075613) (lf 15101075613)) (node (lf 8412670172895966150788) (lf 12483117114) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805189808295) (lf 7969786148149640167432) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227993) (lf 882806693846089776) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1630343) (lf 1116978478823964700) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 918820093004709916) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 8855392030659290234956) (lf 5436465227) (lf 5436465227)) (node (lf 1153054011731837104) (lf 7305676342096147333132) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187981) (lf 1008918476045942860) (lf 1187981) (lf 1187981)) (node (lf 105015642742935) (lf 8265096202707324796972) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 16107044950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 6125012669280108625942) (lf 17249018049) (lf 17249018049))) (node (node (lf 87421711769747) (lf 16643981323) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953526449) (lf 8855446061760190873654) (lf 12953526449) (lf 12953526449)) (node (lf 12913153249393488019486) (lf 6493920521460625080328) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3424567) (lf 828755801064947750) (lf 3424567) (lf 3424567))) (node (node (lf 15235113123) (lf 131948912230424) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 112163071557696) (lf 1646665) (lf 1646665)) (node (lf 7047274569) (lf 7969849198544423469064) (lf 7047274569) (lf 7047274569)) (node (lf 3506533) (lf 972874283515314224) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3424633) (lf 111063023091786) (lf 286739)) (node (lf 3288653833) (lf 16643981336) (lf 3288653833) (lf 3288653833)) (node (lf 57730333745161) (lf 12885770304) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742797) (lf 74773770665992) (lf 7315742797) (lf 7315742797))) (node (node (lf 1155085) (lf 954863185889493046) (lf 1155085) (lf 1155085)) (node (lf 4362477585) (lf 125354795368476) (lf 4362477585) (lf 4362477585)) (node (lf 62127843418185) (lf 1117004865827848268) (lf 62127843418185) (lf 62127843418185)) (node (lf 135255098540210) (lf 909804095912099852) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 46731190542357) (lf 123154362794070) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 8855473077860397006892) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287234073) (lf 9150666049822886068324) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 1071957876451164182) (lf 3244301) (lf 3244301))) (node (node (lf 86322065875085) (lf 954863182198259736) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412161093) (lf 9150485882748046737466) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 7231817306008113594376) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 7305766428382346068006) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 136348770959367) (lf 7969885257028256448574) (lf 1597587)) (node (lf 783720904639398026) (lf 819740901202378780) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12175328513094859710474) (lf 9150539933640156676168) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 62129856929895) (lf 8191020978444014092300) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046286980775231620) (lf 1026922978950807610) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 100067101294636) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 9150593983432754987092) (lf 1728707) (lf 1728707)) (node (lf 13872496543863466164312) (lf 6494001592850987663380) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 17044108140563) (lf 1035953267949748324) (lf 17044108140563) (lf 17044108140563)) (node (lf 35738356211759) (lf 105565330604086) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967005387) (lf 101166479220778) (lf 14967005387) (lf 14967005387)) (node (lf 3227927) (lf 6272640667264605274138) (lf 3227927) (lf 3227927))) (node (node (lf 1826975) (lf 954873077803057176) (lf 1826975) (lf 1826975)) (node (lf 112713432342661) (lf 12482953274) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 828755799051681800) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 7453277332776530870314) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 1105944) (lf 972886378143219782) (lf 13221601413)) (node (lf 15906218155) (lf 7527172387765978988572) (lf 15906218155) (lf 15906218155)) (node (lf 112713566560397) (lf 126457259802696) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722695761) (lf 6272640659568023879692) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1433759) (lf 109960223178824) (lf 1433759) (lf 1433759)) (node (lf 11437260579116744491030) (lf 7527172396562072010796) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510599237781) (lf 1026943867054456918) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007677) (lf 855765300040679444) (lf 1007677) (lf 1007677))) (node (node (lf 48929945346057) (lf 15436177510) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144030826654) (lf 8486457137089800208438) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810645) (lf 6124949611188743929864) (lf 1810645) (lf 1810645)) (node (lf 3162407) (lf 7305766421785276301338) (lf 3162407) (lf 3162407))) (node (node (lf 123158188507292) (lf 116554004594712) (lf 123158188507292) (lf 123158188507292)) (node (lf 98530627489893313900199942) (lf 7822320312737077985344) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108012517094375590) (lf 855785093397463048) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 101166881767472) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899151881) (lf 819749699509993516) (lf 4899151881) (lf 4899151881)) (node (lf 7449600047) (lf 8412670146501176623132) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 1026932871938097228) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 765688909446594572) (lf 1007735) (lf 1007735))) (node (node (lf 1450129) (lf 112159515033676) (lf 1450129) (lf 1450129)) (node (lf 9076653869361651925158) (lf 9150539918246993887276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 125359358771296) (lf 48934106603593) (lf 48934106603593)) (node (lf 1157561459784024256) (lf 828753600967917590) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10537361555) (lf 900805692213133336) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119024) (lf 1026920777712959542) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123160269275294) (lf 666607517010395144) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440955) (lf 8781415882289246978086) (lf 3440955) (lf 3440955))) (node (node (lf 1417349) (lf 1035951066443415576) (lf 1417349) (lf 1417349)) (node (lf 40136939708425) (lf 954868681233039424) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 7305793433487435923464) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391851) (lf 891817192172601406) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 12348883024) (lf 1138821)) (node (lf 162734700625958) (lf 7379472334386467536924) (lf 162734700625958) (lf 162734700625958)) (node (lf 110514274869385) (lf 7822338331533634011208) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194605) (lf 1071931485487693832) (lf 7584194605) (lf 7584194605))) (node (node (lf 42334217805837) (lf 1035927978913873974) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607919) (lf 1116978477548781596) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553310987325458780586000) (lf 136353133035596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023543) (lf 8781623033578455236620) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 126453166162006) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 102816283967642) (lf 11543593004) (lf 102816283967642) (lf 102816283967642)) (node (lf 103972048137830297449857048) (lf 15435907174) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3162383) (lf 855766399552307222) (lf 3162383) (lf 3162383))) (node (node (lf 14832345229) (lf 12214255640) (lf 14832345229) (lf 14832345229)) (node (lf 97926090784102505085681668) (lf 8412634134196832010298) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 6272640657369000624136) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 8781505954281794551846) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 112159514787864) (lf 8781623061066245931070) (lf 872488965)) (node (lf 1417261) (lf 7084387479601361141788) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 1080973869248593992) (lf 13893198019) (lf 13893198019)) (node (lf 132507192058063) (lf 6272568601973985820684) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 837764095804915756) (lf 1466515) (lf 1466515)) (node (lf 48933972254741) (lf 8855464092651374805076) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956299961) (lf 7969741118750436147220) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 47832447000599) (lf 1080989263955099748) (lf 47832447000599) (lf 47832447000599)) (node (lf 11732412989545260630046) (lf 900819988146356278) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060556353690) (lf 855780694478536752) (lf 122060556353690) (lf 122060556353690)) (node (lf 3490073) (lf 7453232287984164061210) (lf 3490073) (lf 3490073))) (node (node (lf 12819095703) (lf 1035937872303685656) (lf 12819095703) (lf 12819095703)) (node (lf 125908377247941) (lf 8855446063959214129210) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 7453250292487068925960) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 101166478917674) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 819740903416971292) (lf 122052770775120) (lf 1105927)) (node (lf 15906218125) (lf 8412616103305648078876) (lf 15906218125) (lf 15906218125)) (node (lf 130305886822541) (lf 9150666034429723279432) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992432) (lf 7231871351402665394188) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187857) (lf 1035937874786959432) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503480342) (lf 109962706092076) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 990910679573217428) (lf 1080989262411497558) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 761917) (lf 7969876226739257507860) (lf 761917) (lf 761917))) (node (node (lf 1261056275853262856) (lf 868363) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223028284) (lf 116560447045686) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305037) (lf 7231754255613330292744) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 7453367395972985421850) (lf 3309867) (lf 3309867))) (node (node (lf 1368227) (lf 116555346771992) (lf 1368227) (lf 1368227)) (node (lf 113812943986883) (lf 8855337980866691924032) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500755045) (lf 972878683709308936) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440993) (lf 855780691592855600) (lf 3440993) (lf 3440993)))) (node (node (node (lf 900799099506311300) (lf 94567060389932) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468655) (lf 116558702215196) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 8486511192379956658252) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 792710505600253964) (lf 1007715) (lf 1007715))) (node (node (lf 1812127763) (lf 1008922874092453972) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 1080958476085805100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 1080987063388291168) (lf 66526963769431) (lf 66526963769431)) (node (lf 3449251) (lf 747680008495218710) (lf 3449251) (lf 3449251))) (node (node (lf 12550627475) (lf 85769020735512) (lf 12550627475) (lf 12550627475)) (node (lf 5033746499) (lf 8855473083357955145782) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457348696) (lf 6272568599774962565128) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309887) (lf 7969786164642314584102) (lf 3309887) (lf 3309887))) (node (node (lf 1368103) (lf 1035953265466703896) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1026926274868330560) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121098345) (lf 882780300735184904) (lf 8121098345) (lf 8121098345)) (node (lf 3309935) (lf 891820490707484740) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 122058139566174) (lf 1138823)) (node (lf 58827831894059) (lf 8855211860285916020764) (lf 58827831894059) (lf 58827831894059)) (node (lf 972888033719779464) (lf 918844282260521032) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177957) (lf 6272559594774731063308) (lf 16175177957) (lf 16175177957))) (node (node (lf 112710479126669) (lf 1080963975456096310) (lf 112710479126669) (lf 112710479126669)) (node (lf 132504104607889) (lf 136349911810076) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461164236816) (lf 116555346788436) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986798679) (lf 6493929535256949604372) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 704523) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124061) (lf 7084387493895012302902) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930377) (lf 1117024657037197418) (lf 136904298930377) (lf 136904298930377)) (node (lf 3293455) (lf 7969876227838769135638) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 12482723864) (lf 4228112411) (lf 4228112411)) (node (lf 112713432342723) (lf 8412670162993851039802) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134604257418583777378) (lf 7305658325498614562824) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3195211) (lf 891803992664358950) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 123154631229464) (lf 891820485338775620) (lf 4630618117)) (node (lf 11068532859376786292748) (lf 9150422815860589019164) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388921869) (lf 123158724870216) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317645164718) (lf 675616915288408076) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433745) (lf 900825487919087680) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 7379562415175108132908) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726246480931749908) (lf 8855473099850629562452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140754200477880) (lf 7010555462912068419604) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84023517546408279781031942) (lf 15301640203) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691372719) (lf 918834385313693750) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810525) (lf 122058139672670) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 7010528444612839030810) (lf 3277083) (lf 3277083))) (node (node (lf 15100797085) (lf 13422362648) (lf 15100797085) (lf 15100797085)) (node (lf 8412670172896167502018) (lf 8855464078357723643962) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127008828350631) (lf 828759097586614280) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539285) (lf 8781541985277836836906) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 85771235967004) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 109961632350236) (lf 3288719399) (lf 3288719399)) (node (lf 1062970472097464460) (lf 8265096220299510841420) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419363505) (lf 747674510937079820) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288473609) (lf 1117002668079775816) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 918828889097732140) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 15435874390) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941725) (lf 891794097059708948) (lf 1941725) (lf 1941725))) (node (node (lf 32437539397651) (lf 16107044875) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953575609) (lf 12214517814) (lf 12953575609) (lf 12953575609)) (node (lf 14832738461) (lf 8190984947447971807240) (lf 14832738461) (lf 14832738461)) (node (lf 3457325) (lf 84669375315994) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 123151745466392) (lf 11476983971) (lf 11476983971)) (node (lf 8486430125394151096454) (lf 8486421113790339317824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 7231979435594699227144) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375461) (lf 882802290967740464) (lf 3375461) (lf 3375461)))) (node (node (node (lf 106507) (lf 11543085063) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 1116978477548617756) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 1026932872340865100) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 101164465651724) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 116557561544788) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 1008900881645305900) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882073) (lf 136354475212896) (lf 66526426882073) (lf 66526426882073)) (node (lf 3383707) (lf 792716004769005590) (lf 3383707) (lf 3383707))) (node (node (lf 51129237069837) (lf 900814488306286616) (lf 51129237069837) (lf 51129237069837)) (node (lf 15235326147) (lf 9150666024534118629430) (lf 15235326147) (lf 15235326147)) (node (lf 15101321433) (lf 7305586267904576503816) (lf 15101321433) (lf 15101321433)) (node (lf 3440961) (lf 882806693175001126) (lf 3440961) (lf 3440961))) (node (node (lf 88859811120685952352403462) (lf 15301640216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 9150593972437638709312) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076604459) (lf 8191246156226359771144) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441009) (lf 999906881764573252) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 999907981276201030) (lf 286725)) (node (lf 1035927981061849222) (lf 868376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333810761) (lf 125357211287616) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941613) (lf 909801898499457032) (lf 1941613) (lf 1941613))) (node (node (lf 1269899) (lf 918834388602028086) (lf 1269899) (lf 1269899)) (node (lf 4362477613) (lf 9150593952646429409308) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412361) (lf 8855473095452583051340) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 7969849200743446724620) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 14228185172) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 9150611975841031946284) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48933972287513) (lf 1080989262411546724) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 972878684648833046) (lf 3326217) (lf 3326217))) (node (node (lf 10537361557) (lf 1080958476085461016) (lf 10537361557) (lf 10537361557)) (node (lf 15235375299) (lf 9150449853951027707962) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 675614717875765256) (lf 6913040483) (lf 6913040483)) (node (lf 3178821) (lf 999900283486847014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3539325) (lf 7969876249829001691198) (lf 1335435)) (node (lf 102815948431523) (lf 819740899860201500) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 8412670170690432434248) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 7305577262904345001996) (lf 15906480301) (lf 15906480301))) (node (node (lf 6346382602072256233604) (lf 12214951990) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1080969475564880016) (lf 8412535047308448284716) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1745107) (lf 8486511196778003169364) (lf 1745107) (lf 1745107)) (node (lf 16577781943) (lf 6272586620770541846548) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 1117015862219309152) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244535) (lf 102266795671606) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117015867454554312) (lf 792714906532446228) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326229) (lf 82470352060438) (lf 3326229) (lf 3326229))) (node (node (lf 1302683) (lf 1080969471201902616) (lf 1302683) (lf 1302683)) (node (lf 125908377182403) (lf 116560715481146) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789637) (lf 747672311913824264) (lf 15369789637) (lf 15369789637)) (node (lf 3457357) (lf 828759099868315690) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 131950455947288) (lf 972886377069412422) (lf 13221568645)) (node (lf 97318390292621) (lf 864776897476165660) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114897932) (lf 125357748158536) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856913489) (lf 7305604284502109274124) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302663) (lf 12885426187) (lf 1302663) (lf 1302663)) (node (lf 12349489300) (lf 8855301941074556616748) (lf 12349489300) (lf 12349489300)) (node (lf 121510330785941) (lf 9150666041026793046100) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007675) (lf 999900282278887444) (lf 1007675) (lf 1007675))) (node (node (lf 819742003734659206) (lf 1117019160754192486) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 864796144299327662) (lf 954863182332723254) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6241820701) (lf 5460866824533992112136) (lf 6241820701) (lf 6241820701)) (node (lf 3440925) (lf 792718202181648410) (lf 3440925) (lf 3440925))) (node (node (lf 15101075601) (lf 1080976068271767576) (lf 15101075601) (lf 15101075601)) (node (lf 8412670172896167501956) (lf 131953878499386) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720846534) (lf 8191147077034557440008) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342681) (lf 891813893100847152) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1122313) (lf 10469212171) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 8855355975473992138780) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 9150539935839179931724) (lf 5436465223) (lf 5436465223)) (node (lf 140753663541424) (lf 7453250294686092181516) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 11879456909) (lf 1026932874555457612) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322647) (lf 8412670155297269645356) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511405016791359471638) (lf 16643981398) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248952545) (lf 7010456384819777716246) (lf 17248952545) (lf 17248952545))) (node (node (lf 102815008792731) (lf 16644137080) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197695665) (lf 9150593966940080570422) (lf 141300197695665) (lf 141300197695665)) (node (lf 12913153249393488019486) (lf 828743704423596040) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522871) (lf 7010528451209908797478) (lf 3522871) (lf 3522871))) (node (node (lf 1417379) (lf 136347495612440) (lf 1417379) (lf 1417379)) (node (lf 44535120453701) (lf 954868679890862144) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642341) (lf 8191210127429340741640) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539301) (lf 999895881279586352) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3449251) (lf 111063023288394) (lf 548883)) (node (lf 7046832167) (lf 6715389547731715719196) (lf 7046832167) (lf 7046832167)) (node (lf 99135754527527676485877828) (lf 9150666030031676768320) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742765) (lf 8191327221019652587528) (lf 7315742765) (lf 7315742765))) (node (node (lf 42333143965709) (lf 100064618528822) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583834161) (lf 8855473069064303984668) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192781) (lf 13691076684) (lf 62128917192781) (lf 62128917192781)) (node (lf 991349) (lf 7969903243938975268876) (lf 991349) (lf 991349))) (node (node (lf 46731190509573) (lf 125353386082390) (lf 46731190509573) (lf 46731190509573)) (node (lf 104466155454634) (lf 126455380754476) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769369) (lf 131956697071716) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260685) (lf 7305766419586253045782) (lf 3260685) (lf 3260685))) (node (node (lf 121506572230797) (lf 100061329932312) (lf 121506572230797) (lf 121506572230797)) (node (lf 55530505183301) (lf 109963645616186) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 7305604282303086018568) (lf 15369789635) (lf 15369789635)) (node (lf 3162439) (lf 7453340380972290916390) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 100064618266648) (lf 104460584615998) (lf 1597603)) (node (lf 837765199746654346) (lf 8855256896282189807644) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12175328513094792527882) (lf 116561655005256) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856897071) (lf 666609717644263436) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 139275) (lf 102263910383674) (lf 139275) (lf 139275)) (node (lf 1499315) (lf 7084387488397454164012) (lf 1499315) (lf 1499315)) (node (lf 1728659) (lf 123159530176596) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583272) (lf 828753600833699860) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 30238247673875) (lf 125351439925255) (lf 30238247673875) (lf 30238247673875)) (node (lf 35738356211743) (lf 7527172402059630149686) (lf 35738356211743) (lf 35738356211743)) (node (lf 14966939803) (lf 101166881873968) (lf 14966939803) (lf 14966939803)) (node (lf 3277079) (lf 828753601236353050) (lf 3277079) (lf 3277079))) (node (node (lf 10671579287) (lf 109956934729752) (lf 10671579287) (lf 10671579287)) (node (lf 125908377215173) (lf 8412724206189379584058) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 7010528434717234380808) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 792726999885283370) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1220741) (lf 196619) (lf 999907975907491910) (lf 1220741)) (node (lf 130303739125901) (lf 7822320292945868685340) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849485) (lf 1080973869248757832) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722695729) (lf 6494001588452941152268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1695903) (lf 1008916276754251848) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 900814489246040108) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 1117015860944044118) (lf 119311307415701) (lf 119311307415701)) (node (lf 958557) (lf 8781505944386189901844) (lf 958557) (lf 958557))) (node (node (lf 48929945329673) (lf 131950455947370) (lf 48929945329673) (lf 48929945329673)) (node (lf 860289795624386718) (lf 954863183674900534) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810637) (lf 6272523563778688778248) (lf 1810637) (lf 1810637)) (node (lf 3227943) (lf 7453340374375221149722) (lf 3227943) (lf 3227943))) (node (node (lf 123158188507280) (lf 1008922871206674456) (lf 123158188507280) (lf 123158188507280)) (node (lf 98531217785703672605851654) (lf 900825484362317888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 882806691161735176) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342687) (lf 1071957878195994672) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79791760533807327459983364) (lf 837764098019508268) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 954848890023739420) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 1117004865827684428) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 828759097855049740) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 1117004867103031372) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 116559775957036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 1035951066711900256) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 7010510428015306260502) (lf 3195139) (lf 3195139))) (node (node (lf 12550643867) (lf 954848888546885656) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 8855464076158700388406) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 8191020976244990836744) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 828759099599880230) (lf 3473723) (lf 3473723))) (node (node (lf 1876141) (lf 1080987063388209176) (lf 1876141) (lf 1876141)) (node (lf 48933703852103) (lf 8855392024062220468288) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121032805) (lf 7453367386077380771848) (lf 8121032805) (lf 8121032805)) (node (lf 3441003) (lf 104465953325118) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 130854232637520) (lf 1204357)) (node (lf 162734700625928) (lf 774704903586414620) (lf 162734700625928) (lf 162734700625928)) (node (lf 119310502125705) (lf 918844280918343752) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693645) (lf 5534689831825006821388) (lf 7315693645) (lf 7315693645))) (node (node (lf 80999653353768227677749252) (lf 1035927979182309430) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 10469851164) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901283135817486237712) (lf 1008922871206690900) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147495) (lf 5682272796012252938260) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046450943836164) (lf 131950455947350) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855786745484361882) (lf 9150666019036560490540) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709622493385) (lf 9150666050922397696102) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211535) (lf 8781505945485701529622) (lf 3211535) (lf 3211535))) (node (node (lf 990878240020267148) (lf 954865381221548056) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681079912863791333380) (lf 918836585679126586) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1035953273856082082) (lf 6494001586253917896712) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342663) (lf 7453376409769309945894) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 116557561364504) (lf 1071961172301643838) (lf 1409359877)) (node (lf 26941055131661) (lf 7379535384781250838556) (lf 26941055131661) (lf 26941055131661)) (node (lf 927853687049044106) (lf 1117002666804428872) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192058031) (lf 828744804203675660) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187979) (lf 12483354682) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 8855274919476792344620) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632900) (lf 9150611997831264501844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775325369) (lf 747678908983590932) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84022336846697872777953286) (lf 1080989264223535204) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691405495) (lf 9150485880549023481910) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060556288154) (lf 972874284790382640) (lf 122060556288154) (lf 122060556288154)) (node (lf 3522841) (lf 747682205907861530) (lf 3522841) (lf 3522841))) (node (node (lf 14966579351) (lf 109958276907032) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289221) (lf 9150593969139103825978) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 7969759126551875895304) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 972878685991010346) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 85770967367708) (lf 999917871512141912) (lf 73735)) (node (lf 1062946280693907596) (lf 8486403079600620503068) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062970472097464516) (lf 131954818023496) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577312605488510795824) (lf 7305658327697637818380) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1140957193) (lf 109960491778120) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 7822338316140471222316) (lf 105015777091751) (lf 105015777091751)) (node (lf 972894631594852500) (lf 1117018059967332438) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 14020074998952721350716) (lf 882786897804951572) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1261056275853246472) (lf 1138794) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 1026920777310191670) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101304989) (lf 7305541231908302716936) (lf 15101304989) (lf 15101304989)) (node (lf 3375405) (lf 891797393983979546) (lf 3375405) (lf 3375405))) (node (node (lf 1400995) (lf 1080980466318344216) (lf 1400995) (lf 1400995)) (node (lf 127007083520195) (lf 109964048269376) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498697) (lf 999900281473581064) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490145) (lf 7969849220534656024624) (lf 3490145) (lf 3490145)))) (node (node (node (lf 900799099506311300) (lf 94565113888775) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745452199) (lf 1008892084881113116) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 1008918473831350348) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 792710507210866700) (lf 1007699) (lf 1007699))) (node (node (lf 10134659219) (lf 1026937272333533268) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 1116987273641639980) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348761) (lf 1117015860944126048) (lf 53332287348761) (lf 53332287348761)) (node (lf 3482023) (lf 828755799991205910) (lf 3482023) (lf 3482023))) (node (node (lf 6862900449933387776138) (lf 1080949679992307736) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 126456051843126) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457348688) (lf 6493929528659879837704) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 8191147093527231856678) (lf 3350935) (lf 3350935))) (node (node (lf 3691307043) (lf 125351439925272) (lf 3691307043) (lf 3691307043)) (node (lf 48933166964745) (lf 1080969471202082880) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584161865) (lf 7453376393276635529224) (lf 7584161865) (lf 7584161865)) (node (lf 3342703) (lf 909834889216999492) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1071978769453793374) (lf 1204359)) (node (lf 58827831861283) (lf 9150359765465805717532) (lf 58827831861283) (lf 58827831861283)) (node (lf 110514207752328) (lf 9150503904843137646664) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175177933) (lf 6493920523659648335884) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552868493) (lf 1116992772206690358) (lf 112711552868493) (lf 112711552868493)) (node (lf 864788446912544912) (lf 6863008545114027376684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1080980466318360660) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 828744804740546580) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408787) (lf 1138774) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 7822257256844736544822) (lf 4362575917) (lf 4362575917)) (node (lf 123159866671304) (lf 16107044970) (lf 123159866671304) (lf 123159866671304)) (node (lf 3326223) (lf 882787997316579350) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 900825483422728216) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853827) (lf 8486457139288823463994) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604255219359170628) (lf 7453232278088559411208) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3244363) (lf 8781541983078813581350) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 125353386082328) (lf 972885277557784644) (lf 4630683653)) (node (lf 90673421238059478307651596) (lf 102265050841116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 8486529204579442917448) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957436039342) (lf 6125012663782550487052) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1695889) (lf 1035933476740448320) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 7822284272944942678060) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400518164) (lf 9150621005030519259220) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315055288) (lf 7969786154746709934100) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 100615985488019) (lf 15301959780) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115691372703) (lf 8265060179407863906358) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 122058139721822) (lf 6510321749) (lf 6510321749)) (node (lf 3293467) (lf 7231889373497756303386) (lf 3293467) (lf 3293467))) (node (node (lf 15101075615) (lf 954875276826345496) (lf 15101075615) (lf 15101075615)) (node (lf 7822338331541218279556) (lf 125356808634426) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941383) (lf 7010555456314998652936) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359063) (lf 909820590197129258) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122439) (lf 1080949681536499740) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 7822338307344378200092) (lf 4228259887) (lf 4228259887)) (node (lf 8707854107422429315212) (lf 8412670172889455689804) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753663541484) (lf 6494019602851450667020) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5435957257) (lf 13422878792) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669463) (lf 8855355984270085161004) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 131948912394326) (lf 52232775720983) (lf 52232775720983)) (node (lf 17181802716) (lf 909808493958610964) (lf 17181802716) (lf 17181802716))) (node (node (lf 85231410240267290920763402) (lf 16107266160) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575601) (lf 8412724203990356328502) (lf 12953575601) (lf 12953575601)) (node (lf 1826911) (lf 630578721601978376) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 1071941381092147226) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 125351037157400) (lf 12013854883) (lf 12013854883)) (node (lf 1035937878814244998) (lf 918839884214009920) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584161895) (lf 7305766411889671651336) (lf 7584161895) (lf 7584161895)) (node (lf 3391845) (lf 891809490222497840) (lf 3391845) (lf 3391845)))) (node (node (node (lf 221195) (lf 11543085067) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 10469687324) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 8855464088253328293964) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 972878683977744396) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403111059) (lf 1080980467862077524) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 9150593961442522431532) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332425) (lf 1035953265735155812) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 855785094336987158) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 954857684640038936) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624729795) (lf 131953610063926) (lf 13624729795) (lf 13624729795)) (node (lf 15101305049) (lf 7453160220494521352200) (lf 15101305049) (lf 15101305049)) (node (lf 3473729) (lf 891813892429758502) (lf 3473729) (lf 3473729))) (node (node (lf 127005875298467) (lf 1080990361923141656) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 123158187999296) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609034) (lf 891787499989942280) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3457393) (lf 107764488405060) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 108864000032838) (lf 548869)) (node (lf 1035927981531652230) (lf 1117024657037197336) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852041) (lf 126456722931776) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584194667) (lf 972852292208951304) (lf 7584194667) (lf 7584194667))) (node (node (lf 1400971) (lf 918834388870463542) (lf 1400971) (lf 1400971)) (node (lf 7583703085) (lf 123155772080156) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434569) (lf 126457528238156) (lf 62127843434569) (lf 62127843434569)) (node (lf 1859763) (lf 7453367388276404027404) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 14227767307) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 125355869110316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426865689) (lf 1117018059967381604) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 999900282413105174) (lf 3178765) (lf 3178765))) (node (node (lf 10537361549) (lf 1116987273641295896) (lf 10537361549) (lf 10537361549)) (node (lf 8338874188302428700867) (lf 105565599039546) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 6272586614173472079880) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 101166210678822) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3383707) (lf 882809987549134910) (lf 1597579)) (node (lf 102816082649251) (lf 8264961085922410414108) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175202411205714526218) (lf 8486457146985404858440) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1080994217999302828) (lf 7453151215494289850380) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7526974222789667537028) (lf 900822189384204346) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1080969475564863632) (lf 819749697295401004) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14295916739) (lf 1008922871877861460) (lf 14295916739) (lf 14295916739)) (node (lf 136356019617974) (lf 7453178241490100633620) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 954848892909928580) (lf 15033491552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244527) (lf 7379562420672666271798) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967087307) (lf 792716006044074006) (lf 14967087307) (lf 14967087307)) (node (lf 3162391) (lf 972859989864153110) (lf 3162391) (lf 3162391))) (node (node (lf 1302679) (lf 12885426200) (lf 1302679) (lf 1302679)) (node (lf 117111747322053) (lf 1080966172667199546) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 8781397851398063046664) (lf 15906676933) (lf 15906676933)) (node (lf 3490125) (lf 7010555475006696325162) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 131950724382744) (lf 999907975236288582) (lf 10000375941)) (node (lf 130304007577771) (lf 9150449837458353291292) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793849541) (lf 8855473093253559795784) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856913457) (lf 7453178237092054122508) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433735) (lf 12886040640) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 9150449846254446313516) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 131955623329876) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007725) (lf 101165002719252) (lf 1007725) (lf 1007725))) (node (node (lf 13745439023113) (lf 15436144742) (lf 13745439023113) (lf 13745439023113)) (node (lf 864796144299327646) (lf 8265096208204882935862) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6241755165) (lf 5534653800828964536328) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 909828290133966874) (lf 3490077) (lf 3490077))) (node (node (lf 105563720745104) (lf 1117004865827602456) (lf 105563720745104) (lf 105563720745104)) (node (lf 1630279) (lf 136351925076026) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 792708308187611144) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162463) (lf 909828291610361904) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1677795333) (lf 10470121500) (lf 1677795333) (lf 1677795333)) (node (lf 4228243495) (lf 112160655638556) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 116561923440716) (lf 6376005711) (lf 6376005711)) (node (lf 140753663525040) (lf 7969759128750899150860) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1187977) (lf 1035940073810214988) (lf 1187977) (lf 1187977)) (node (lf 135801968320663) (lf 954857686116761644) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 1026943867457142880) (lf 1777753) (lf 1777753)) (node (lf 17248952513) (lf 8191048005539336503318) (lf 17248952513) (lf 17248952513))) (node (node (lf 10671595675) (lf 774704900767711256) (lf 10671595675) (lf 10671595675)) (node (lf 17248559289) (lf 123157516910646) (lf 17248559289) (lf 17248559289)) (node (lf 1576312102153994270) (lf 7010429355525432049672) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3359035) (lf 7305676356389798494246) (lf 3359035) (lf 3359035))) (node (node (lf 15369347235) (lf 704536) (lf 15369347235) (lf 15369347235)) (node (lf 48933166964805) (lf 8265096213702441074752) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129454227529) (lf 855758702970912776) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359079) (lf 1071953475720249392) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 118759604551760) (lf 77978150488493595035746308)) (node (lf 7046750217) (lf 6862963500321660567580) (lf 7046750217) (lf 7046750217)) (node (lf 99135754527527676485861384) (lf 131954281152576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7584194661) (lf 972852293282758664) (lf 7584194661) (lf 7584194661))) (node (node (lf 42334217707533) (lf 1008906381418037302) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751783085) (lf 126454307012636) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843418129) (lf 9150666036628746534988) (lf 62127843418129) (lf 62127843418129)) (node (lf 958565) (lf 8781559983183671934988) (lf 958565) (lf 958565))) (node (node (lf 10182728842672787832836) (lf 125353654517846) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 104466155454618) (lf 1080958476085968940) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426767385) (lf 136354743648356) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293453) (lf 7969849206241004863510) (lf 3293453) (lf 3293453))) (node (node (lf 10537312397) (lf 1026920777309929496) (lf 10537312397) (lf 10537312397)) (node (lf 55531042054213) (lf 7822338323837052616762) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 7453178234893030866952) (lf 15369789603) (lf 15369789603)) (node (lf 3211591) (lf 7969849215037097885734) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 100059182202891) (lf 1071961172301447230) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 9150404801462079504412) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893214411) (lf 1008916274136924232) (lf 13893214411) (lf 13893214411)) (node (lf 13503521126143398363182) (lf 8781316788803793485836) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 253963) (lf 1080966172666970123) (lf 253963) (lf 253963)) (node (lf 1532083) (lf 7379535393577343860780) (lf 1532083) (lf 1532083)) (node (lf 1744981) (lf 8486529211176512684116) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 7305658332095684329492) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 30238650343447) (lf 125351439925259) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576148527) (lf 7822320307239519846454) (lf 34638576148527) (lf 34638576148527)) (node (lf 14161633435) (lf 101166881923120) (lf 14161633435) (lf 14161633435)) (node (lf 3326231) (lf 7010510430214329516058) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 1008916274136809496) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853765) (lf 8486511182484352008250) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 7231889363602151653384) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 882806693443436586) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221666949) (lf 1138712) (lf 972888577166475338) (lf 13221666949)) (node (lf 11879686285) (lf 900805693153017884) (lf 11879686285) (lf 11879686285)) (node (lf 130305886871693) (lf 1117002666804592712) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129454063665) (lf 828753600296828940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695919) (lf 1026930675263766600) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 900814490588217388) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 15033172054) (lf 121510330671253) (lf 121510330671253)) (node (lf 893021) (lf 7453367392674450538516) (lf 893021) (lf 893021))) (node (node (lf 1261056275853262868) (lf 131950724382826) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1581121) (lf 8855392018564662329398) (lf 1581121) (lf 1581121)) (node (lf 1810589) (lf 6493884492663606050824) (lf 1810589) (lf 1810589)) (node (lf 3457321) (lf 7969849208440028119066) (lf 3457321) (lf 3457321))) (node (node (lf 123158188490896) (lf 1026937269984591896) (lf 123158188490896) (lf 123158188490896)) (node (lf 98531217821735768226848774) (lf 8412616123096857378880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 891813890416492552) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375457) (lf 7231979457584931782704) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110510650499205) (lf 900814492534374444) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879702695) (lf 8855392004271011168284) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 13690912844) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7010555458514021908492) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 13690830859) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1008900880974135340) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 8855473106447699329120) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227907) (lf 7969741119849947774998) (lf 3227907) (lf 3227907))) (node (node (lf 10671579283) (lf 85767678558232) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 9150611981338590085174) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 666607518621007880) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 7010555472807673069606) (lf 3244351) (lf 3244351))) (node (node (lf 1876101) (lf 1117015860944044056) (lf 1876101) (lf 1876101)) (node (lf 57729796874311) (lf 116561118134336) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 882780299124572168) (lf 7047258185) (lf 7047258185)) (node (lf 3457387) (lf 972881985465417790) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 999917876880851032) (lf 1335429)) (node (lf 1400875) (lf 8412490002516081475612) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 8265060189303468556360) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693613) (lf 5682263784414951669772) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000833945388945089052676) (lf 100064887128118) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132504104607917) (lf 9150666010240467468316) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901350691461298487312) (lf 1026937269984608340) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147479) (lf 6124994653782087483412) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046451145187332) (lf 136348502523990) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4362575931) (lf 131952938975276) (lf 4362575931) (lf 4362575931)) (node (lf 136904298930389) (lf 131956831289446) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244303) (lf 7453367393773962166294) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 1008908577555300376) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 112162668904506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 828753600028393480) (lf 1876069) (lf 1876069)) (node (lf 3408201) (lf 891803991053746214) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630585349) (lf 9060401176) (lf 891820483728162884) (lf 4630585349)) (node (lf 33538124898317) (lf 837755299711893532) (lf 33538124898317) (lf 33538124898317)) (node (lf 1679437) (lf 13422477384) (lf 1679437) (lf 1679437)) (node (lf 131957436235982) (lf 7231799293808627335180) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187975) (lf 12482723851) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 9150422824656682041388) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632852) (lf 125358553464916) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956054201) (lf 6494019607249497178132) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84023517438318590189256710) (lf 1117018060974129252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115691405487) (lf 109963377180726) (lf 106115691405487) (lf 106115691405487)) (node (lf 120960373571738) (lf 96765278486576) (lf 120960373571738) (lf 120960373571738)) (node (lf 3162395) (lf 6494019610548032061466) (lf 3162395) (lf 3162395))) (node (node (lf 14966841503) (lf 1080973869248479256) (lf 14966841503) (lf 14966841503)) (node (lf 125907840311429) (lf 123157785346106) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 8191120055436793167880) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473749) (lf 101166479114282) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 1026906486276390940) (lf 1071975465952804952) (lf 188423)) (node (lf 1433647) (lf 8855337961075482624028) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 136352864600136) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577312604388730732592) (lf 7453232280287582666764) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 3288473613) (lf 1080973870792310856) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 8265060173910305767468) (lf 105015777091735) (lf 105015777091735)) (node (lf 990909030104334484) (lf 15301640278) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2105581) (lf 891794095449096212) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 1117024658043895920) (lf 1269787) (lf 1269787)) (node (lf 175926223011888) (lf 100062672371766) (lf 175926223011888) (lf 175926223011888)) (node (lf 14832804045) (lf 7453115184498247565320) (lf 14832804045) (lf 14832804045)) (node (lf 3391789) (lf 909811792493494298) (lf 3391789) (lf 3391789))) (node (node (lf 1466531) (lf 1117009263874179096) (lf 1466531) (lf 1466531)) (node (lf 127007486189767) (lf 918839882871832640) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274597) (lf 101164197412872) (lf 7047274597) (lf 7047274597)) (node (lf 3514795) (lf 855780693203468336) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109960827576452) (lf 94565113888779) (lf 109960827576452) (lf 109960827576452)) (node (lf 12819226795) (lf 1026906483659030556) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 8855446073854818779212) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 882806691430170636) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 1035944471588290644) (lf 10403094675) (lf 10403094675)) (node (lf 16711622839) (lf 11543429164) (lf 16711622839) (lf 16711622839)) (node (lf 66526426882121) (lf 15033253984) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 7010555464011580047382) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 1116978477548142616) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1080963973644107830) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401323098192) (lf 828744803935240200) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375425) (lf 792724800862027814) (lf 3375425) (lf 3375425))) (node (node (lf 3691372583) (lf 1080989262411497496) (lf 3691372583) (lf 3691372583)) (node (lf 57729259986953) (lf 12885606464) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032777) (lf 891787498379329544) (lf 8121032777) (lf 8121032777)) (node (lf 3375473) (lf 107764488208452) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 130854232637544) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 94568469331996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972888033719779464) (lf 112163608428616) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177901) (lf 828743704692031500) (lf 16175177901) (lf 16175177901))) (node (node (lf 112710479093893) (lf 1116992772475125814) (lf 112710479093893) (lf 112710479093893)) (node (lf 1080969475564880044) (lf 7084369473998944649260) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839167571) (lf 1117009263874195540) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 7010438369321756573716) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 1035951068658057312) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 8264979114614571089974) (lf 4362575901) (lf 4362575901)) (node (lf 136354476007636) (lf 16643981418) (lf 136354476007636) (lf 136354476007636)) (node (lf 3178773) (lf 8191246163922941165590) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 954868679756480536) (lf 4228112407) (lf 4228112407)) (node (lf 125907571876035) (lf 954865382698156090) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134604257418382426180) (lf 747672310303211528) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293515) (lf 8781559997477323096102) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 125353654517784) (lf 107759119499332) (lf 9463472261)) (node (lf 11068532865973856059404) (lf 7379562406379015110684) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535388872717) (lf 1026930673317609544) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080995317645164718) (lf 6272586616372495335436) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302667) (lf 1080969471201902603) (lf 1302667) (lf 1302667)) (node (lf 1515699) (lf 864785692227010604) (lf 1515699) (lf 1515699)) (node (lf 119311307530437) (lf 126458065109076) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905708208312) (lf 792714905257377812) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 819742003734659206) (lf 126453166194790) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309487) (lf 8412634131997808754742) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321741) (lf 104461859881022) (lf 6510321741) (lf 6510321741)) (node (lf 3326235) (lf 765696604417376282) (lf 3326235) (lf 3326235))) (node (node (lf 12953297041) (lf 112155958018072) (lf 12953297041) (lf 12953297041)) (node (lf 8412634141899923931268) (lf 8855473085556978401338) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 7305703361494888349704) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 972870984980430890) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 1080949681804935196) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 8265060165114212745244) (lf 7449485359) (lf 7449485359)) (node (lf 1062970472097415308) (lf 8486457149184428113996) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153054011731837104) (lf 828755799320117260) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5436219409) (lf 954875280517398604) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 9150503889449974857772) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 868438) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018097) (lf 81370840432660) (lf 17249018097) (lf 17249018097))) (node (node (lf 10404098780955983101962) (lf 16643981319) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197744817) (lf 8486511180285328752694) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690001951) (lf 5534689829625983565832) (lf 53332690001951) (lf 53332690001951)) (node (lf 3359031) (lf 972862188887408666) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 126450683002904) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177416278150) (lf 8855355995265201438784) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500755017) (lf 7453340364479616499720) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424613) (lf 972874282441506864) (lf 3424613) (lf 3424613)))) (node (node (node (lf 352267) (lf 11543863340) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 8412724189696705167388) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 9150611993433217990732) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 999900281742016524) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 1080980468130512980) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 123156845821996) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 8855473108646722584676) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211529) (lf 882806692101259286) (lf 3211529) (lf 3211529))) (node (node (lf 10478164998020038606868) (lf 1008900880973791256) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 14161600707) (lf 136351656640566) (lf 14161600707) (lf 14161600707)) (node (lf 17248821465) (lf 675614716265152520) (lf 17248821465) (lf 17248821465)) (node (lf 3506497) (lf 909828290939273254) (lf 3506497) (lf 3506497))) (node (node (lf 127005875364007) (lf 1117019159478976536) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 1026926275271098432) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288176133265261609002) (lf 8781541966586139164680) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3482023) (lf 1071964475802632260) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p33055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8260308208840b0184102420380c2080a103c061040d08c604382308453021c114422b810e08aa116c087045941ce0439072845f021c11743db80c60f6a0a1c05f0285051602f8144814f020c05340a5810602920a0c05f028101d602e807482eb02140ba43dd80c60f721efc06307bd0f6603183d8a1d31a84874509d86fa4272841c0432105422e022908aa373188436e519180be4642885c1a700be442a3adc7ff0eb546de3728666a36b0d9c36e862103e146ce0718083014e02940e491af038d46c63749066827f017c0d3813ea35f1ba48344eb185863ac28d6c773066546ae2be91a98afe1b728d3c1ab0af607221f0c06307c11dce3e58772a34b1b641b547a18eea1e828d1c7070e6f205439b51a180560f0a8cfc1a701a146760e981f0a3370fbc890516f88fe45ba8ccc2790c811c6602e804300e902ce38c80b280e300fc02e8070a32f010c8585195a252026203bc04500ed464e06880230281464601f8070a31f192424a518d8f1e1e6e40b879aa317021c13680d085330a64068518981d6072288dc0b3223604da8c3c0eb230b018413780d0a3070ff4249516f84fa45ba8bfc19b00fa45fa8c0c2c9110145fe07982c9226545f605e82a4a2f700cc04c517788c601541b99176a2f301548bbc3f1079945d63d48494a22b021c13c91148e3b1c74059517385860bb23b7c4cd0a491d3638087ac8e271c4c05943318e9a20143b78330a2e304cc5d5499b864a266a8b7c5c10c8143de02a8037080601b23f8c0cb018a43da3b8c7f10ee1444600780b322221bb28b6c0f505891d4e3e58752a2d7021c88a516984e619028b3c05f036a05023c4c8050f11459618083328f2b1dd43ca5129a25202ca38ac7150165444e18080b3222605728b1c2730cb94586390810ea2bf451c1ab515d81ca0a728adc7010e15087e180821ea27b018489e515984e20d228abc07f043d4556109874f101d454e18e9151850a0d5a3b4c81d0ed10d1e02e8041068d453e17a82eca29b1ebc3ba87108e1f1d4c3e5870ea2970394127829ca257020c072824f22554526021908ea28f202c3bd46f18de21eba8a2c26f0401450e35691418daa202440e881a8e9f1ffc3a7513f84aa07c237bc6f70f7144f613790f6a2770a341a847778266337a3b3c767104e1dda405c80d10151c6e38d80b28f6720743d946fb86a21bec3b35139835e0d3289bc5d320e143f607190fc8e431c8440b86fea24f03848935135900a1d32380c8050e0101c60708070a267015c059911b027544c64138766a25f03341a6512d808201ca384c8170e1144ae02480a4a2531c4c40a8706a24f020c01f80a4a24b00fc0208194a2471e54378c0b30de21c7238bc7170165448605983cd0e2e1e464028790977f08645df511f86e613841e8511d808201c288cd11901651cae402872aa2371cac4028716a2331c643968134a1fb020c0c790fc8e4f205439350ff816643fc37e473b8fe21cea88bc19902691d2e40a874a8e73205c39c511583aa08c23c6c8150f19444e39c9111902e1c52887c35d0691443605c829ca21703d409f51098e4e205437e510783520d22882c8170e41440e04391028fd720743f5510384ee08b2880c015005207c287fc8150e2543f602380a4a1f702ec1a650f980c209ec87bc1d3040143d617b86ba8ffb018413d81d304051bd637a87fc868f039c0384345868e032c1a250f3819a0d223b2c3a70df3155c26841df8df21d920eec1dd03be1a2a37bc6f7102143c62a085728eef1ddc1a950ef8136117a866d0cd0ecd436e15682c48aeb1b542ba90db103543b635182f70d7943ae35186e305f21af2874c6df0d71439e84f802e8df71bec3bb50e5851a2c0a871c1d5009207c2870c353059e437e3bb875f904e1d7a86ec0cf0ad5436e40e87d08d5f1a3435750d98a9a1b7286bc133059d43563a287b5901a1ed2869c1030d151cce37b8732a1a301ac27c8d80a19f01340f850cd904e201a865c0eb053943263d887bd904e1ef2863c29b05260342862c1e304f208aa861c69f09ea430609984e28de71b5440f86f30fbe166a85fc275045542f628b86e10d7142ee405880d0fa542e62d486db09a142de34884eb093e12d285ac01500560ef20ebc1d703aa0c4a859c30f0626021c0ea8277045542c602e80e900e142be63285ed18b90fce1f98e0707de37e2856c6e10d810fce8548e0b07e637da855c0bd019a0722854c40507da37f2039c05d01ce01ca853c7930e5b1fc439650a58186032401750a38d1e1684850c6d50fbe203440f509f83ae0764345509d80c611dc1ec509b81ce069c0e350998902034284bc55308b5425637186c0a1271a8435f509181ce069c0e4508f81ce423602e8070a117039c02e841700e51f1e40a87c6a11303d409341cf8aa6117a0e5c1cf0172072a843c51b0d81421631286dca10701740748074a10303ac1b182a4a0ff124c3c688150f5141f6139863ea0f71b541a8881b103a1de283cc1ef03d200ba83bc6990a1a1aba83ac55b0db941ce0ed8228a0e31a34356859b20df20243eec81d0fb941b611c906b8daa1d6c3ff8820a0d31894833c5530db94196346869709f61aba831c6850d02172c2e2827d0401418634686990d5d417e25384a9005d417636282ab064a0c5c181505b8512184c11c505983f2084a355c68d0d55) (ReplayFast.packedGroup 6 0x1b72963c0eb258b06ac06852c388fe0f7a960c26d04554afe136824304593f461b1835b1fa14af6015929f20be049a95dc5eb0bca311a95cc5d90bbe174c62052b78bca168495ad06f0d594ace18e8352a563161c2cf52af80a2474a711c43b0872388a956c31d051241ea338c65305a71bd440742cb859619c41695157806610ec04b470f846a02543879156a5570664079815c88571c1c3c1842aa55309c41a552a78faa207a8dec03d23794a962a781948e431004259872100d94a8e07780f31c2d1c863908110a237015c88d52a180a200ba94fc591253b1a94345433184c60744164833103f54a6e23985ad07994a660d680fd02894a5e23e83de854f0394054429f854e02ec14f529583221b72949c335056a0c32948c5850b354a3e24f84e9096d4a3637186dca517154436e52898aa244e2943c55109a14a1635192838dbe1aea940c0f702e949fe268927d8d0a16a23b2c4a50ec949ee13b834aa4f3129426852778fae1fb293ac6df0db90f1630d866687770eec00c83c4a4e7200c37a8656a4e30ddc1de526f8f72207a936c6e10db949ae33f86b8a4d3152c25284d2a44f1824913526782da46ca932c7b30fba166433b84b4a4c7129426b52618a9a028c92fc16d032949761d684d8a4b71ba42c0525990061fbc30052578d0a16a402883790779495637286dca4a3153c92852538e8e207a928c16d0a6542e61d690b8a49f1ed425b524d84ee0d22925c3950f0e1eaa924c6e70db91f463e887d30f66491e40584b70cde1aba221c48d0c22110a922c12109ad490e2c7858d005d48b62a0922ca48313fc25a838908bd48fe252853085330a4414c5147a28e0d4a91ec1c10376034291dc80b20c148e6144823ca46f181436e5235a2821aaa919c2af061948c60ea822aa45f020403d922ea44f020403f9226a45f1234221522d80fa01ec915c31f030148a640586aea44f161c30051398dd21b72185c277061644e2911c08301c603427a8c54d0a6d3c461ba841107b13b9e02580a69dcb3b940cc8f109dcb3b9c77281a11ea13b9e0cf819b03463b9a788c19d03363c42853c7090f1d39ce06e80d501b639ca6e4d2231b7a09ac6e4413b80ae138423690a70275489606b843d0076205a911c25f04ba37a2910c03f014d487e0d680fd02e94876312845ca43701440f8802d02460f0a90cc0bd017618f290bc0f7034a06140ba521583e20ac4162521386ea4742908c0d9007610fc04c520f834e0d740e6520d83520732905c1b70ad5482601580f901f60f84903c5b70b7a1a2a2cac5950d15481632c82a2a407020c0ca52018ab21b721c0c38106fe1a2a889c07f04c6444a8ffc24f21f947f641283bca3f70da436e436586ca1b728fcc27101d60d7414e51f7882a01d28fac05f036603428f9c03307fa10fc03691f1a2b6025a8f7c2730546187432d86dca3db437c1a851eb802642328f4c2730539467e02f919ea3cf032c0e351e584ca1c5a8f1c61d0db947862ab86dca3bf0d241a591dd856a0c4a8edc33901a1476630e9074a13306dc84c51d786de0f2a8eac14100560f628e9c82507810b962a186d485c30b94170868aa13309fc84c51d188fa0f628e7c43f012d47362ab84d2a3970afc34551c9817602e41a451c784a61b7240cd131103147161ba83bca38700b41df51c1a13e07c28dfc4e1027545d63899174a37b12cc08851bb86ea0f828d9c2af06254656021908ca3070dbc1e6517f8f021b528bdc47f01a145e6850859ea23f03fc162511d8e161c8c08750a986ea0efa82dc3750781209e36a878106a520961bd83790d15208e024825308a602a2410c19d0e25207636f86c09037010484642f1808e063c8d942e985d21a0c178481780f6465210fc07f043d205606e9182901b099c8bf446d88da447a402c46522f11ffe03d917a8feb101c854406d80aa01b2301c6c30c05180636186008bff1b0c2ff45fd8d8617f22cec68f0b39167e347859e82bb01f40ae409980f60262110c07f0441057e03e815e82c301f40b043cd80b60f3204ac07b012910a604084288797016c1e543d180b60f421e7c05b079d07ee02c81fa8277015c09d413780ae04da09cc057027104d602b8134884f0204213442b810210aa04bc07b012d12e634884b8897b1a4425e44bb8d2212ea25bc691096d10b6040842c8d5b1a3435643038d8a0c0a184c6c506110c1e3628306860b1b1418246b18d1a1ac225ac69109691fce18e905a8b431a3c2d045998d1e16622cdc68f0b351f7e02f911c8ec720343b147d7901a1f7a3e1c81d10351d5e40e87568e8720743a1400f900a003a3ccc8050f851c8e40287228e2720543894783902a1e623c0c7830f011d763c1875c8ea31e0c3a847498f061d2239ac7830e691f563eb87d48f7f1f5c3df47b98fae1ee23d3c7d70f4d1d1e3eb87468fdf1ffc3f747a58ffe1e923f0c7ff0fc11bbe41386ee8fd3209c3f447e7904e1f9a3bac7750fe91f363ba87cc8f8b1dd43e247af8eea1eba3c5c7750f151f2e3e587f28ddb205c3764787902e1e1a36ac8250da9207e41186d49037206c36a481990321b52401c8210da9200640f86d48cfb200c33e46ef900219f2007c6ef001d1bb6376800ea22f03cc02b9116a28b01848a250c5810e431285fc087217d02ae04180aa8153020c054420180c2080221ac0890869)) (q (ReplayFast.packedGroup 6 0x732783c91103f222326eac0c9018a017c6ea9017029615ac7835017819203142b590169bab0324062805d0ad63752996d3312659216683a8858a6630324062856aa65b4cb4808532f80ba3752996c0c5016e4c9a995c20f1e514ca606280b700c23e14993c2fb0399430e03190048f9f1f3c861532587ee3c92991c1f910814c86031806107ee083c7cb531f84860a7298ec54f0db9432675f8d63041e3aaa271c4e3219212d298dc1ed05414c66030805f055a0bba98bc06300c24c562c585ca9f8b018c02e8dcf04163f123e7c7bd0f9d1c0e381879307e20f2c003806ca1bf437c1a951a3856a0c3a0d6c1ad0281057606c819d02f2473c8d1815ca6170dbc1f383ca8f3b00fc985473d8f121e7212cc47f07b5087e06680bd0399077605e80bb0c810576078817902bd002e0ee820080070c0411a821f02ba000c0058258843f1cf439d87530e1a087c00280948e1f029483a80a88667068c135833284b30964387531380ae068438d531186b60c32987c3850d154c3613081fa8ccb013c1df83c3099a1082330c6610dae1992985c0e100e94c268a386b0a60f11ec1c28434a327017c8c9530590121f742cc53038d2a1aaa980c38f25ff161c2cc52fd8b1616a23d3c7a70fc549c62d4805124e14bee31585890bf94bde31280a304a94bb61cf83b1005d468600a91a0a48f185c7ffc31d050a09024aecfff1bb20fac804489b9ec63dfc2fd8f88912f257406080250402206445680db112e226c9238942912f257440c88ad01b6030c0608089010e225c7db900d0c7624fc2fd901e912f25740608819115a036c061863b018200941009247112e407a974c7d70ff5225e3158896a48f07e47c3523b8bba25124aec819115a257491d85dd129548ee40c88ad24761a844ae85f312c948ee40c88ad01b623ac91d89590bda07b449a523b8be6036c4758819228317a40f689389e331a844754eb99f6e3a0411a8fca9033206445c4e3b8a8a042c97c4d299a5238ec21c8e369a5310ec21e8f18929f1a8435d490f86e64442484c025040123fe04480830c42116a475c6e30d7522c606180bf01120214340856b0a7121fe34482c490cf4a9c2b948199032229242bc55310ad206674c887f01b622c443389551212086430682ab0632020c0118013010e151440c8e5f02f2049c75c48b18a9e22c233ec67d11cb1ee425a48b1838623ca443c61b0db922062ad845a90b7153c41fc089010a14d206dc2fb12ca036c440883f10fd215e30e888e907f0d8c41f48478bda41c241fc8ad0d8a020c04382550c0a1b6c3128623107e226c4a786990556211a429c51509a1211e49a85870d1a0b0c97685ed0fb61f8442386ef101e127435584e70a0e134c47f483f8d8a1a34694883f0cda1a64443889110a64ba418d8547214120fe362883f10121f7442d92ed11ca22c442b485b8d8a216c47588b186364502455c69920e120fe35685e5107e4194487488181b60bec4b2888110da1a6445688b11156202441a48ab81b621b417d89650106021c3ee88ab06c60952456c083010e0a5c97a48ab8c0a188c45692ed115547ae36d825481b7036c45c4fad810602142ac81230329217e31787cb0e3520ce05a91ea81b7036c17d89651066217a74ad2291001217e05f80b50a92072206dd2e305f6259441983190d8a08cc0098363211e036c91d80c1004a080404380851e563cdc1058d8681b720cc92383670dba004c847835b06c6030401282010466020c04382c303e246d42d3861b25ee066c42f815b1d6e3a5470d8d4d1c9638cc7358e6101b60b240a390f69d2b021c042817901263a5475482c9110d3ade04180871cba05e475b485f810e217c2f982871f594bde0438fa71eca082c6d6524786321b14119923b8432225c42d869906ce1b743028013004a07c48da861b11d6253c8a0c547107523ce06180bf01120214471c56b0a69237e36e861b03e1223e044808308b520ee346883a9117161c2cd483ba28220d62f986ac9067070c41a88330ab634a241ac54f11be186418c86c50d1a020c04281950212048c41a888b1076223c283923b1001222e34684ff103e20043dc9246906b1a3441a888b11e6450483b48df8106021429d85430a7e065409188f290670c64362868d01060214419888711c641dc40592f7100214ec29e81950246237a97bc60d11d53a6604480850a964bda74ace9506b63a7a74ace9906023a5286bc69f21ad4be624f84ef096d4bde25285369a53020c04282c3032920663628087010a0c246948818a5eb187c12a52f38fde1db2978c7ef0bfd4bbe12a92eb81824baa976c58725d14bae05a82a4a5d317b42cd42cf8d320b3a742cec902f23a12973c7690ec10b3e16786af03be204a8adc03300da456c3ff50e1862e1a64155832521c14b9637b84b6a5c7008c05f8144a5c3030405a82a0a5bf1bd4401524fa49e2002937d26f09694b7634686ab10124b6e3ee87c30ce6166a884c27503b6080a87bd0f7221204d2261c0eb25b2074c8a286a504de07c414e82a10c36162c2d4835d055a47ec34582c505da130c0c89088a5b309bc21641e3809602a20f0c1e103c61a2a96bc68b03c60c4a216c1d304050f46235837307a2463421652d58af615aa969c0eb06c60a72968c2111f0d4b3e072824501514b3607592cb83520342964c5530892) (ReplayFast.packedGroup 6 0x18542cc425b8d2a161498286ac82631854838405380be01740298131112635fa098c13100a6017c1f8932480a704c412d83eb07e20fdc029903e84d3155c26b425b8262014c12d4261830e029a12dc05d1db5014e02988290f9a04c42e6884b028e0f8c12d826104d2017427184472646148c2bd93491c11138e2bf8dbe888f051c1f1825b09921b7212dc02100220f041de933d088e096c98b86b50a41111e35b857f0a49096e030805d04d2096c47b810b10b1098635a851709c61384130890d0bde09a602e8e0a84c3018402e93171222382c12dc5b11b3d014e09883ef07e20f8c41487cd00a6096c06280b700ba00840089333039236fc13083bd077e132436e862301523572130c011003e156c6b486dc84b7014c09883ef07e220a402e825b1aba1bb422981c304d1096e41483e302620fbc1f8805d004200441df8d5d016e004437680a90386188c1344053826220a42e680ef0f9a00e42238d551bea15ec02983ef07e201747028f290876138447040538af60364045807b07de11941f880c700c20174029801f212e18941158da51c0a36e4794837304c2096c0d087149beb13241f180210022007c9998dbf0dba169c1df8d698c4a46d26aacd691aaa20a43e6844709921b746dfc367266535a60648021089210d26aac829019200846df8434888f0f8c99e80210116355400883bd088e35a46dfc57f259135a61f18f989aab0f8c99e802100220ef406280b71aaa425c2ad81c89aab008400883bd267a116a491d2a70aed21061ab85770faa1dfa418c62120e920a69a28130854706842708136826304c403182a3200e1024800480da4d20ef2151c2a302611bb606280b70022071c0e480a70afa114c89c4527834204d2151c2a300c601842938f9b04163f72293c40926411216144831d06ad0a8e242836307c6018c1518487890e0ff42019048890f40dc204903a8547031c05b802100224c8c15186250c460efa242c06326760d8c999857d06c646a49994269a3564cca0fdc54d08b504c6031805d0b9a373c09881fa84b701fc0e886ec83f7018c02e81fb1bf2017c6bd80ef105237dc999805d00c6017c6bd835b1bba067c0308d9b06c636fc12d82c904d2037c2429133101a01ec6c681871aa9121602e806308ce121423184871bf637d44918527218635a2414c05d00c607ec6fc91b9122e17dc6fe426980c2018c02e8d9b00be35ec06280b7234e071c6fd836306b606846df8ddd1bee096c06f82c908ce20a489941fb80c601743fa8df6826301740318df702621fd46fc413180ba018c6fb883100be35ec6e783e3004200444258133026215f42bf857b1bf61b740fd86250c460efc92a41fb88ce0184031805d1b36031c05b884103f6096c13382691b7e3f449028dfe83f74cb4030806300ba366c0638053003e1c5c89a81fb264d4cb6063806300ba007c03f9327845636c2420c0c7016e018c02e801101b2037c6aa8dbf015218741b182a283f70744130884103f546e62bf857d07c6145c8dc925482bb00f40ae483180ba018c6e7805d00c60f8c06280b7106237e49938522a4ab018c02e8edb1bd637dc1fd8dfc9db735ac6f983e51c153b5e1fd8df69ad70fbc99c4d69a4aa4cb2378c80f0d6117363e682c31ad21bc42e6805d1ad51bc66b4805d07e20fbc6b744978de2125a6b4c06300ba4d3476b8d6908123b6a9a6c2c30f994cfe10c905c9f331b7435b85248f9b017499f87cd269a37423e6d33f07e23e622b2c72f0f9a159299fc06320020174031933f1b9d4d361fb9012a6971a5c357534580c601749a183f3268a0fb4705534989c224542f88916a097412c81c840b2075412e200840320954d1e1f583f707ea41029a1c3f526854d16031805d07e6383a9a1c3f107ee41429a0c61f0db93806700843d1ab14cfe03183f10812401a99ec02100220f0431083bca373008400883c123720ef299dd33b080e1024825533ba08a102c824533987d237ba99bc5870c12166a998c5850b314cbe1f5903ea65b492499945cd87ee3b7a2e4c5cd0cfe1722994c6250146117a991c0210022187430d83bea1870324010901aa14f0dcc21350558a961b7280dc61d0869247e48f8dce9fe707e47754f9980c601746e783ef1bad138e06284e3202d224e031805f00ba36141f78d7a9083018c02e85e3079237f2271c2fb09c61b8c35d86a126622104861806111263e1278fc61b0b513bc630b85a0825b04bc0969110923f0fc41fe8ff2905b429c04b44e38dc620b4031805d05f23bc428c841d07120bec41684e70d761a4c350933121864ca427188938b62406a271c89311ee247c488853d093e04cc27142f98d460be44754ef19e3e3bc2794c3f107de384278fd32d00c60bec998932f07e24012778c6e300c6018402f88831f320bec35d86a1266223447788f1f0b623ca27d0c6230db93e6609988ca9c1b0bec475482da662383441680611f42083c82a4e0d905a01749988e0c9bab127c25a482d80c601846b193330dc60bec35e8dd526621a8441b882d266e4c8c26f8f989ac71a8c17b931892170a341ab48399aea05246b14831906220e4485850b119520e627a84f9119920c641c883109e220da995c78707254c8e030805f26563bc2416d32310594cde031805f00ba38346c184df1bf54cd6350863d0b994cce0629017816e))) (q (q (ReplayFast.packedGroup 6 0x50e4186544da8a65144a265453992a32ac27b8c22a8a313b42818c2ea89f0f642e4544d987213ac666544b993e13c461554498d321a545ba544782820ba2a22c68d1d29510e02e806308395106a1a81a9061d50fe13680e505410c461878311010e50e2a1ec085010e0c42284c50d09e614244d6543ba87613ec2878c2ea87726bc27b89daa8730aec15e802ea40702149015437819e02f41505435832a038c0e650c5861a4314345543387660ddc21a5431a862182c3068ae0a8632c4c30c8c8ca847508c3068607162d2b6e56d860b0c1a181c56e542fa85e182c3068adea85f2c4430c8c8aa85b186c93a542b8b96171ca14c47f07b14e4e3109392a84f1fcc3ad877d06a150963e1877906ad508e68e86131625096e12d8b0895b72b6c6448619161d507e2a0853f14c52b6e308861315b52c06a0f86130c1e2c02a10c69916f1507e6828617161d507602380a4a83715040bf54199512185c50c541784de197aa0ac6a50b261a2aa09c90d0619173e34286810b9d5046189830f04ee08aa2e7c1fd0b9d48d63469234a81f0e2426b540da0de1aaaa05c69902612fee5fd8541148d502630d92fca80f1a5464354058c12183450b53e18c124f82a01c2b5067e0c3253fca7f0a7e15045304a7f98e2151c53f54018d4a36e29ffd3ff18f2151c54353ff8a7e150453353fd99d614fc64053fb8a9612949fcc051009a135a9fbc28520f54f0630d93c0a6eb187c9ba53f5856a0c5295ac609256a4bfa9f9c6170f854fc697f88e591ca1f8a877c55b21dd4fbe1c8838f18354fb602883c0a7d7085c18953e9872249929f3c1f30b954f965558af7026626229f1c0e301494f863068ac0a7bf458c9d453dd88f619729edc5530b014ece9d987e2a7b3150c40153d78fce201a89bc5850d2a44da8b1d1630ccd45a68b48666a7ab0ad49e9c6a505dd4f463c09152a79f03ac8f3829ca4df1a4493753cd81ca19829e5c7bb0e6a05529e4c133278f1eec39a814ea78b012405553bba77620029aac54f26a94f0e21a930f87064c3a9e0c6df0cb94efe2e48661226644f29dec4ed09fe332a52fc60914bd4eee3eb92a6a7730a0433353b7856a0cd41874c5b98b6185c30a8ada98b72c0430c8c7a94bf18343058ad894bb297c62d8a5d0a7e29a262dc5410a8e316a52fc5430a7a151452f53b58c16182463f53b38f7212f29d8c69717ed198e23d8662a75f12b40b98532a75b0df423b8434a75710640228420a75311ec32053a78c121f0a53ac4ed14e94e9636185870c121bca9d1c0cd069549162ab83b524894e861929378a73f014c46e539d80a623629b0c69726c14e6e0d78348a73313fc92086b0a2bf457c35752418ab620243d99240a72f1ee43f15395870a0ddc2d4539387524bf29c8c4ed1d294e3e2f28652a71b11ec31e538b8f864e2640486b0a70b162c9c25387840217229c2c6a10b894dae280936a8feb13cc2848c2087e70fcc3fa538381be45d29c0c0cb039942ee85d86b0a6ff18ac65f537d8a3616029bdc3ab08bd4de68a39060a6ef06940685375852e35a292cc6c324b14dce1c792b6a6e32024355536f84f2198286ad0d502fd4d963479364a6db076c13a823089fb13f427f84e918694dae27e84e913594da627989caa6cb1b0c3049364a6cf0b247c453658b0e49629b1c2790c794d862798e9480070974001535f8a1a4c22889c19b2225044e01e811284b7174c12d470381ba1c0a9a3c0e70e310cc60cf83308277068409d516584c64592904c47f24114a9e30492a6a41f03ac9074d6b87ee35aa825d34720954d760ce8160a603182498052bb8ba64aea8e7c0d9239d4b3613892cca5ab06ac96a522f8c2248ba9acc61d0ccd47ce06c91f288db016c23648538aa2214a9abc54f26ad35562318d54a653156c9945353834e0502958c609256106b607e81aca5f7181c97d528f8a7a4a3a3ffc0d50ffd421e3709086a0ef1a3483b507384ea41ca126c44f049a4d4c9ac80a8a6b710d4252837709ad4d6600b80190456033c21a535782da14d29aac16d0a661a241895353817602f4115802d08694d46240827901a14d3e23e8f10a69b1bdc83253498a2a16029a2c1d304014d0e15a82eaa677145499d5339a6724bea99ec0650712107299dc4a5250d4ce63f587f90ca54cb62eb861725214c9e1378206822712cc089532583a60812991c6870b950b4e32b82d30d614c8634482eea62f0d8c449530d855e0c3a0e8c1d126194c163d984b6a573403480f85fb1f6d4a9e1c892b0a4ab3d3c92a86110c1e31ea92acf4f1a0a18546444f4f8c0e182c3048c7c9d0b3a147a752218aa2134a34dc69b0d2e3462902c6a507b917c62f385db0be234028dcc3f1090d44d6625862b18a144ce352858b0b8942fe2f985dd18910fce85f83f2a1870c4c12190b28feb42fc70587f51c1d42fe9a1933aa12f17d42f98c42a07717442f385e518913f4662192b918793e6e97486529f3303849104edb83aa07c2702c06b141537d625285329b7f036423488169b731a2c4128da58b2600ba6b4c6e70cc535561b88439084d0d36189834c921b076c85f48e1853a187c152489381d6071c0e6829d054a18e62aa86e5268118de31b80cf0c71216602580a4905301f4079819922211f3627784f509f632aa376c1c92272071a2e6c71900e602f400c83d8888f) (ReplayFast.packedGroup 6 0x96612c8660aab3153c256816b2ab2559ea2f8536aab3153ca908533086a05ac85251ef83da51e21edc61b07b61b940f6956887b74e7c041804b07b647bc83c954f095a5562a98d5311d91556608c82c528a60bf28f7d1ef04660e8c07181e2a8670c6418e8b86a3df012c041943303da47bc1d983a503c602dc0f49532aa9b41e4aa79566a3df50cc0f683db00961e74ab583bd013655642ad914b23de033caa65559a86607b41ed879d2ad6198431983d92ab155ae1ba955987e62b4aaa6c3d9277d50ce29283b303da078c05e80e528665534aac50538d4a552c34543db8c36414c11983db0dca55a6333916322b9559e08c82c487b7414c119804b2ace14943ce956b01ca0a7405480cf07460f6cab4556ba0a608cc02595670a4a1e7433081dd01520e8c12c956987e613f4a39c233185a51cc6288c4b1876315c29e86c30c1a1a542f09234aacf0ecc0f180e52acb07743305563864a2f0aab0c03500d9557e30c8240aabb1784625555b8fd217faa1dc3752a9d1426284943aaab31294a90555785de5556080868aaa83347c10c8bc6a0a7186c0f6954101ca0a7406594ed039941368268f2920a5554e1f784091b9d550630d81ed0cce1b9436c86610096020ca7f81dd01520e8caa09078a8af515c58c5541823205acaa05551823200baaa7c2b1056600ba74ac68d28923a52aa5c2b72a9555362529544aa970ae401755498c8219827eecfd71bce082c7c84f759b0a13846fe4dc59df613847ee4da39b8a3dd41088da29b8b08341078dc4aa8350d410f9540aa8f09f410155458a9e14dc0b3856b2a871204330554181961902a42c53f290954fe0d59434aa7b05ac29b553b8a7a14fc6335539864a0c5c9bc55379bae54d67e5820b1f0d54ce2ac905f005e046c26955319e1e051c6f14c21a6d63082a97c6a70d1554b60c986dc9103028c440552b862e0c22a93c6a32a4d49b62aa926c81f303e407d868aaa531a842e5552785720baaa92c1ab0ad5476e8ed8f6d041e36eaa91c55b243942fe85f8c470bc2314aa90c54f0a61547e4b085e1128d54762a79274aa372df41928bc4aa3312b429955178d5a545634b869519b5476e10682111b2d0cde19b91daaa27155489c499f933e544c28284eb1341267e5f28bcb09f2267aa89c99d09de2f329abd25126ae12ac21a441f8022008402e80630786107aa88c2730541543623e8420939713ec4ea49ad8b0e41c2281d50d135a140c28789ca935b543461685071359543627684f71859542ea8695112a1530c6a898a050a0a13bc61855139936274c27c8c28aa1f543ca8889bb09d6279aa88c50509de30daa87cc2d194213e44ec550d993e275c27c8c2aaa1726e427589e4aa1305b493d5507a46248caa82cbcd164e04cc4ce550388424eac84655018d322df2a7fc05310dd53f60b68536892f192424b54fb817602e41a554f986ea0f722eac5d51a2953de09194baa9eb04cc78253bb8c12150c9dd54f38d4a171aa78c6c31985430624f90c0a9cb0e44a7254ef8dc252baa76c6e50aaa1b72a75c79b0f5553a635094e6a7e30e3c2f393f0a9cf1b8428d86b8a9cb0e3c60e54e38ab2134aa70c4f3192d4d8634693609b4b16446d254dfa82a00baa6ec16d061d536e27d89f0a9b3139ca6bc12324d1535634c8846a9a70e8426b54d180a20efca67c02d03e1211e2c38609108d1bc6378859aa97b1824a5e54cd80a24702a65c34b04fe09ec2e454c98c3a117aa63c7570ef14a9e1c893b3254d531630b86091621476637391d8a987453424946f18fc21bc2455c5871155222e44586b0a7771a3c36193baa983185c3048ae6a97f141c27689daa97b1aac445c8090fba222aa5dc2fd058952e60df80d0a96f4e5c95354ad8fca1d4482c541385ee52b29a1c2b528264d0aa5ac2f721253e6e30485e9051a3e6c4455465a8ca33e23e9c7d70fa50af615e9410a967156ca5454b18dbe52be35190f4a95b048c16254ab828e3be2580cb010c0e18343048b02a953187493a52d7a5ae5042a53c6c321424bfaa52c75d0fc9528e0b682af28d351a498654a1826601ac0a985770fb31cd43ec52f19006161c978549f8b121a7431585b583f216d28bdc06322f552760b6944098b720941df4a5f94be316aa4dcb49139e04cc64b549987020f829d2c68f2749525e9cb85a0a92b042427384b6a8ef04cc14281f91dd151d613e800a984351d461084f5135530bea3b8c2f09de26baa49c0bd0ad551e60b6947885a7124416954918be60a3416947cf820204fa2b8c7cf0ae1523e3489486a91b0c8c10b9232a9170a3455d5489863a1f0aa43c31d27a21b52a42c4890aed520e1438652a9031234a3fc5f3050e0b4aa3ed1050f1d51ee17b90daa8f30abc859547789d614144ed547589e2142c4e5547397aa0c7456954718dc60bec360c51d0d8151bea2c804b032951b62468654a8d74bb42d45469835249ee189927b061d1fde3f387f6a8cf150c63b54658c5633c2a31c1d30b9551863618d1ea8bf11e421a545d8d861f0a960c1d525814e4634b9390a8b7516c30c860b15cd516e630860d15a951660ca80e30151515e56985df1619515600b802d077949be337926ea8a7162c94e4ad7a8a6182c3068ad6a8a731d430c8afaa89b32b428689d8a89711e42b547f5810a006c18844fda89a13f43fa944aa8a3)) (q (ReplayFast.packedGroup 6 0x4c9c32f563ba72a10d2af1c1a523114bee31595e325f558e619296378d8a0c5c83d563585d60bbc0d99557028108e618c8238ac6749949b85631844a0c4a8e1c017238558be02380aaac5b0c741a855c783da0a7aad4c0e703914b1e2ab83b309a13e7624092c69f2f06c4ad44f7183f2571a002cf971f3a3dc40028e54ac570f0c28a83beac530a34574473d86e210a439e839481c300fc0705627809e1342b12c6991069336607b80fb0a6532f62ac84d693ff33644ff84ef1979588e2188386ac4309e411855c38d3a07e4ae146fba0ba0c9437d50438aae13627cfc6910a8a1f0a7cad0431f2a16b47cf50438b6216bc8214d159a2a17842f685f319fd345668a8d0b0bba340268ac5d70bd23452b0fc5ef1a15242648480d0ac3b082c72d561b84163bbab0cc27f0c79585e01383beac2b03cc09b561381e6057ab08c4df0a21583e1b9846b07995836019806cac171a6434b8b30ac1305d4b00c0152c010c161558304ac0f06c40ba5605836a050ab01c07f00fa38fab00c02b077d57fe7be82c91fd509d631185a883b7076c13a8200abfb069ca1a55fb81ce0732afcc143027e02e400a8074abef11dc1be83e0abeb4674af9c2ad05ea0134162444188820902318c4750c6157c613e8206abdf06cc0a155ed8ad21602af5c3372466462c1b555e98a0e1514a2246f78dee4d2aaf3c463092957962a08866a773151408584bca5070bdc94152dd8bca183c575c68f25ba19b433586f295c7048c86d43858d0a14cc29b838528bd25fe3dd878127720d5a4becae312fe13fc4be498795d62bf4280898695c714342838ae2a8270ab4a0955e388721942af0c55708bd4dd63149374abbf0bd486d55dd86361f0aaedc2ab0a820c6c0c083250e8244c418255d980a255fa978c68f25e1575e18d8922aa6b01948ed953481fb017c18880fd005d575668386151915463e11194788f3f06940ba475386e611ac02d808103321c743d0842688571874312829e8443037c8c740058bf6097c237843b085608d40038005085208843a9879e885710ec11a85fb01be11bc2158098a21f06a488755d3834213744ca530b88e24c2aae8c46509be4c2aae7c46b06e60f2a390c0350e410d861b086dca37f06848df55cd86de0f9c25983929beb152c6fa47978f661e5aae5cf8305923fbaae4c3ad0c464bf2801d00309c23c12a4ec54f2939571e15582ccab8b0eb478f50a1a142111a972d2e50d55570e1558325059957060998ef2ab7f1a9498c55298b16018c0309528ab7b186caddc3ad25f956e62e09546a8370c7ca0d537d8aa64df2381c4650e0545960cd9164ab33153cacc55238146548aa7ec54f29f956de36f9358a5ff182497f522f8a7e48baa8cc54f2a3149e62a59278a57b03d49a95119805a4af2096c05702590aee15d830c88b3015c88c445788b21b6c22b55b587fa00dc03653f38d1e4fca96dc68f25b556ce02790b5024d56c63ee85a0ab5f0a3483d55ab809e0ef2ad2c2b30589451e8a386aca58f09cc9635169a2d21972ad1cec31ba6051c782559b8196033431e55698106022422e504ba09637c4ab48e0eab2f0b6434551df8c6a19823fac085010e02fc06091df0fe9038607080a8ab2b16341d285a88007035c00145bf8b7e1a2aac4c6a50b95026e0f6809aa6c314fc9b0557381764e02aa6d57318215516017816906214e760f7954c919b0ab494f409b8136186cac494ed2a8a4e7402988cd09e6232aac4c61b29da13f404d4239843208e204dc61b29da026a80bc3c919c9096636286c31785026e12c95892b2e026c0918195034a405caa2d5970246480caa291c9077207a42919532aa8b472426b9457895241e28e4c3a5094e135a12cd58904b230446648cfb0d2214f458c94611a3e1834a434fb5835247240e64e7d810a021c1894259ab2e026c30d959528f207bc0f49587273e566c73e845b04b139f6161852520323ed47e48e7d046a569212cc09b2b2a07bc03994792b12186c2929545281216a4a2b858d2b46383c12c904b15a5551604d95972b2a07bc901861b24ae07a49cf959b216a5514ad7559b8c36566c938858d2b5556be83c84ab2a4156b605a80bf039954eea9d8cad0a8631e2ad5c4352b324292abfc0892afd56a60db830eab4f05a408c8194ab4b17dc56955a39fc63a4411a95871f7d568629e8576ab3f02d4060829cab3b03ac0e6559bab3616341d185a8ab37022483c9599823205ac0ca5473a13a1722a2bd4570bee51caa8cc16b2a31562e067958a845309b411455978db20f142aa9595ab1203ac88681ccab270114039559185864062886c0cb2219563e18b8ab8a3d307748f4558d80a216a2ac5c0bd0539473e01d91ceab131b9c30d931cab0f075411755858c361b9c3335583855e0b12ac0c21920d955fe1bb802e932b03bc09b409b81361b9c30d952c87b713fc4ca427784ee08c204dc61b07b6026c2ac812309b253b4291557d85de0bac0d98140aaf7374c7e4820b1f05026e30d94ed013555de13d8202aadb512c29b409b89fa55b40f683db2812020c02481e92aee41e4aa781192ab212b4aba809b039955e613f8640aaeb058caba5577a9fe014ca395575834e041aaa0d541163155ce5e3832516fd55c60da8106aadf033c1a4538b8d1a4e2aab6c3db0c3616342d4556b88621152ab4c3e91bf1) (q (ReplayFast.packedGroup 6 0x4ac09d887904320bd42618fa48277030c06088ad0c7904ae0f680c1016a021c042829d10f208647d28f3705863ada048c6290d8a254404889590bea236c40193930dea51b447640918d8a22b4ac0887880cb2544002821100ca24e434785ef0bd2182446d895910ae24940468d7b118102362a0831b0d8a5092007c863000a0234048812b001e020c04380851e56392c0bc82c31d5104ae0448083010a395c79981791d61024604180851caa3cc40bc82c31d5d003e2fc8005011a020c04283f7001e393471e8d23060239441ac8e991182240c2a29636801f0dcc235821d0432086c02a80bf00f2008c04280d50066024409d881701321c2c380800f2c1a04ac0a08ee28277021421d8f34812305640ad9110811b0154044808300f2021c0428f7f1c9e3cb47be8f6301aa00cc0ac815b08d60dcc10d821d2221001606180c1010e009404680910276080c00284c5296225444a288b303da21e410c86410eb1001609d83cd0122023441586a3000a1b8487a400590661a8c17c80c3018218ec00288ff0db243d2002c0250182080c0028943117a2484473828d091a3702002c0050ea6369a002c0870eb202247ca80830b5e16b400247598eb216bc2d68f668eb33eec2d88f6a8ea716c46ff43cd827602441e694b112c91316043808523b90f3606080b5054a0be4415413b8122023406080b5226604ec98d808d012244cc09d8281018202d4042861b2812196c1c48895053a0be49db82f5055a254443c88b3058a183411c81090eb21b74a2987b50a76131424e84bb120504ee41983cd03da021ca5888e312a222cc43c82191b520a1446082f51b55024604680910ea6229c012943d228a04ea453c0c3018202fc00d80b5114e206445689090c7a1722453c1ed2b3d1d4e0488753112b07b4046482ba47625623a9c0c1016a0a741a6c8e3112d0246048834d11c6030405f889706850d3604880c1004a080409dc0c1017e021c0428891069902460468089010601e40438085114e20cc09d882b113e2544460943d25c622cc46483251b1236b46a88ddf1b7a35e410d821d01ae11ac1b9819901e61d4c05991110e7602440af420991c622ca09dc08d106622c44a580c101861904012820902762252458c0c11161232604380851b62234c6c6413b8b6204ea458c58b0d424d142e548a78106021ca1e88190c460952448c683264511b604480850d0222c41e8c5490a6d0236419808c828b238c1a4408d828a02341e8892b128a52c42f4894287a3175c49e4145811a05141e8813b8182030c32080c1004a08240448d9d010e04ec6d385ad127d0f462d8894a8277364c2fd8da6811b023406180c1017e0224042813b0a721a0434286890b8a172c73e863d1af60d2209dc08d0276022404285490a6e1a0434286890b8a172c44883cd10ae1b9435d89390bde236a1e6c0c3018218f218ac4cd078102362d581450112020c03c8087010a25946cd92e3011a0c5477283cd1a8e35cc6c18d7d04c611c41b98d7f00b603648cd43159b364b8c04680c3017e3a6418a846d0ad6021c0448db301063534013801329d20f041e88dae88db3a640448083004e004c04283011a92363c09d94e90782362c1e8c4571ad60f4218ac0c3017e15ac74c8089004e004c043808529d215241e085370d1235ac18a88a6879b366c89f92e3011a16ac0418087010a11b46ad8d911b6e0c041e6878f0e724aac0bc82c31ad90f360448e0306e611ac1e683ef1c1111b6270891c811b16ac044808300f2021c0428d511bbe36246d6846d1af202346f2446d8112377c0418d510d42009c009813b29d242f41e08d6b1bb6115c1e8c43d119104ee06180bf0ad502360cc80f306e611ac270813b08da0f443c787930e721e6c396935d02be109c09b821b043a0234048812ca27f1a8406180c1004a1aec36f863d270d366e35080c1016a020c0098087004a0be417b86bb0dae1b7c152913e9af7004c456919c92271b5c12a4843908624e2471c087010a46ca421c5e912b10516421814512c9234e1808ddc9123030405f8087010a0b541a64145810a022406180bf0d42238c17b86a10182021c01280850402172c34381450626036a0a2c0c1004a08046cd80851b1a021c6d880bf00460c4c0a283431af6377418091809087210c48985d711a6030401282031b3607e417b88909227175c49c4857804e004c42b84212c561072469c0850112030c05f88d311c71aec36c86e111c5234e06180c1004a1a8c3208209112b37fc2d78d9a90872514421892b0bde10844694843925602fc01185e91286050448988431b9e35ec09986b525062252b30c6210b5149d630f9274acbf1b0c30585470f85597601584ab1ea2581eb038530acb7503497f565994e214f45425657acae0894a285657805e05cc188521d874210c490e5655885e15a429856538d86181ca225651864215043e154a587224bfa9c7c60f271d4ade30b8241294a167a837d06f0b3904e607781388f4f183c95b44458c2a11143d385a0ac9f14fc4de564d8aba15d2b25c78d0f0941fe83f95ceac930364ae7843b1059591e0cf8994ab6b0374ada56458c1e184463554a78c12529a8a3c699228d590e652850d13a127ae27f850713d5590628389dc8cbf18d432f55cd807a5732b1fc6a505e558f610c83088b6b1a742da55f1abe2) (ReplayFast.packedGroup 6 0x2c5457e848d15bd1f363e68ea90a0e143464a49eb93d6590a757c08908f24b12755c6d706d53aa63e68ccd0f9a140464f4e9d9d5227bc4eb84e913c93596ad18d651d3a05346bb4d65829605246b24ea99d5252fc4e64ea989fe4da273ed0ab0ad5397610c83c91f61395606582029ca30a5c1b54df993360ff46fc4e4d856a389a725c3a7208538be1d684d50d0a3c7a716c681024632f4715c3890b4138a624f83910a8612d2713d25129fa3e5ca254e258bd61682711c3a70a45388618e93f29c3f17b46754e1d802a0464a2c4e1bacb215142a08caa9c331b6436b8454910318944404e178d0e19fc17542098c2618ac2c482089c2b119c0d187129c1309fc9654e0381ca0124054912b0ab6452c92482a08f4301048fb473f88ce036421d815f0e7e1cec3d0870d084e001c04b4dff84de44f4aef829c9bbf3f4495d903b18a536de121829e9b6716ac1e74be589e613fc5f24db186ea0f626d7c3e32139351615f8d5c816745246a28e2d042238740598e2c9b5b09cc8bd40b3a2923514059820f1c32387c13793169b530d741a54da7808a42326cec2790b91366e23d82731ad9364623283e523051dce25681068207040c08285c286671dcc1994d8d85fe4d726c5c4350a9a14ca2e1c5bb0b861a2a2dfc5b90b7d173e15b85cf28293626234826b0e2d360e20a87189aff1ebc24940b3816638648a48d45041e38b23bac3e523ad1bee18b86fa8c5f1b6c33340b38eea45243178e2f1c2a02cc6a2462f9c2a02e406581d3040256e41638e25232a35140d281ab254638ac8df872f0f2a074c10195b90b563894716847107ee18ba3bac0cb1c3e0b6c9a247718aa2135a059ce1f00ae02cc06e8e288c5f13841e740b38352388413581ab1c5611d40d28e1700fa065c06580b30e3a1dc43ba8d7f0c5e16ac1039109058e459470d4d7f8196190c8408e1d0c9238a26bec47f07c135ee075919e9ae7118c1b884289adf19249c140ff81fe55526b6c05d01d203426b0c07f04c61c5a6aec8252541356e05d80bd0c7d35460d488929a9f037c32784989a9b09e49d44d4784da4c7a695c41300ed348e21b93ac9427104c03a499b933637c41f8903c93370f941f58e06930f436c4acc04d024d252e30b861515c12516283850d1945250e6038bc1064a2dd249fcb71180a0c945de493995922aac1928ab89257264c4cd89a6924b2fbc5fe84ff182124862f08b0c923b25f44c349138ab61152487ce231da124264848edd087a38a2484c43f0872389a39ec4390e79240e1b7929a91cf01441e148db81aa456a469c4392bcd23263a6806c918f453424a48c1801a0f2a45ec313035e0c3245cc8b9117a353c1068d4a917b083c1088e4c917339d4b0e8d5c9167476ca9b45f9a19217e46b7820b1d6917e62fc820d1ac122c629e964e915b2d4c5d2832517dd229e5d58b5b064a2fda44fcbd5063e0c5c51a4895863a0c7c509489187e20f946f9487981d201da431d2710775215e70483f7208d213e346907a90871b0c4aa483381060214952482b891a15da414c49f09da12da3acd061219a41723aac6e525151d4e1d6927d10a519062a8851524b90d2628a9220800b02fc05a80890046004c0428e99000a07240e381270a9214dc3448e7d2bbe036c1624005804e004c002864103861fd41a488c711722294427891d026643821a4c54f2406030405f86410386009c00987f50692021404485370d121a04011814122e519062a788f2800b00144b2463b8112020c1d48456879b187432e4005800a030c01383cd07c117e610782111d550f361e6848785f63c621e6c3cd2b5911b605a81cc879b0014061802712ca0f64a7483e0864f152436e421d8c4a41d210dc6830d0e1712104c2390432556c3aa415b8c264ab209dc083010e4bd2032c1471d81006e7a585b11e5d003e1fb8486800b00140078065003604ec0acc6a3018202d4041808725060bdc15289130d7504ee00d86a300ca030c06080b50026009414e928305ee54d40f882030c7a44ca00dc065003604ec05f8145816a071a09dc2c3012302fc05a81cd0aaa480a00dc01b017e030c05a80c112120194048846d0d75024606080b50dbe0a94a9a406585f2238c06d8f19112d003e06180c1017e006c05a8087010a003c0328091116651e42628313115a2424448882a8123019404888ad22822562048c025018205141018005041e2544032813b001e070c49282110026021c43c860d04320c6417a95df233a34ac0919133120614f40484145800a083c4a880650276021c0a288ad10f2086417a8f62828b20ac4ac86a50bd24c5449c413b85fe015406180c1017e006c05a80890106021c042890925c6036c7bf8e4f1e5a3df47b18eeb01aa00cc2358373043a086c414406592a2001410780550186030405f801b016a02240418079010e021446080651212227c47188b325c60d0c1928f651e5e39447c68eed1f16087410d80d500660664079846b121d0196460800f12a20014108820f00aa030405a8089010601e40438025010a04ac9fa88b300ca0a7443c82191ec23eac7d48e5d1f4e080c1fb846b06e6035419483270b564482032c0c1016a019415288e129da56b2095c0c1017e0512032c083010e0954311861f1085003e104886312a20014108820f0182004c0438025001e080c10080652266))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec3ff5377810a4dda84bc75d04713106b0f85ed212e17dc620561facb2587c62956598bd2425a723c07b0102391ab2ac0852ab145de2f99176ac9f2c5cb21c285181d11ce23983ce9ae717ec6b94b15850a0a3458a56338d1e1a4465a54818d2e52028a6c4630876124c8a68098ac5b01fc03d80811cc958ae30f91b6ac431454b0ec55109b1585e82f84d6a2430dbc89056158a96135a74ec7cd1d39448602d8473224155663458f21895a12ac017438387062332081c3d5020600ba78bc6852ab134a66948f171c7210fc790560d8c4a073ab03c3470589580e0d58580abdb1b145e35073a0e6371c3248e0aa0e719143238dc09eeb3dd4708406580ca372a63bd07322060baa4e5c4ed13952a0e5418a650a8231da8a1c68d2285542e23d8434a6a305cc3b94b59810e4d42410c07d10412d16a858a3c9323151c2a18a4c808b01141e1498d8baa40624c5c98b168a2644276898c968b13bc2838b589317262c5a284fb16a1579e25284ad024d35be2348d6eabbb0d14a1c927aab2f552cacb55d380924f8aa0dc39b26b9398e03f807b1cc54636853918d2b9d039637285530cce116c0728858a4a7506c2a09252a98b150c1c893b31e6142de34186870b8d216622d885908a92b7e56f8c7f0c322c1256fc6170c2a2b7a275d4c5160a1834683440d89d642dc3cb840cab731a3c30790c8a5cf54dc97395c2a94f1a3ca5355af891a195a009c0132c2d568e34a85e10d5956062f68a8a902f036440b45b58b1216d274fcd6702963a7aa35c1e728d5000e0bc8002aa17542c52448178876118c40b556b8a82209aaadc325104d55660838da4950714fc2a38a82aaaf34841468c10aa6f0c94182553594e61504656550b864a28c2a7eccc70a7a33e2a6fc687057251aaa69c60919194db69b689f70c12280a9b6c60f0c0e27d2131c26704c63d8a0f0c6870d061a240f0936d2c42171aa4fd6070a6d520634c8b5aa8ff155c8f1546d8d3e2dfa956c6152559024617d809091230fbc448521d8a964872a2bc4312cb908e63068238a8971524af6422188d208829b9c02926e550fe28a8764a457150491540038336000a968c20b25a1429e23590a69ae710e46b952bb8aa24aea7d8c6e71f611dd62328774a877189486c5415848a50fa871c24921c5366e0448d9aa81b155ca6953f58a9259529f8c0d52c19443e138910ea6c711ec9b153e98292574a985c4db26151fd601387f4a6fb1b849be523f8a9648fa7d5c18f1f554f6e03d9602a233009c88c53918d224e4233ec6910cf94efe15c9556a75318249f85387a03654729c1c61929014dce00a9558a54f150c95353698c2651fa3fac0130fe94d762a6956a8a07140ca8544438a7e110a9a6c2b728294d2e1ba837f09ad4c8684e845aa1cf038c773426181c6098281cc04d21cd40de0cc96149c07093c701435f86be1b7213cc279246137e6340932090bf068c42f4df78c660f5c9df499b9bee266c1fa83ed07ce37ba6fbcdf9206e10041fc8df6a06f40dc2038dea9bf337e481c491f923e4002991c5530c420ea422a427b8dca4f6a103c27b040d4c7e29f839109fe58ca878c50d217643c2415c53f1055480630f9200a62f0c9496252f5843a51e2979c1331dc93c8e0998f229ee31a747b852f18dce0a6c1e252e38d424e1498a827d268946ee21191bb08414b2e28c87649cfb06ac73e4edd9dba4cb2962c2ab21ad493e348924ea577145c26946718ce21ab2956c54327d13ac63488eb0a54b04cc2778ea0a547042c97252a18642184c400529b89f653d2945c31f2b5d4a0e18f88009da70eec769525d8a8a042c9a68828a08b0e24a044df99bf2411291dc4a527f64702728c6e71ca147de2ee8a54a3cf3464690862b1a3d477630486171585472e19080930a8e41ae8358240984b1a3c3488c24985f0ea478f4c239942141c4f34c21984230bc61189cd09f2325218ac04f062946fe09982d0a3671774a4f4f0f82663c3a8cdc3451fdd46660ed9233062609ec8c1c1af069546061a28fc0a2f7145c8565177851a3f2a8b9c4a728ad4596232849482a7015c02a81529207016c4814e179c2e171a8adc4f3269545562748e28a28f315c61d84f3186d28ce32d86590db9284634382b9056e4bb478f4a0f9466284418b8a0e94670c7418c8a32a28b0c8418d8ab6a283018ca1d4ded9bde10ec6f64f179a523c5a416c0d9006620b48bb513f87020f62891c0170052049a87ac0bb23cd433608f81191b49432636295dca103153422f505d864a2f5208bc4b3022d411e02685ff80920652181c5ff25e60c0a81dd1992af20c327e8c2ad119a537a7ddc6150c1634227d8c61f20a93eae0718fa9808e029a7d3c2c50d061aea7cac2b3027d3e361c083dc9bbf17b462245f1a3961aea2f5c4ad095641e22efd54f0d1517566ef85f10baa17ac2ef8cfe8bab17c468585970be21752712ce250bd650327c5c60f26e53dae016822e9ecf13fc91a4903920611cc8914f658aae52a27b0c61d0dca419a7a5c60925e13cde19291469e6b17cc41a828d22a93cce373861f052e199a798c391088d09a61da82689e5f19cc8384f2b8db2117a776c66f0cd615149274ee58d62053c39988109dc717b430b859b1dbb4f443f24ed19fe23edc1808f489d8301ac6eb4eb18a8a3ac275bc2892c593ac6085924e9d53) (ReplayFast.packedGroup 6 0x18402e8011003e22cc0f8825123f5045620f88df012a07b442e406380c6017420d409591b20b3400e841f018a02dc030805f00ba004400f889905ea0d9416185f911fa07c4465823328860e2441e8df903920d9c0bb91c7117200e406b80950e161c8c08a80ef1b0a21161058ef2907b212441e884520921e9a47ec3ad2885237e373888691b30174166806100c610741d688cb1a2a172406480c70c790d9620f806300ba004400f8365126e1072465c41f0dce004400f934103e11c0e39687028fa30324010862508690b364258905003a258416689270a7a143420f88a1119615cc3e881092bbd232e20f806300be147c48c82f520050b3600e892712c2143483088090f66249c29e806300ba147c48c841b07122342097c2ab03ee0cbc166401d803a04bc799841e825f04bc2be8898825f007420f86e90022007c46f401d883e04bc17a841f0dd2018402e885d003a1b74439c2511165007620f812f003a00442a88555024e577a42ec0c7016e158e1508562825f04bc45048558a0e042ca62456380c20174459435b8a8e450a097c84b025e157444c84e70a2a258434c9061100e1ef448c90c1120904be097841f0dd20d6c2b188cb122d138e02f805d09c636022b1c41f00be017448c84fb026636041b184e286b704bc27385150ac61a64830880b10ba24542f988f10d1a107c37480c5003a070c42a854502164b9424e86750a9214cc95086dd02ea21cc1ad824b24652176273906110121ecc099885d083e018c030805f00ba3bcc7ba820b06c63bea42ec515083e17cc47e9659038621722b1c12f122e04cc28a8901083e018402f801d002223642b181c310c2049c4a0c10b1d2d236628a8901083e017c02e801d0022070c43081270216357a2b1c5151202107c02f820b05920b0c74d81c302162182164c363083d04be030805f00ba2264425857b025e245c0998eeb1aee083c784412f8a2a139c1f1806100be0174830812f059204cc775820f1aed0b2627390610a2a0f8c02f812f02663c22097c8110e6620243d9856d00c6017c478894111b204bc2b18f0105922532097c12f029d236620f810b038621522b1c56d083e0074008856311b23b124a6c41f1e1a0d747e2494180c6018402f805d1dd63df46cb8f85025e051c2b1c4710ac524de1d6825103e124ce24f93a88cfb127c33e48d98386049a46bc5d7266123462778dd4919f017c00e80110266042c0938ea09197107c0e1886100be0074008934912022124093810b2549220e2a5926290df1e049594869a9563af2271c06100be586c77c441f909621a402980c7018a02dc030805d0022007c20f829d26660b0c0f885f91106071c271855510de37e444c88d90be6235c461c6e5110d21be271841f00a6230c142889910dd138e4658869083e017400f801103e24ccc031857d09c610742d386dc9197220c02e80b7018e107c14e8061003e21a416185f9002207c4425805311862364a7f82851bf217cc27183c511ad220e00f8011083e018405b80c7053a07c4999884b10d2014c461805f05ee54a4467851b11062344a7f94771195233e029889911b91f2685e85170d02488220fc0c7083e0314449441f883e187c8db9332883f21a402980c5016e018c02e841f0f92235c99981c70aaa108427186dc8f93107c0f688c3051a018402e80c7016e0a944258869018a0b0c2fc90a11bf217cc0e681c724da24da20fc06100ba031c05b82a5109621a402988c30dae1b6c3118625058617e43e488cf1266107c14689370be637e23e4c8690586212c02988c321420a3446b894d12824cdc3f0880f083e255c8328914883f1f2434086b509a6107a4a0c5d70bda250499a8956a143017406380b7054a01842fc884b00a603140e68df90bd2175c2f688d7128253a44ab4df980be01746e381471df51f2601080110d7214646fc41158a3e12bc08a45d98bb242822b1c5630f921e448eb83cb094212e2428d65910a143860919662a1431a54303862b0ce137e61e1944291ef185498f46f789da1bdc2a2932e91eb18542c290a0916b0c5ca9b489980c60174210486990d2212a442d5cb1e0921c615794dc90d357fc4b08869058e031405b81c721c2061446180c706964c3445a8133123121a606280b7038e43840c2818f021207342aa966d2bfe230c030805f10d20ba46fc93192b7e0c8c34988710a0e13ec478487180421abc40488130f661e041a992b30da21b4c43884bd10520e2443985370a665834a2f487191ee21c489b81ed11e921a6824888d1112262c357849f1012204c3d98781105212e42a18389110a58347b08869090a2262870d58321b6228446195ff018a031c1a1896100ba22d40328133114d22d687088b4acdb4e7c06280b700be01740e681c70a2a048c6b2566b824621fc65e4f0d80c6018402f8f0cacd31a8435e55ff818a02dc9cf908703993c36aff8f0ca66b0324063806300c24cd29a4c551269151d62a885808ca3181c3158650a65f13b46ea50498d2e1a644464dfd86320c6c50e4d019bfa34042f78c489bfb178c2eb8c428b9737f4705932f2091086e34386830d12172ca3a821aa373014490a4dfda37222446fe56678752598293fc3ad0a321ae436b86d924fd59962eb90588fef46cc3fb8652acc7156426c565d8cfe1a0428c90b8acb315140858828ac3f)) (q (ReplayFast.packedGroup 6 0xd04886813d03d636921a0c1410532440219fc6a50b8e164c3428661055a0014a3b8341067e35b414c842325ae05cc6ae50b18b7616e421093ab21621982094c1292a9556fe19f834101a147d617582ef067e47d2acbd4332aff17b45834c438032310a1e6d39d079a0014319863512ae55628c2c1ad261918be3179502879b00149ce86e50cc2018436d861f0d4a0f34886958b230945b615682d722da0502aacd25d2a9555462f68c04a4bb17b492e5185855a2aec0759185038e0bcc0d68e1d0281553e34b954b8bda335aa4ac6850b22134c2b5c125292906c62b581b10a6d547e2a886850b22547c1df928692030ad4480830eaa8b0c7c5075537843e10d26efc5f71bbd54ce2f68c80a9bf0c7ca6f55298dca0f3286ac31f21a9547eb1384d28c5f1b94075862f0b0153fe81c84d6a9e7143c61b4c23984613b427d89d8a4bb27ec65b925d1515539631983d70b91536ea6d8ccf0a1a279aa6dc4f329b5210601482b705d6210417754df82163bb2a5cc48104e60342a56d5f7083952ae17a8ae2a73b17b49ce532f8d8a4cbaa4ac11d005d3ac624f8eb0893b13ec27689ce82531a9424e86850d12562417983c70252139270bc6a504e209cc70b5477856a0c3c0d682f2a8d707f4ac4545182d61dcaa21c4a5269a32f41d783a7073a4dcc0174c5d83d60794a1c4841867a0502326c53f0a7a3172325c64b0c9a2102a1ccf211fa150063618d08a7531b0c5dc539f81ea0bba9cec5f31a194e2618f8f9e932303dc09348e591ca26446095387866e3e72951c50725454de61c885a0a6ef05b41578871083e06de0db927aa6e31f4462b535583d600ba87dc1a921f6072299ac54922714cce19093f28fa32cdc3e88c450d324ccc3ee8c510bda4cda999c8090bda1aaa998cb8126f22f52997c31927e54c7e273915b8246456c910531998ae4c5e6208b370d3231144dd8c3718a213eca5e5305a2b6134a82ec6eb20e92e069818b27260641745c05303971a0c9459b52f389960b12976d4ad26594b760288926a59b0a148e54c3d8bc230f2962d1ed262d305e49384d294a329442a38541182d2946528853f14954a9626b92638952129c928c1eb24870794017523dac0235727fac1a7028539ee05e80cd038d39de73d8e019c0210ec21c8e769c033fd421f8e78804300847008439087e355a73dce7b201610f47fb52298246560a3e9c7d31055437e19290df2589488e10c86fa955f310480c483d907a2e0418e8aaea3174a64afe515b8246456a8b9c29f1f95456e34494baa233071406850cd8d2e450a3a8d32d050a1f943a8966480230044b0b4b5980222d62863c01126ed43060089654a17b0044aac41038022040a790c0111e413c5e0088f16a073004481c50a18022565a84cc0112bb9425e008946aa0f30044a6f5063802245ca508c01114213abe0088eae9b4b00446d2505f802243322efc0110bbd3f460088fd09abb00446ae4d4580223512829c0112bb138260088e08a0930044a5c50038022595a7f9c01120a53f1600892429f3b0044a284f75802257aa786c0111f393c1e00895449d8b0044abf4e9780224e7219bc011066d37e600895329bdb0044aa74db98022552a6bbc01128710c4600883109ac70044a004d5f802236e26a9c01125d93546008918a9887004488c4abb80224b3214cc01105312586008922292af004491e494d802242624a3c011218d24de008907881a30044068402f802200ba493c01120bd24660089062922f18e4a3c4915851a244618f8356920b0e444d44901835a0bb247ec2fd2b05232e6298c1d0ac6232c61c48f78d2e13b49144895912a28fc1908aba91e30e4452548e58a8a150c52548dd85ae57ba46cc61d21b1233e156913e888f150c1c888f70cda19bc47284469197123481e48a1a55a4dc244ec3892651212e283884a9133141c758485d90ba4cda446d0ed292a51ea444c69922852186996828510bb425c3f24851a2d60952425d2ad271121260498182907b0c6418b8aba906f1b0c62847d1986e13ec4dd45eb802217aa2b1cc2b29ca310a20fc1eb083d138e79893971c51107e008935524a2089479043658c42073a166c61d039d03fe0d28185038d03261d086f8818f1a941f040c586ba354205bc011023e5542030c6e50cb9017e0fe94f280bb03d40a0405381fe0502010cded1aa5004620f801105f6014c46e80111ac60d9400882cd09c6146c06480c50ad6107c00886e3111a3c6448888370192031c06280b700c201740108f0700be365c0e481470a9e3ab436e81850a6a4e1c3e8856289c7107c0088f1900c23c1c7c1436589c60d9442544e38022358c45043658266004420f8f19128e017e030805f1fe50b36166841f09ce00441b286e30d7a1a0c1628927018a02dc425850109ea072409188f086cb004417d841e859b107c00882fb09ce42b400842c98a824b7208ac36f0725025627d92f280c719ac33a92e4803f19d4982401d8c4246c2008d39f1096018c48c801d124e007c8ad88090f6613cc00880950a3e0454444854f10a1045602f81331e0a0b242714095818a02dc2ac81c880c7246400f8011003a2274493884909ea152c2a789010a3e233c430401f9232258420f82f52b7e577c008801d124e13cc08489472a3e4c0c40487b3251e241426584cf00c5004604a841f022a) (q (ReplayFast.packedGroup 6 0x186c04d94091ad656541dc8acb03d215ac4938acf112a472c528922105fa139cac1933094a3582c354809b106e29448a39444a39720dc5508b2714424b345964acfacca377c2fb8d6b15961aa404d80170d1a59dc5678699228e4782599d0b124d12b3e354809b0d1a2cca565d1cb1596182c56751cb8c1a186460d4b33906e2ccc5508a21165a18348e582812b09577652d8547183d47863578ed7901220dc61d8a5b2ca22b4a6f5c62523c135ae2c595dc801f003c6b58ed71bd5554eaa98dd107ee4002b3cc0f724f559de3728551110d59d61908ac0ace70bf474b5665acca17dcb38c5f318a928b6554832114592b46b388c4d0c1a2b42b38c6070c262b3a532c5450a862992b32d6650bee30b2b32cddf28120e24354809b0bee599225ac675096959be2a2853d150d59b60f68ddeaccb30dc37b8a5aacaf1524a4f56558a420fcab20c3bd2c4f0dd41f953598dca4d62b0dc317063a2ac2b0bcc051a122c1c5de875984321d62b04cda50b8d459e07a9166a7bf16949ef55ff87465982afec0f9024d32ee2f08cbaabd71784639554786ea50aa639cc732a8d579630d83a9210157761d99660abb33c842984ca58c4644e2639c6070c262c2262fcc5f18e6150c65254678d86344a654d467195214fc63154678a7a519aae5c6c31a3955be2548936aabb17aca2952c789da141c96350978c46425a1afc0cb01720a8200bc01706be553e2f985e11a2d552e07582a099df17cc2f08cbb0a7a33baaa3cd110c1a2c2a963c5f313c5005e15680170b161a9400281e903de42f2883c1ff0c790d7e00b81ed06bd28462f08a8e86bf005c30d8a11236e1b948b190cb002e186c50892c7236e57ccaef82f503d2551407a910725b20ba42a4835ea20f577c30d95f303d2551407a92f10d4a37dc2e7833d220d53fe00a83b9292b565400285a90d0a19fca7f52c7802e4ea4002940900a24b1c01583791fa14b1ea0480510b161a94002942b1b7207f485e411b823632f2508c0170c364b1c50895c50b1e0eb434280052b2a15acb0a4a119422005c96386a9292a147c10f914923754dbe115826d26dd55160029544a92b186c00292f12be607a428f94952a8b354c7e285a8a92b1b9c01594952a0553862f08cf0a92b35f432e54178406551ca0b54938bc227aaa2dc6c5174929d634684ff09da29d48e58c689423005c96380051422186c97e86a50b160ec40f490bc97cf1a9431a81ff0b8d2f965f28bf109da2f9a56bcad709fe516a53aca7514d151de052912b2ac9510eafb8456a7bf12fc34553bd823a24da9cdc22b04da199a963d39b275149f61d9927d258d4eae2c7856aa75317dcaae539b8d52005c9cd809b03954e6ea0480510b161a9430d8005273656546dc83cca7374e6ca0480510c36001492b90b51fa14e6ea0480510b161a9400283a3285607f401780f92bbd325e0a082ec893b1274b208c96942f0c7418f8a169933150ca2249d1a736326427d89d0a737141c27689de81cb1b94a94861d27be03925c1cac106322e0a62fc53d0a7e317a9adc9e909fe273a556c3212bc9283e507954506360c845565351805a00640f84bc1961a0c645e04017802e464e2f69192a5af1b149d4525d9bea11e48584ca38a86328a8c9c5e11a0545be95e82e8a29f387c2868340987b17b42fb8c3ca297220cb048df4802f005c9ce8f331081441e156914ea16312942a58d63a93e03dc29b4c5da2da0bba420c6a50cbf0bd4af995f5108207c22e7c6e7000a251c32f80d08b731b9c002854924b6580c2b481c501a2251c8ef45b78172524a2cfc94d0cc104f635282eb05da07fc09e9192868317b44fd4017802e167c15680170d4a0f3400b8ddf0d0a58541d38005002e1a146ef838906820d242c1855d24d2510c273954f0d5e202440887dd0faa16dc2b98e1e8683005c1a0859f8d4a0ab40028125023a36941e64341800a377c00b82ad068212946fa923f0a96135c0d783af074e358c0d6935b26a255ba1a0c2ad002e1a941e6939d002e377c1a0954f09ce0ab400286850b06164c2c8856b1bea152ca2181ad09ae58fc1c485b90cc21abc140880910261f743c0955106ae1b4418f859f151516de367859f14fd0d063528017055a0f3415680171bbe1a949ce80050b2642c4a4a94e505e61b6c36c83410ccd0f36252868a80830ebc211804109b10cfe8a4841c82533eec64040e98bda32da037c06f0bda5384651406f8bda4ef200bcddf0d4a4e7400b806f019e02f431983d708f219842e785c511c2164432e86d9019e02f4470958b03d64294846841d01d24682037c017079a5492022c6650839005e1e68ddf0d4a4e74354851f002e18cc1eb94e52162171200bc3cd0d52147c9ce8ddf008a07fc0fe90b100de4e743528ddf055a198400b800503d642f2074d14b08b5005e14e801703e101be8b7914908410116156939d079a1aa428f8e9d1bbe0cfc31a804501d2441c9ce83cd0d4a1aa419f8ddf0a3e0ab4022954b00de001434584ad18b901bea3c925c802f001400b801500de357421140e9855a553c352868b0d5e201c3de8128808b18d400286850b2216dc2108419275601c40228da5211a187407486670db2116c6c58173035a4e6cb1f433fa73a1a9415683cd0d52147c6ef80050b8e19843428591067e0d04b1f8271273635b66c585388683) (ReplayFast.packedGroup 6 0x1936532864c951b178454649dd802e2772508c0170bda2db24c7cb5509f6263a4eec5e116e5196e77e814b1b951936631854714dd01be020864d00de01042fb80170d5200147998b090bee010403789dd1e66284432d8ae5a68215440e541af855e06ba508c0411e6658ac0e549dd9e66005c35480050cc20a442e981e514ba0f542b594ba8ba71a24341800b216d0d2e91988bd069501be02085d30c72010479981ed00de010479985d3002e00149bb4165a61a48cc0b2918f01a119360f6919282e305c432685350d123e5a326c1710a6d174e02081ed2ab106be14c8243117901be00b86a905fa01bc28f8017035e466a08dc5d313b903a65cd854317250396b0d8b8280c32d246588ae5267e2fa2020c04101ca03a430d80610bee0394074811b0c9a50c4a9d947904b2010400b94931d2a17845e0411b8c3600142ac95c5075a53fc342811b1f89018603091b7038647a2490c60d19051d4e6a98f1e8c9b03a407285f7002e1aa4002855b185e163446f96728c5f19346518c7081cb17dc59c80e90c361d4c02080e5011a1b94030916908fe1204508862f09ce248259ccb390bee03a45af84e7168d285e50b967514852d7e002861b2b8a56549d58e2e959f2b3c26b4b3996722d1e02085f723262844a708541168e2d825a5cb5f09fe2d2a15ec17305792d86508892196c20c844904b61a862005c74a85e128cd2d1eaf28b3d809251da4a2c94526b52ce60209492963742acabc4a2386422ae2074d193008317dc02080e914460f4628a9269287e07040c285152a060d1c9d68423098e0f42511c04101d253645114b0985fa2b5e091966b058a2a7e1d7839d1bd9288e00b80e9008217dca4095bd153e297ca3c8259144651142f693fc953f010407485f7153b0e9c507c123110503a607485f728120e7c0209393000a4dcc49b45cf97c60c945cb41bf9902150c65b40e98b9e06fc0208a0f01d2150ca994a6194c22cf42a18b4694d72d8429e8b4c94c314fc29e8b3891872ff429e8bee8b9f06fc70f853d01d106fe02081bf0dca17dc00285cf0c3637dc8b189568b9f518c02081bf002e1aa458488c305fa283c52f85cf2552477c5ff4a0f8dca001430e952922c618cc4ab48c38082070c0df485f96ce13fc5a9484f816e37b416241bf837e230c0209479002e09645078ad717ca25f418e8285109e3bb442f4a27a866563c5644a0f837e230c02094790bee005c3548005141e50241cf9672941f096452f85cf944e1a645119444837f01042fb81bf141e186c6fb81b90b9d283e02094791446283a52ec661227a1722511d57f06325012507c04128f209644618a5f27512496492831d062e2a72492cb1b06322a7a461c8c30bee4e4c02094792b2e0104a3c88c30bee4e4c51395511c3e03a427f8e209187187402086e720e90a4e51185410a8e2cf2046c08d14e6150c533408d8a8a151c63340418526023429d85f7118656f44928a0f279e0102492c0050c3a0e9c22f9127083a0f542528883024a37b405292072799230e046853b0bee24949c988c314b9249604695810a8a03a2149c5f7011a14ec00289252b7a4b3450780410a2a0a4c14d911907ae540a507c5ed14fd2496373808d0a761aa40b785ed110e2494857854714d524962a2854314c105be37388d8811b17dc00b86a9000a023430d940907620e7c0f495451bda05bc49291dd141d460e18f9182924b005c002808d02de17dca0483b1073e37b430d81e92a8a1aa48ee85f7011a4e4ca18801702de56f430d8259124a29d637291b722c6432a492d4810d522494a22891d289a0a1453a51dda16603dc47e416f811a17dcade9393000a50241d8839f1bee10d430d92f10b9e07a4373865d1bda55148ee82c30bd605bcab88538a3bb07a430d85f7000a37b4aa286a9058a03dc07d83d125e2147c9049502a3070c7450f4eed864a22b427f8bb69c431a6412c944520c22024b0b8e211abf1824589485f915a13fc5b3447588ea217a492c6a916561a64492944496d72dac5528609154d2dae306861716d52ffe15785b9aa0e460c859408d8b72005c35482fd01190d068ee93e117fd06be00b85ed127d0236ac083410b72005ca0c808d055e560c85981251db648cc0d791df069502362fb8341283201042dc808c8083001428a855124d219840208347023a108421185bd2282131c6af408d8d1a554470f957f280a3bb4142808ca83316e49e74eed8c2e35ae3068d088683582c1a085b9141e2c246b591b70c0a52521a0c0170b724aa450782810d1a5544abf80e90682141c085915f2842183477652a9a21a560c0268edb255248ca9d0d56f058935ae00b95511c3e03a427f9405274235aaa02c5ed1779453ea0294188b735604b3294c10bee453c28a85b8a29f53049668a5f1612289c34c914f28895306a609665864255fab05d5832adf44044ac54c18dce530486cc60521b2297aa60cb09292b525451351198dce580c88c54958d325114a31c5ed09394ea6513869900de5112998d46312314b36373947e944f005c6b54a23944614fc51351e1a83e2a028e5d4c115ca183465851c98d862a526efcbd90a8e290a6b5c5ed16e12c262f694008bef17dc9d44acf823a5252565c6190c162c222fbd66d0bed29462ac8123239255bc26945f78bee59c42fb9665002e1aa434680051bbe)))) (q (q (ReplayFast.packedGroup 6 0x4aa61058fc0942b1aa417e81eb2b06079408c8ccb14294a6e292901899974ca47628880942b1aa417e861f29da1a6435588110faa20243d9958302320424354851f027e3c14a4d8cbb1052332a3e8c01f0d321aa435588130f0220443ea88090fba0bf47d6812329ee59ac56b81eb2b0637b41c483a10fa224fc31c8a1506a546e609191b92cd549f6602925f803e2e4a92ec54127154906501810b1521329e00f86990d56204c3c08d1d090a2c4a544cc610a7e329a031c10b0a8a018c7cf4a6394c62a225cacb9517712be63ac832526be2be2903c981267e26628f0ccfd079230fa8efc133215d477687a8960a15f3fd47934bf1863e0c745064bd78c1a5942520d3e10d862afc52090af2ca2597c5f8943f17ad09a634482689c2f09bc70b50df8d524c5a680c31721bd216e18b92e6883f216c20f444789fe111a61ecc3d1a0146de34b946c93ff19ac4ff49d59f5a275256bcfad15ad29467d68a5080bf164c02f51b18a9e497a8cdc54d28ad464e0159372a31f1634aff4e4780fa391a8c1c68d2c653dd629e93989e6f0c5c79b4f678a7a3d9a6b7c25f1add056617c81589e97238c7ba4117807a045a797c6c31e9527fe3638f2e905b10ec416473f833a1cfa4e8c9d113fd1c860a6872081fb50f407e5003a87a400a7ced43d1f39456e885918aa233442c78450b99ffa401c1f2901295cf0c8457350b7a216569409f4b938d3252f250ac317142a4bfc5d694851725285618b8bb1290a41824b4ca15215e13ec4b4832112f142be55f832114812e5618b86d30da2007c5d88beb088e499444e8b949997238c5678cca9343143c4d04a15863a0c7c4b384fb142941de8c18a4906422b22831d06315860c845225063863a0c7c50c506197ba0c5c5ca4beb973e0c5c5f54f97980a3bb618b8bbc946f0c7c18b8a3694c7007c53188a114d93a5630f87549c572a2c18f8c049c430e6c0e741b7824e00ac07b8cd9036e400a70fc01f16f2302c79b8bc29bef42c421a80cd25024972688ce9d203126f61c7838d1379316e0f58c5a99df286c4294cbba936150c59f8c6b0266270a4d0c4f713412d8e715966a89631a342c392b509621bba5a7cb630a7a2d3a651c2c3002132660a38f26990b329c2a08a6c990732dc2a28a8a97ff0b0ca0785a096c333dc29e8cc296bf32dc29e8cea96bb1a24a06826896ab2d2429e8b5c84d30ac42b582691bd929feab183508833326c09989d28527007c1c483a708320a4c53f8699256a28b6a0f91e10a8e31d250dc3af073a15ac4938348939752048a144198d1a20048a187d70cda1a5c34c859916a901be26884d9094e15aa00fcb5f03da01bcaa784190be601bc00f9479178a17de18c8b16883317cc00b85f716be007c0378a2d0832272c5b092c720c220243d98bff130a286cb2c8af297ff01bc00f8a3986422a6220cc06f003e17cc5af85f71472005c0f78bff000a1aa464181e90a3e50440b98d53005e0f5420c4c8383de00141d695bb0db607a4008856b07aa0cfa638cd5106192e0e28a8ca325352c3e5488321161d2d86537832115d12d7e037939c96732fcc4148be8959f15cc2ae841e956b160c1e393e6951b51e40724a39951a28e418c8a1a951b0c6c1908ab495071a34a6f95e8942316441ea839b0956588a4eec9cf0a8a25c200fc5f3003d272e00283ad0c82214c08e84b9894e24da00fc9dd003e12e42ac806f0bee001409189cb24aa2c041d392a4939717dc037801f0972272c4ee81231c3e2d7c5b086c326c238841d3888293bb001400f84b90bee0eb44eac12320c632f24e5c4b9003e17dc00b86a90bc314540e1915a8973007c03785e118e228445af8c830d321b0c28384b916c214f483b89cb288a181458080a32482127c70f44b980de12e470f49cb96be1b0c0378a110d32495464c8e20897301bc6418507142217dc00f906110221ccc40387bd10121ecc34c86a91a2a005c24f813309ca0f1c10d81c305fa0b1408484b9267a0542153c24f054d178600b806f2a0217dc2f093931d2a572c4e594450d5f32442a18cc68bc301bc65d89dd16721abc28386990d863a542f08cef2889178635786c300de277459c86990a0e007c2fb8017000a1aa474a94450a8617841d496610c4216348d8967292eb0414326893692330f5420e464d805a0dfc48c45e18bc2321200fcdf7003e01bc2fb83ad03d207bc002892710a6275400b89752a02139c74a864d288a1b0c35749d58a762a0c3108ace92eb0eb426a90b90b1a15aa357c06f0bc23442326c5f7075a07bc00281e9124e214c74a806f0b164e4c85c8a8309ce2e0a00fcdf71d2a01bc2fb80172a02007c4ba8a6f15222a3428386c327261934a22401f802e01bca808df71d2a27547768cbb0a8a141c08595e9003e1aba776cdf71d2a01bc2fb9393139601bc32680172a022e0a4eacdf71d2a01bc50189d50d8615149c889e29d2b01bc2fb8e9503da57aa74ad3931c5f07b456d401f803e2022710c5ed18f9387e2f68cd29bef01bc2f68d0c994704fc88584a92441320e2f689f698e317b46594bff800a2d1a5c1d5cb28892d862f68ce896bf01bc2f68d04968f086c1ea8dec951b17cc5464b398bc227f24e5c9cb193a141c4f143378a9a189422f845501420274217833720052c26310927c94cb2994536854314c529962a2854718c1) (ReplayFast.packedGroup 6 0x6dc83180e903ea0c8c35482fd03ee084c53a8ca6842704b40e541f78d520bf4ac19233009a3b6a0fac01f240e0d441428a18836f04b407481b700c228dc70f41b781d204b434c80610d520bf400f88e3055e560c0f681eb03ea049c07b930d0646481c0db8a6283eb1aa417e812d03d607940f688e3003e07d449381cb19de2f620dbc54d036d07d630f8755039504b603080e9025a07d400f86990d56204c3c091532a722aca0fad479025b07b403080e90d520bf43e8812d03ea07dc6618213042a128e3078d08842b01843e88d1c8427342400f86990146189431d86ab10261e0440487dd0426085468e828d14fd0856051862511c607ac0f2884f0b4238841c790de84271a64679828d22bd07de00f86990d56204c3c0925503ee31ec6588d050a860a344448a0d06a107de00f86990d56202466192ad191907d63e886a905fa2662096c7d100c203a400f86990d561aa417e8317133204b42ad80a303ea377c5dc41f58d520bf403081f50146189418b86d30da220243ee801f24ca0e240e78b952b060424445859a83eb028c2ad8ddf17d504b635482fd00c2007c34c86ab0fa21b444cc80e9062e1b4c4098781101e1d3c096892f125a31ec65889311a0a2ee414694912b062ce4247848303ca042405b8f35042a4b941b681f503ee019c2519110825b1b4c3688061003e1a6435588090fba1aa417e812d255a4184ac181090b3619dc972412d803e018434c86ab10121b4407488130f02201c3de880f0e9e1f7435482fd11f223ec5f58cc118c2560c146949103ca02dc59c90590ce2084c10a848f0906122c2d0859b06da07d40fb80670cee04b489084e51935266600f89988fa3018407486390fa233dc00f935f2a720c8c4388bc2941b0c8c43892d68fa3018431c80e9003e1a6435588090da20c5c3e88b95124b238c9bb488b90121ecc0308677096e330a3e8c01f0d321aac40487dd0d520bf45b187d090d70b3c8dc463b9ece19d47ba40e998160186030899300c2007c074863b151a1ac4409878110d6222c14289111461222e5068915155121ae00f8a8d0d62204c3c09153003e0184074863b151a1aa417e888b0d622044399880917e21a3450693092cbe2a8c4358849127121ae4358557076607bc0f480110ad604242c681552b8a01ac550488b803e1ac4409878116d6222c14289dd122228a2445c88b154918ee07480610d520bf400f8a8d0c760a7c49282851f9524968bb8aa88c771aa4492860d16d6182c551863b01352496361801f0d522cfc167861b28f224949c5809b0c7653b45304b3f8d86007c8dc8aab063a27749c58b551692150c7b08b3e951b018459549dd8c1a222a074c1ed003e0184074499995ae07ac86f80731d8103a635888090fba4cdc5b8406181d2018435482fd13ba26640f68b82933326644d349dd93320184504499980c21aa417e89dd151a26645c1c29f22ed2ce61968354951b007c03089dd13320a7c35482fd15192afe1428af2951b3fd47e58f09050a04cc57949dd80c2007c35482fd13320a7c4ee8c0e94870a1c7e549dd9fea3f2c784828702662afa4ccc1ed01d125c61438abe926b01ac6e948298d520bf4167d66b1f5a0e9474b40e980c2007c34c86ab10161b0c34680e924be20a4167936d12e2268c4ee9282859f007c34c86ab10261e04167801f0d321aac40487b314862fa40858545167120a692f80e9126a018400f8a8d0d321aac4098781059f34341468911151503a692f927d003e1a6435588130f022e0c0748f97051a24fc1a840e981d249f45c1801f0d321aac40987810d520bf4ac188290232047c1468351064648cc0ea8ccb1db503a65c1899924be49f434c94a31726594c07482ab064a32ec1674b93a4be3e5a414c6a905fa560c084899924be007c34c86ab10121ecc3698cb71052335a5c1d25f00c234324ccd27d003e1a6435588070ebe20243ee86a905fa266435482fd003e048c56b93471fea4262546c9a30d520bf45f98b830266437c784806b2bf2375a49ac1cb003e24d45c989fa93333eb4091966b237207acac182c5266e26648a0821b2b8627ca49ac6a905fa007c95a929b003e49f434c86ab10121f7454686a9003e018495a927d05fa497c49a95ad159f4ca41cd83ab03ca213a49ac6c31e9e24d4a488c81091a33aa49ac6990d5620443ea8ca9126a33a49c58317159e2eea95ac2fd0ab2048c56b9347231642666eb8f09028e3b1a546d33715193cde2ad80a31bbf07acad39329110207947624bd9a1be01ac57cd3471bad29d630d8755109307a4157958315f25042030c06103da186c53a884903952be60f7899095630e946f6484980c21aa404d80610c3653b435482fd15ae007c28f90188c77463c31d8e968e8705a40d4909880c31a6435482fd003e497c35588130f02018495a8af90e86301479b8ab08e87285c00f86990d5620243a182af2b063d84859804d0212055c76d923306464c2450b8a431582377c4248bd8a56b1d6457c5207863e4c2257cc0610395285687c81db24651d6637285492681018600f86990d52497c35588090ed20bf493e8a1523722a34a3c80e50d86007ca768f610c0a2224074875900c2150c56c4a8d803e1a6435588130f0220243b49479151a481c57c8ab1a2a62ac250ad25f003e1aa493e87d1142a0bf41a2893f1fe1)) (q (ReplayFast.packedGroup 6 0x21ce47182af2b0624cc4b445db85f60cec2ed88eb0d060b1487c9347099621cc94645db86760bec2ed9583268e130426584cd12de224448f909d252e14c219dc2fb055a1a8c19d833d085a31722edd103216e1f441ef85db141124ce34385910b261f662b582c48bb71f640998ef51e020f242ed47d996462dcc72e8aa88bb72efc585440faa1e176c3ec8521081e30d452c8c53185626e4085860712660bd44fc8b3502660b0c7504933985626e452c810b186a127c2908ec30832261c07b89cb276e2e2a20cc9b9186a42dca7a8b34881f176c3ec8521083224d417a8933141633244fc8ce5081e04cc4cc49f9837a050a4ccd0d1225a3a840858a9a881f007420749338a4217d45068ff5126524d620c85db0fb2148449a4977abbe261c35280f8881f17d420749338bea24cc7938999026625da4ccca2f13322dba207ca2f081e2d024bbca7b13323352499c97713ca27e42a28932941b14844eb8c9f23be2d4249ac5f5203110662ed87d90a42281c54b8ce1198a042c71d87bb0e6a24d417a8418926b33145038a9702163b0c896893488332dec09984188fb30bec17c87d9141a3c6431b9135203e4d1c9928dd9041e3e22506c7d905f60be485b8f19212a23ac31b8683058a4d1c026812700560f744ae83bd003a0c524aec95d141a18ac66d8a0102662dd2506cf091dfe0fa4780440f80d6103a4ccc545021626623eccc55198e1f6453c89e30a8a042c0358a0d19a617bc4cc4a0d85f607a40f6884915e608bc5d381c504321c646d54999871e4ecc98047d99532331c5128a088bb7308450682f505f628dc4cc8a4f1482176c50587d9153526666108c3514b230ac4dc8b351c76042c9e445db93de2a144cc8e3b0216176a527ce1b13ae32ac64f8b5109225282520c9e5199a1f6453d4a379842314c5038a9719c23314512c06b02164f2c71d4a0d941a315c5128a0d0a3a3084807849119f528a631286ec944b3484506c51d212926664f7813316c917562ea901e8fa3033c89744a39816128c4cc4777858a0134844474f875a07bcadd86db05861d3a251cd1f05f6128c273909489470bec25190eb216e3c14502877716f1128e68e8a9505f63c6428d8519094607b447588490d021a0c8558e7d058a07bc90b8127005635b2251ccc30dc60bec25187d106d603ac0e481a5261a28a466f849f13962f0a3e8ccc30fa20be41918d13144a2834514c10b1409289617d82f9055e560c50a804d024e03dc8618a1ba29222ca506ca1b1a1228345e14a1b96ae2c8424f89ca941b56e43b08f7093971514362831b249d26b61f58f549333302c4cc8d1f09ce1e5a4d0ce7718352666605840d1a3d103e2a2848b081d259e62785f51a35103668e82fb212a314417c82fb0dc6259c78c86bb0d060b14265840d0dba09449a38931a64a22ca206c2fb081a1b8c35d868312ce0b1426684cb0dba24c40928f19268e07c401683dd131f554c85c49318c424d1c498896fa02637442018ff692db04cc775496989821a2a4b3c40d28e11f66248806b021656843ec8154926312442458c74881b0bec20690948f2f0bec84a440d8a2e0be42068b77140633045488cdd189a49042a2849f026612dc2edc7bb0e6a10660358150881b0bec28b82f9216e1e5c2068c61169a30a420c848b1e05103617d84870f2e145c5328931081a1b8c35d86830cfe0b140f78127216a16a436d857b19b1103667e8c7b19a230fc8f085db09160e2c20649318b2e4fbc1dd85e91ff91e5e28b85530f2e188489c47978dc60bec35d8683235e4e822e8c5d10b0a5312207c38b0216103c3cb84bc925f335c27d89fa925b29242a28bee81d3129407483770a6d23ee94f8da51fe5222e9348e23110520a6afb84548fa3321429e854515011d3e0f480108e872a242a1853d18e918ee043808325dd143e7838743005d13b68228dd4852714fc5c742698766220a10ac6c317ad084e8c7893683ef58840f28a1a83eb4d7449b41b784d20b12074c4a52ace37d2030c0e9140a018427d8cdf01d306dc4c981b700c2141c5a98061036e03a428784fb09ce13b459840e981d201840db801f1656143c27d84e7144a2cc40fa85470eca2cea0fac31f131e182436189ca81d3018428380e916a606de0db821300c20a4c10a874f10521a6400f86ad101218ec273868d0fa207d4b2f8b0903ed20a610a829300c2139c4d084ed13391d3e41482148c770c7c18e8966842b0a4c10a40e980c2139c35480e88527018410984fb0a1e0a4c31d801f0e9e1a6435688130f022024354868d11162b3418e931f149e597c2428c151ec230ca445c06105261f4627384ec8e9f139c27685088c770a4c030850f09f6139c5e684ed875a49e2149c2930d52018427380e90d32007c27686ad10261e0440484fb042625a4a6a868d15e229dcb2f848518d63d8466942938d52018427380e90a1a13ec10986c300c2139c577850912d21834149927889db018428784fb04261a64273801f0d521a34356880901d229045e6435192da13b44b7421383da084c10ad4d513f5084e0f6806109f6535466b41f7937e13dc4d441f592de13dc4b541b798460182096c609135903a62ac8123260901860308b7900c2281400f86990d56204c3c08061025a06dc83180e903ea0c940fb9153156507de030801f0d321aac4098781025a) (q (ReplayFast.packedGroup 6 0x130e020833b24f11066a7c83f28677148c147c6a900820d3c19d84a2838b010414781c52512094475587fd11650a3e0e281eb03ca010420c808908b60ddc93c8523051e0be412889308923451c31b895d20ad10660208e7d247d0a3e29188eb251a1a0c97941c580821064044909d051e1ba424882970c3e394433181c51c1235a2248c1eb03ca022422d802b06ee249c37492891fa20944755840f28e609fc527428f883201042488297051d124602081e503d6022422d837724f2130c75581a90db6261a22dcded0fb10a3e1478089126642749c685c50b921a9489e44199e66116c2df84190dae01040f581ed0c4a58040f28013124e3f4420788b28913122424889c48833010494481eb03ca010426184192bbe560c16281e1043609540419140883314240f581e503da0b044398c5b077e1a941ba83f321be451c20c4873899e0e84447856a8b7f116c0f581e503da010443986db0496189475581a9130e21fc08e82c10b7e4a1ca8f8681094e249c4e590a5018218f42e245bf80821b6c43f8517188216fa43fc87f09ad16fe08e84c1058216fc467c96f26e116fe51786a51fa2233c2df800f257223524c3c1eb03ca072405a8933254a249c16084d10d162586350852290e70104944845b03d6079402084c313a621cc04189270df23eaa439c9d3058204740f581e504aa021c49388fb03b622ca284c6e32cd1130e02085230dc61a841b58a7f215606a44b0825510e609da22dc1e503da010414b8251051e44ac78c92890a46142422d95df058a080434186872a8e086a22dc25103d607b426782c108b6316c1df86a506ea130a284c0411e32148c620912b130e39dc60f8a8d09e3142427849d390fe13524c3c55708b916c67c1814b1dd516be86f89b88b5b16b42d785b1201116b67be85ad1f1125ce8098ffd087e3a024b5cf7d07e23e024b3c96b1c1d237646e918491ef410481e84091be1221602795fc8157013c1e04041a68e02ac4b389730f2e010417a83630cc256149a8942909870fcc9b842b183aa4dba020c96712e61e5c05580410db6186c9d082b1055a07c49b8801911ee0fca020ca6312ce25cc3cb850301561b9c333865d06ba261c0f784c305d222144e983f3166a010480c49d3a8524b0c1ba9408930f4e8415882ad03e24dc400c942907e525ce05585210a3a0bec475857d0d0650b49d049679e6602aa47bc3d9130e42aa434c8f7041621a247bceb3028e3bba206c24906250ef61fe8f8081574d1c0558c31081a0d3c3cb89671a82350c707901905ea0b0c2518ee1077a280c4b989b513c2274c2a2869711ee3e2c95089f503da260a4bbc3211529259e00f896692d70ef4770440d8156139c206852090c7533c1e0440fa27a43e41b540aba68e02aa1dec147215d02ae54281e9081e1aa4281801f0a42383c0f781ed12d616942d3897714ee27e400e8f2710c656cc1de80ab209e3b841ba8e91028e41441f9843b135129dea4086a90a06148400f8aa11f7e2a2453b4aa194fe08aa544c3f3213a413c2fd83752852415a4bbc40f0d521484281801f05ea25dc31b94f920ae0fcc4ae496b950a07b40f7840f0d52140c00f85211c1e1b0c5449481154227e400e8f2715b602ac7488a8d11ca406491a82c31dc2051c0be896a9543103c54281ef151252040f686a90a06007c2908a8d14ed2a2620786a90a42140c00f95df055a049c01580fb28a62a2254bc02b0032049a542c40f0d52140c290801f150a57cc0288a8d21bd2a1620786a90a06148400f8a8505ea437c546962707812a36707904107fa4142542ca85081d2a2631b83dd20ae412c4ae4a858d52140c2908a81803e406253bc01f14ed0cc66da8da11b020cc46f14a7f8176032c0e44a7b91c60abc85e4a7795a21a3476b86aa94eb033c139944e94c742dc1568776949f16442e4938d070d290612192c0946f07c4150802d017a4864a274a2f855a1a94175833d055a1a9462e4a0d8392032c15049cb8702429489f48cf855a233c1c090a48b9700d401980b2801f003c2e540db85ea238c06d45db8d0a1a0499844f9881e0cec27c85510bb64d1c17a89cb141a172c512c2c309ae4d2c340868507ba0f64a1580cf268928360028c4103d207bc65149cb8aa24d1c37486dd13960dd4a1483630b4e31046908e05140f41cc70949cb8dd2154436e85a70aa24d1c37486dd00a2281c83481e52c023b144e54a078dd2189c96489cb87e626662bd923e930f11f492d45dba68e13e437489350bb625be4b7898708120fec6e649879bae0ff47fe45dba9f20dd41ec9429019e11f4a3a84cd058a436c2e9450b899a06de1d081b689f3176c278c4f90a1613c44f244f993de13e46664969a02a402c2fd8fb28bb7148c4b482f5268e176c2fa8e051c1d25a629193471c0a374a2edca0719c22dec0998ff521a10cee48f85db0675257689a8c548677247c17d8f190c6e315489a8c370dc60bec19d836b215639f407583df203a072480481a709c23c2a19dc33b05f642dc78590ab1cfa40741ef84e12011247e28b87968bb70bec84a82fb0bb63c6437182fb123e0dac85580eb07be1c6449ad5531bae404c1f89006923f18dc17d833b216e247cac19347099a257485583de923f0cec87d45db923e176c671491f8dc60bec1b58e7d01d60724448c1a51be9176e17d8f190bb5) (ReplayFast.packedGroup 6 0x26b206dc02b078101069a38041038601040db82fb01b6147414d966a836f010414780db8f2e010419d82cd0ab6036c0db83a311fe3a5a0dbc04106760b3406d81b7038613c402881c50782009c015837908323f444c6441981b642dc25184191ac9128e19d805100820b3406d81b707820dd40e283f30b5d106619d8041059a036c0db805107820ddc1bc81851ea106de7d68123036d036e02081c30586036c17a8041059a0cec0e284a308320d9c418441989e20144620886312ce10642d744a38ab60d9c842441980a2156c1d084d31bf21a0434281d308310b3619d80410922294485a945520a6169c92b82cd2bbe01040c881850a6d0b3625180410676124452881c500a2140c2d395132c8242d409f82cc8947010419d849114a2071402885030b4e544cb2081ed216a0bd416184a3027e142a248c3590776004c8e1812325ba134a19dc33b0082438428182f50662124462b433b867601048708503038a16fc0e181ed216e0d9474b918f06620b3654082cd137116fe19d804103da07bc0f485bf0ab646d22dfc04106760b0c0f690e10a060cc40e281c309463fd4285c87f003e0b3661a8b35059a3c8a251c9a9136e26e44d7938312f50cee02090e106761ba427e8331038a4c6417a8aae8923005c80c433b8082070c020833b21c2140c2ad9085038a310454693711082124219dc041038601048708503038a0cc446590df002e0bd480c433191ee0cc41fd83fd1c1d0cc6703840320a10b366298c1d091a30e20e2c0410dce0cec16682fb038a186c167926d0d8107160e2804106760b34198835905f63eb4285927529a10cee3cb833a86b315642ad83ba8677071437380410676026c1ac81230b7e134a1acc0410136071437391e307750cee0e280410ab2156c04d83ba838b071402082cd05f659ac198c1c30a390b36020828f8386148a0e2c0410f2e026c0e28f33051e0b34afa9351145e0f72166c0410f2e071404d88ce851f01040e287972cd6140c799809b20964dc43cb85032bea28bc14741c5808207143cb809b0dce0d3c17a82c32cc6140c9a0910126a204fc9b8904b151a0f741ec88f7059a16ac05e947908060d646ff92bf066107162a78041a68e010425186e706761f642648887038a0bec3ec85230676128c79994d111ab0d8c9ac47d9838a0b0c93480408677128c37381c505f60bd402082c30676154426b84a7110e1f649b8433b838a0bec19d80408fb30d8c16645bf894e014427cd47f077d128e0e282fb05ea128c27c81e926e113e602081c5094600b40f482c303b2074c27c91c30aae16fc2698681083350ac20c45bf8082128c0f484f92386071417d87d90892266429144f9838a0bec25181e918820b0c02084f909b22a342a884f089f301040e282fb05ea13e2251c1c505f60bd42519371008207142df82c30b4e1f64934487f92ce4144439c9b7135212344d744a3808207142df80db09460144161892710e6134c2ab90a907e521ce25185bf00a207140f882bf05f60bd43ec862518b61a9c02081c501b616fc028892709920bec25187d9057e07c431282f52c020efc1ba85230496414c1618873142a527a439c5c92b3615ec988914a894721cc00f84a290e716fc02081c5074a0ee406d856b0b4e249c1d982fb05ea1f6491084f112ce122482847d9838a0bec0208523099244e233fcf2507fa3c72331c547266516fe0e280410a130b0c44144f98a461544512800e89470d3c27c84a2838b4d1c0e244c3835a0ba2244c48913da122c4e0429b91d6425434184cd05890a3e61e9018845f25ac6cb41c5838a0a6c1b2822f00820a3c37484c300a2198ca3f94d089870a3c374829b081e08bc020855109864a1c3408685094e1af4443942b07ba003c9b844c3845e0a3c020829b0a2e25bcb3b9370859b003ca148660853708bc020828f0aa21ba40e2829b28fe221ca68429b808208bc14785510dd2221c020828f045e0714aef90fd059a57cc9a88edb252637da117c1c5008208bc028829b06ca198c0e2829b00820a3c11780510dd2103c90a81f1098e45ec84f86a70b7e22ca14dc22f00820a3c2a8829b0b4e44e214dc041038a0a3c117805109861ba487695f5145e53e431b83f30535130e2a884cd2bbe0b141b28ded0a1644e41d28626845f0104117927886cb238c40c422f8082130c147855110fe130428b81c50dd243f4160840f0a1207a411791390b4654ba117c1c5051e1ba411780410aa214241b2887f024a162c345896f0cfe16f43ec938d04e609fc1b547d9870e116c97088b28cff51cc4d092b912d2380400f8c1c845f08ac11780bb0196033c7a54509a272189c22b909d001e4c62261c041051e154443f84c10a2e071416084c328a614242ead297213a48fa284c637001e257485f901e899f1ff496c836a8987145c9a895f5145e0f7431b800f053725742ea428f851e0104373947f038a0a6c02894d1110e07a41d284cf08b6577cac188188537010414d833b8a4649e214dd095051e3c6437381c5008223ac341867f058a04942668f1f26a207c476d802505360dac58d866085373d9414d8df721564e1a147c33b00820a3c261927900a221cc278898c8987010419d850909e2130c02887d910e707a41d28e9908b51f662848aae89e313c48a3466383d20e9422d45bf83e246740168a75146d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185c379409580c2007ca4086ad10121f7499b8131025a189402082c90aae0e9cab492a502122de4502809519bd0b263568809059204b40988cf7152a330c5b084ff1e66347430795b924ca2f0c1c48336859304c48d7812d8cc6215409682c890ab19b4335869915562d9c5188aa70c2e150437942c98cc6536c42a887f152a33dc1648d1c90ab05bc098466f8c2e2892331c04102621ba433186c30c12211c096866f0d3228c45538b531132264a423c3a72692214cb10852b21fa115a368c60920e1198e020813116262a54a108617064227fc331943f1985198eaf48a04866f238c020862528360cda098c5ed0b2e04c433186d110a9198e2cb88470cc6165c09894d28b3b0e242ce4131803e04c442381ca8f97301c18f8a8e8cc74ffc5124131908e198c4bb81310cda161c3568a050f9634724bbcb67169a33da098c61502621bc434c88a58a1a264a3e5c50d14e918c63e5863090ff25dc58946639e6621fc4ff923b0d2604c4356858710122a543318b1290ff211c9ff8447274a5354553485596861a6483885871919211e42a8b430d32211c646485580c2007c42a86990082185409886ad0b0e20243ee85a107120e444528a25145607940f58cc312aa21fa515c04126762b9c53648a5a676299242aca2b00822d240f281eb114a21fc42a4b498c4e4cd2553ca3106422aaa515cb4913fe520409886ad0b0e20245158663154d273e1c895b0893b12749c544bb872212ea4e1c093248d26f62a38a248717270c4e7838b136124164de890481d3152c07441b383662d42064c4a701912d96b2e927e85731a24860413d857204f25b1c61125f5040e042810296af0c7c9294b5589de3ac2481c545254511d6135847487d30fa448141af91c606ba5a8d16d2bdd031613880c4856f0adc83c4b4d8b0e502a223ccf7088e330a5a5c6150c1e32425a4c2972c5528964ff8a24892f097c24b4b4786322c1a59fce99094a3fca59dcec52bb12ce67e283cc966b03648a644f7966a13ec27b89ba966b53cc4f344b58d1a12d440486ab0cd649ba25ac7b309692cce06790f29663129444192170fb12c8e599926924f20ddc6fb4b21834e0ba213bc33504ed06d60da8df4963714fc9394b1583f232fa588cfeb1fda0fc46e544b5896a1f0a585c4ff297d2c2605d823096072bb418c8ba495e3294c5554a838dca0c9a51ec507150522861b2806090ab28c45a9899310aa141c33688a094472bc45118a3c944b28948a14af186320c6c50f4aef8a9214ca56ed49908392b6608c82ad03ca02dc6ae83832a452b561078f7288db02fcaef846c95a32a1491d4acd904a1652563c6d907092ade2f4933695670d1c2104ab18a8e1bca557c071232e0952473c82511cd293e801839b149d2aa62b18ff8954b0c7cab54a77962a303458a8a7684770a1c11d46718c2619c22cad09f0b292a8e82394589543153c0b58e1c95273eb409192a5075e0e749214a8d85560c64b1e42a780920a9a1edc50d07b517862f0804095132a24631861915d12a26309861115a91d863e187612b852a161678a5113aa0afc9ef46958d2a4e2a540d3b52ba91a5634a9142932f141c4cb4a77850e2b1a53ac8110faa20aa4e2ce9924f227149344a6383de2d1a52bc6871e2d294eb1293d7236523d61c888f4948f07e4ae0445b83d6079422d475383d23f143a94671850e19c24a0c1f902662502439c873148e0c6c5c24a4f8c4a4d748014a1d943a150457e4a4da02e315a47fd50d2375158e47f856294831a3c8bc4a3b9622529c5824873863e0c5c51d4489891221ca51bcf61145d130e261830e945f147c6884a258cda1bca4fcd66f2a691a5634a8699169527d629e8bac93732ecc29e8ba08b7f150c5cc45af8b5e16fa487cc09152626e49298cf49197232c56388cb121d27b630e88bd874e5782115c0cb045622f24f0d29924f606cc187428f81460e6cb064021851e00840a38d2893a731b42a18c9e938b0e742b549a1899a26824e0cde7204e0ff481649b998120c7c54949ad99ca282c0998b7e92f726644bd48f1949a23c45294905935624144d849a1952e02aa4c0ccd928be358a200c12510fd0fae4c0840107d526068108ddb07ea40922d7c5af0c1e26021dcc3b91561100620083e71bb9100e20184092045266618c831d1709261e06793a292f72adc18b8ac692d7259c29e946516c124265c0895d2065223e44789091a1525a65db8bfd064a2d9a4b3ccc726fe330a42bc96710ad16762c2859c92cf10247948dfa9263331c3098aec921f0c7c50e49098c1e185464748ff91fe242465a488991122dc2484c38b071e31fa47fc38d071e319247bd0311faa08347c7465b8cb63fba467c5330a721b6c9ee8d8a91970c8418e8a46911f18443078c7e90ff249c67746f38d1e1bca1f5cde307d640aa424c31917851f66ab685328cff19fc30986110c1e2b6233fc67f1606186463e467f8c2a185c56e433986724c322dfc9850b5f184c30b89f68a1707940f5884e80cb019477e44d39bfa451451d44a38c4a223a20cc8492741102e7708c991c1d0ffe8fb8a568677290491943318642024caaf41c5838a0cc420583ff080a37ba001cfe31ebe3efc8188ee100063a42166c67f1b090a6e4c981f914010a3e484890f1d9d071619881c508020fe470541c59be6101c81f41b787fa) (ReplayFast.packedGroup 6 0xee402082fd003606ecac994f900a2032443181f10a0a07642f183f281930afc02881e501921adc35a821d247903261ac84910192087435991d28a0b01041618051264a564c17e829f2202218c4dd81f1027e1f240ec85e289b32e140ca41bb80820bf49a382bf09b23fd400d83b9058606ec4d08041057e4c9417e85050d6e1ad428e821d133d26862ac92a4933f4c9402081eb03ca4d1c936825304a2257431b88b91342267c4dd49a197020d1460f9029087e40ba4cfc50f261e23da282d347008214144dd87c912835674434c0cb054914169a3804124da09444ae87c9136214144db41bb8772006c16182bf268e4c9402082fd053e44044dd813f0f921ad40dd8ad10a3906ee9928041053e06ec4348b81068a3f744ae86371bd2083c7c94869808254223e4c5f90f9221a40a4814d1aea08346b8486990d23684484c20d1b8523de0108c1e8f93102c0a4814d1b0913660e286b509b1178e35b86b5097e17c2284d59307e51356370906881b7005406d43ff93420fca00dc01b0772010417e83ff077601449f682bf10c62094359906903950ffe02082fd05861f240e5401b8772010417e84d50d6a14249a382bf1f1a003c15f82c300820bf435a86b71fea3e34020801b137614748349347264a01042be8e7b238e4f0c4a0434b861a09c41a5401ba68e4c9414f91011376574c5d08b81068a1e7c45c8fdd0bf20ffc0bc810b0036309a2c6c5f50bc617bc67f44d99f1a003a26ac3b900820bf416184d50dc2072a26ac04105fa4d1c15f81c5078a13640e59069264a1634020889f17020d1461290f5054a13543028326854b03ac152458d808243d41a5824b064d14164ce8f9b136913669a3804122024d4409f83dd133626ec73d90f50b1a18fc1a28b8112ba3b3478a81471bd1135641b88e511ee209c4cf43c589aa136434086d90d710ee602082fd07721b7c0f6804107890ee6282804105fa0ee448486b70d6a20c45429455216a3512484c1ed0772294428294f92b26010417e85a724da51e4610890887731414525804105fa1adc35a83b90a3a07bc15f8b9923f90ee61dc93de949707b4161850529f2564c0209269057e543c2c6890987e60d1431b89088b1b01045d0450580820bf416181ed0a0a27542c686b70d6a14749a3883124da15540f782bf1fea2a8c2d18f8d0be214bc00789bb1496307a2c6c04105fa2d1428282c3268e18dc02081ed053e07144ae934702ee07b40208ff528f20d145c0902f20663b347ec90291bd23c5406f80ef0e41141616181ed00820bf428286b70d6a4d1c15f858d078b4f048f483c48b1b3e3400781e903de2e9c28e895d0c6e01040f6829f264a16341a28b81206a3e4c1068fd88b1b07b45cc93c503d207bc992804113c216e406790bd0b1a10d44a089ba974f152c008450580820bf42828b458dbe49ac78f4505a68e071428243eb868a0faa282c63700820b0c0f681ef03d2141415f895d168a2e8687a85b8968b0d145d04505924e13521f5c3eb168a24ac4a188ad114e0f2408585051db12e865c0950f20652e663109066957f0a3455f4a4b84c200824a0c021165a292c6098c1912823052536c68114d9254604392b912a10956926915904a92e5600b8a7697270a1487248918d460ab486d81e911212e3e3518b5097174424abb830c970b0694ace4b838d461b8435d4b7babee48fa42bc85720990ede30992df29050e8e1d183b71b712de61c48a4096ef345453b829f0c6e2dda44cc6a511312dde8f38fe696df175c68c480785f21a8c4034b6b8d8a2ae25a8c2ad16a2436c0f2889096a30ab48808b4daafa1ff421682ed019605025a4d3971c752c8615690db023e04648ce957c91232244abb8b0ba73e55f2448c2ed05d6395402e452596422b9a13bc4fd0a4a158c76941d584aa075413b43af9cfa2242090c121075e32f2573d527288d2a9e67d853d199129b634286892c6906d60d681b50fb12936a5b84ba91eb1a3c2a188f49457027c22b40c9819237e41da812109b1265e649839119911f662a587d892ef155c22a4913949a34623ecc4a50fb122ae67d853f1925229657f853d15d922669e980f52af9222e043808304a921fe90c960890bf1e7422f42bb844a0aea403c2ad004602fc0958c968f4f07f4abe46f1a95a244a33fc2c900c1111e2ad809f26f50b2600f80950386025416484e729ae1bc2164c2c9008202542238ad70ab2520435588090fba476499b8c8d0c2a12c62528bfe859302540e182c9096207ac0f28041012a1bc456b8fad0ab2048c4938011071252043d386ad10121f7433f8bfe8de30f6c223c2c90d6220243ee9337088d19fe30a8c90896302540e182c9012a12c427394d70b2e19fc22388ab10bd12c604a82c90b2e19fc37886b10b0e20243ee85a10712283c22342c9812a0b2410e836706d24bdc0f281eb010e213c0158cca87b72c2ca2642c9812a070c164880710120254020887f09ce0f6c1d390e087b70254a3c86a9123a217c1ed869905564cbc04a947904b221542588b6090ff0254354887f1103048c445487f8592202404a947910aa21fc44c8881155522663ee9337265e2f0a440c699297a2c4a43fc53d16c2277457f48558fba4cdc66142c98d621ab434c82c88ee34e3444043db87b6265c5cc46638d0a1dc2223c44719190b264528b66825b)) (q (ReplayFast.packedGroup 6 0x2e662f48b1e972733b429e8cb8972317a44dc4b89973a14f45d74b8593f222941199479173e14f45d84b1f998214f46794b1d963a14f458f4b51850e17a442e41d583aa0daa5a2c431016d27d64fa8b9a914b54ec4fc88a503d6028cacc81e513f2332c4524b2d974614f45da4aef9e4254f401745bf96a614f45b34599913a1662149c2930b7e2e42149c53d0525273645889cc95d332cc29e8ce88ee32ba4139877095d3445497b4ae59cf643d4863919f020d2b1e309815b291a41b255fc55902464a92206c2af02d21034ad34abd8d221b52542cd312c6d294631284471995292eac1834706ba22ca515c54b0082048c54981b5056651424eac3352526577c17a910922dd270617b86a31e322d424dbd3932c7526d637285490b010d2e157834a8d0f1a1434381069367146c47f937c936312fc1e049ab8a8215da4d2c07f23c926863228494933f3f14b30499d88763a024c2cd6b160d25d6020806088831b4c22049718c26520a368d413003648a213ec58b0d4250ac9a280cf04fa0f649c2469b986e1a6c61e8c4b188a314462b85850da123de17b801a8d771a84a5886ba91eb0ab4aae46718be619c235dc6df00361aea478c3f10a5123965c98c01050e2b0214ec61b272a0a74a8586608b97005c62b452781de149a294c5cb00d90a7630d9395053a14a421a86dd0dce07b4ac5429d853a186c9ca868528be2b1c467429d8c364e54a85829c91a7372c7bc820f1fe10a7630d93951e3e022432e84350db21b9c06780bd08f203a42999271095a425c14e48c180820bf2431cfdd10c608441078f6e90c736f41068d9890b710e44698371249520f630d86df22d11fc636b8f2a8f3f0c749fb464d803e19fc35285972476048c33f82ad1f5a07944d081eb124e0e24a7184e70d16160c32646b3a8f208b2326d06f0d6118ce00b8a248be3411c76d45e3a8f2561a2edc3a90135164634893d88a1f0eb44ea4505868a0192238c5151c95100e1fd94eb1aa90fee231843910290f161f2916486b31c9c3c684e108e2230415141afa38e2a8a048c091035e25e2115c21f1ab64e0431f41af851a0a144c2417582ea0a341438abc82eb2ba41428bec819313d42778cac813f03fca344091850e0a144d2401b80820bf400d86a105860514048809f0b160afc0ba83590d161b6437087f112ea50d204fc2c300820bf40a2801b013e024435082bf035e014406481f1233a07641ac41af997a0f1434286b702e9027e161804105fa0514048801b0d420afc04f8a1506b2164c2c886850082143c0f5822b0b72033c89f94cb218a172204fc04105fa006c35082bf255e4d1c0a282c3013e147435c81c50db2456c282409f80820d1417e801b0d420afc95793470586051404886e102ea1a141fd809f035e0c9a1fdc13f2aea050a04fc04117021a8437086b924da100c1c78685068a4d1c2ed85e3013e135484e8a2b2381027e0208b8124da0e3c3428345268e05dc35085e309aa470404f857b07f608442f88e6f1fa647cc7e743fb9b7a35e46ee83fb1bc917c61088ebb028e3bda2f1c62703d6094cacc8da48bb73c4c6f38ecb1fae54140a3828d136d100e34286a10dc21ae42aa94b30af614c484e930714b90fee27085e2871f094414f43279382100c6f083fb1bb506be495893f115a01ac2f7838f1be5051602082fd00361a8432686b702ea1a142c58591028a06bc02883bf1bd647020d7c2c300820bf400d864d0d6e05d4342858b2c2a05120bac2bf0d4217c41ac85db268a033c89f4145857e010417e801b0d424abc15f804105fa006c35081451cf644fa0a2c01b00820bf4350864d0d6e0afc0ba85db028a28542e492192b36071a0a2c51d00820964007889f170205140d784d5220215ec3cf8aee835f3094020889f11ca1aca0bac5db0d1616440208175142a172431986350b72187c0d7866682eb14747b0868b0a920c9c1c287592202595c0ba80cd2035003e9a3800e8d6715f491b88268c9b010417e801b0d421ae437083ea8bc72afc4b88bf48a0b0d145c0849113750ee6b02858086b31a2c326942a8377033c8be4145906e26745e78bd3179628fc5e6860f16a9006e02082fd003605141618090828b006c05f80410289006e02082fd0772006c36f82c3037652cc1ac920129a2220a1acc359003601040dd82c3057e245ca4e43598036010417e81bb29660ee41dd82c3057e4d1c28286b50a3a3e342aa863915464d4400781572532165441e852f06b2061c0108b2d18322f2442d8b888a0b006c02082fd037652cc1dc83bb268e07140dd82c3268e4c9400d83b900820bf45c083450a0a30846f18f8f041e40c2282c6df29660eec9a393250082155431c8aa326a220f494c944b06b210d43e482a711ed0fae02081ca837706ec15f801b008239ec87a9469218e03acab241bb8036010417e81bb00820fac28b81ca87d7147436f80411cf643d42be9341279e55220ddc04105fa006c36f83b903760fac7b28ae529a10fae1dd8f61039506ee1618041037658740e541bb8082072c00d83b903761d6488041bb8082006c9a382c307d6227c7b083b90bc64f1409f8b81068a0d640dd879f0a09178e3ac801a86b326c44d985d706b114168128e8511e10fae1f58e7b07bd12460dd953086b320dc4d889ab136623d44d441bb9d3e05340a48d788037) (q (ReplayFast.packedGroup 6 0x5746cb814d1f06064c2ed857f0dba06bc4118f7a835f03ec0c78ead02ba365c0a68f830afe15b40d784031efd06be07d81930dba063c0c3844f035d057603880fa81ff03ec03880fb01fe3ab40c7813da25622ca07fcd9701fe3dec1fe80dd028e3bac9a9802b1f0e04f4afb8d7d1efe3e2421c8d5529d61bea09ecd97028e3bac0d3814326a6057407d80830bb60f5c09e8247957622ca0aec1ad028629b484e91d508fa14e207fc0fb0bb603fc7568147029a3bac7c181a708224d3c0a181ad14da427429c40ff86ea3eac0c790fd08a2114c37681a70b62104426681ed015503ee0ae8f7b04c603fc06684731b2e16c47888e4f01fe069479681ab1f0a3df4239822f04c63bac270826d1efe05747bd8d970b62051c75684cd009e03cc0d48f7904f202fc45280cd00ae036403d8f87048e03ec0bb81910372444c5198db71ec503ee0938a9701f6362a239c15d1ef6176c6d3426d8876463207fc2631dd609e40ae8f7b1c9e16fc07f8f830b6205246cb8ead225a3e1c1f1841304da3de4188c2711b5109b67be84df000a229402b80d900f6067c1368f851e1a3e242d68d890f2211ca136cf7d01b201ec2b782471b363dfc21d907e848f3e242d6864508e903fe0ae8f7b04f2098c77580571c9e03642ed908b1b2e051c756804f018a3de435981c72b3a03fc0bb81910af615fc79686dd1f0a03cc233873f22263dfc7b1837704da091c188822c8d6705747bd827904c63bac8458d97028e3ab4266804f0d6615f40e191fb024e169c12891008d6709e41b482631dd6176c0ae8f7b2116365c0a38ead018a3de40cf80571c9e03640e48177030a4a5479680f30e2a3e1423391131ec609b412386b28e2b036403d85db269e3df423291131ec609b45ac8eaf1f123dfc135912922ad16fe06282e884c709e43d48d970e3a1c541178f7d257a3ab472781ad1e5a05e40d381410046229401c81430bb63e1c00b82631efe16fc7c485ad0b9219146249285188d1ea60d38141002a20c238ec3e30e2a3df495e8ead1c9e06b4796817904f2069c0a08023114a00e40a185db1f0e005c1318f7f0b7e16b42e48d19210e483c5734263887620b42ee82628e2b4af47568e4f035a3cb40bc81a7028203b40ae8f7b0e3a104420987151f051c76909909d1f0a1cfc7bf4715829a365a2dfc27308f6467a19cc4091f0d09e67c385db02ba3dec6d391da84c70364463809682bb176c0ae83e307fa1c646cb415d9c9e10fc1c488b104f2057406285be82bb22946cb8055087e036403d80c51ef20ce411992110e221c243d78815092a15b4321894102ba46240cb87150486098a0aec369046648443838f79114a1c74131826b048e3e2436e92951e1a06247568f8502ba3cb238ecf7901b201ec389819f033614f219cc0c51ef222946cb8055087e036403d85db067205dc8e787070e221e0c3d784950c86251a19cc0c51ef222946cb8055087e036403d85db279e22a43d587a90f5e1e6c19c871d128f0a8412b826d04e61c4c70a8f631f12066c7c28d7311873cb42968f7e8e3b06f406c807b128e1c747c4826b1c2a15a47c2471d9e1a28cc2be89b486734f3c0628f791b2e015403d91892bc6065c38e82630672561a454c815092a15b43218a0c8b7f3de40428087011250f47968f6308ae0c044544279916216fa110c43f0e161eb43ff8221046608d413c8f889163010c41848a588d2119c7c48f0d1f0920c62ed908c8ffb01c472747fb8bb61c623a1c43f2986473a37dc469134116fe2df8d968d9b10dc21d869da75a3dfa2edc0e71b2e03ac2dfd2d11ed9163e3838783084d14f679681ad1dd5111e0a68eac8607236c119823504f309e47b14293a1f223343fe4209888e08244528b6104320a4c14286fa84130c0c4fc88a5046651e414982c704120184a9d89b929662cb2181c9f9114a08cca3c83030526229422382890df608645b044478412230a1edc6df129d0a4e2df82930412229411989f928f2230c5b08303114a0a144fc953b046651e4104829f04320f6c375883129fa22945a88b5e87b71a8c15682f718ee3e92149d4b105250c0e5db853d17490a4e1498017154d0a4ea9d8209114a27e429d8293154e2d7c1ed89dd16c10a4e479861d0136463c2ed8c2f088e163c4cf80b702d654fca8c4209aa760c0c14982090d4a27e4452823305ea2c82181c3030525082610482c905262d7c181d39300810a4e181829304121aa468a8b5f059218be17a8a2e860747644fc42938a76237ca7e853b11be25ac10488a50be625c43fd880b0d62568c4f54209954e0a4c452853b06060bec78c8c5f0c5e237c6548743050e0822317c2fb1e32317c4fc88a504662a840dc81410d921b3431789c10b0a4cb453093250fb60aac34e81f90dde22c44b68543093e31a24b6c8b1139a25b464a48b18a7a14fc458896d18b10c0e29d928d0c420bec4e082930a7627e494686212966229478c8303163e2e6c5358b9317320a1c976430393f23c64992853b251a188485b94b3114a1b3c369821913ea2ba45a78587055618dc4b58f0b26ce0c0a4fac8a516a214ec946862116bd0a4e4fc88a5046614ec5ce928d052651e4a59862113722e144fa82fb13822e4478c8b1d266e1f6c3f391b317110a4e4fc88a5046651e41494b9d914a08cc4fc947916592e6e673853d1961) (ReplayFast.packedGroup 6 0x3ec2ed83e3082201b47c386fd0e0a001439387af00ea03fc230846901a23e2413988b281ff00142ed84991a9e19147b68dad1f1101d67c180071d5a06ac7c293e9034e3baa019c0331ef615b47c085db0af63e1423380751b06365a03ac0fb2b6a01d43828f7f0f5e348c40a40f39c2e22ca03ad5b50e9a0fea023cd972b6a1bfc882811280673dec7c180071d5a12cc07d8f87215a007c4eb40079f02100c6cb8007008e3df40198f7b079611a49048f88800f00cc003837124f22562023c0331ef6001c7c180750ada03ec1f38047095e4af477584df2c221f043c6872706b2573c81b88c31f09011e1b880f31c9e011c08a85db000e3e0c0198f7b07ce0f1c26f8c371036106a079cf81000e3e0c0198f7b07ce0dc403a856d0bb6119407980d90796124c6cb87ad0fbe1e44ae88eea80673e040198f7d000e3e0c1b880fb0bb60fb407f87ad0e0204f47bf82211c9e4fc40d7422188963ea207fc0331efa03fc11080071f060fb423280750ada100c6cb80dd092610dc21095aa84430dc454b413d800e3e0c1f6879106de573a07fc4af1efa001c7c183ed08ca01d42b680fb06de30dc2889087075a1f047c3878d01fe0f3a019c13d0066365a09ecf81027a393c36680fb000e3e0c20393f10e0a1ebc06a80750ada124c23484631f123dfc0448303114a3db209ec371027a00ce02785db1425001e03a8007088e00cc1108f7b009e13341ba905b2b56154c310932084433e0413c80338672176c03a83711036365c2238e4f00660354003856d01f60f8c208806d1f023e1c7bd87050e0203cc3d782210df6126c7b68f890c86544219cc4471c9e001c2ed881b1b2e03ec1198f8106720f8c20888db087e3dea19cc3391efe427400343399f0208cc2ed80751036365c2238e4f006615b419c8b34888f01d42ed83711f52154ca0e857f238d001e2ed80751036365c2b68f7d088e3e04117846501ba0f2c7bd84cd08a210dc24980070f5911461e58f7b01ba0dc403a856d01f6176c77395ab1c9e0ddc9f88f7f0e0a10ec6bf44479efa3e0403a851506e22a5c1f185db1036365c2b6846501ba0f2c7bd804f1f0e001c3d684930932353c21b86430c8a3db41e18f8904e64c6a1e5c37100ea15b407d80f32b6a1d3440a437186e2063c7274371868e05dc0c28f2d088e365c7c083711f0d0cbe0cc80fb0e4e1cdc38991172556095c19782c705fe0d0c7bc4371833203ec20493f10dfa1cdcb094137a7e203548f8411b9b2e03ec9f888b32256393a03ac075026e2acc08d413786e23e1423e9524801b1e3439383cb001a04da1b8c371088f4af477544178be63e1a1b8c0751f0613747c0856f01f6276a098d12b1ed9001e7c383c71b2e03ec2ed87910e024fc40368e4f000e22cc40288230b5a09cc70140f38bb610dc21f8fa91c9d01d67c0811b07c601d407d85db01e63dec02784170822365c7be8131234e049c8448f8501da3bac2708703054504c67c380051f02365c06e80fb02ee063c727803327e21bfc384809722ae10dc7bf83771d2e1992079c0f3068e365a079c0fb0bb6015406e95b50dfa1c9c39b8131234e07247c28197034e06940d484671dd63cb47bc80f3222e0576410832f02c104c607d8177031e47cc727411b823601d46108f82823701d428e4115a1123baa03ac0fb1f0204547c1811b00ea26bc0988f7d02ba0dd47c081151f06046c2b791d11f09057608a927880eb176c1fc84071ef6365c0278074826304547c18f8107da046c1b78c3682373e1c08a8f831f0203ec0ae9279075a0dc4209844702360f5c098856f2a4a3e12098c9e913de005c326813082373e1c7c180fb237623fc08d80cd1f0a017426e8eea888f424c47f8b7a86e33e1c08a8f831f0203ec7be836f137e276c24689e3103a007c4f2436f89b6137c7c291671dd505763b281159f0212bc2ed84cd09823dec0ae8437022a06be40d8d96822b06bc07d80dd006e56d437f87050f0e1ebc08a83931efa0db41b88f7f1f0e0224afb86fb1f1248242de903884f306bc136c0fb137506be2ed83e507fa3df43d08d9682bb13347bd8f81095e03ec0ae83e304da3df41b782790806365c01b81af2b69100e2ed881a84f313347bd843f1f56393a136c519099a3dec7c3826d08721a72136c0fb003e271a0aec4cd1ef63e0425780fb0bb605747be87a1213a365c7bf83fd006e06f6ada843906e206ba0aec4cd1ef6132c7c083e502b906be99586fe82bb03ec2ed89a90a46122421f8e4f008e49d4054411b93be03fe08d89e481f73e0407d80ff00e2365a07fc0ff02ba03ec2ed81af039215f42a98f831f52111a0d7c0ff02ba03ec0d481a7037a3bac0e58147234a47fc75640ff8bb6057407f81bd035e071a0dec0fb00e2069c77580fb1b2e16c40a3857f1d5a3eac83490fc835f03fc0ae80fb0bb606f40d78d9704da43f49f18ead002a051c0a08eea84db03ec07f86e9238d06be7cc8a29224d03fe07d807101fe3df42ed815d0392069c77581ab1f0a13840d28f2d00fa06a47bc81972156072c53f846500b603ec6cb822f01ba051c7568fab21fa47fc21b8e511eda35bc12e8f890e2e18fc3c88db282bb03ec2ed818f03263ab40ae8d97028e05347758f83034e06bc0e682630366050c536852509ae147a131c26323f622ca131c5db104506be07d818f1d5a)))) (q (q (ReplayFast.packedGroup 6 0xfc23e8f851162365c7c080dd1f1211842d5800700aa00cc7bf808101f63bac0d08075008e3db4324825f08ea11647bc82c72b061f4203ac8b11b2e03747c480331efe02047b1889b04ca18c49894047807e11f47c28eeb034222c46cb80dd1f120334067805500663dfc04080071d5a03ec02386fd0e021c9c39b8d890a4e3de4163835d06160d0c6c68f2c808f00fc23e8f851dd606844588d9701ba16ac0038ead006a01540198f7f010203ec2ed9561008e3de413584750c86122ca1b9415046636fc7274047819a033c1ae91f911c2091412a93d5130d00fe01f8007223e4d4a01fcf7d0bb63bac023803f09c2137c7c28f83234e05dc03880771c9d00fe0198f7f1efa3bac01f80752b9e0f8c3fd804680eb001c75680ef00663dfc1b9846b01f6176c3c787930f361cb42148139054640dcb2382c71f0a3cb47bc8085129a0c2c44d40479b2e00fc11780071d5a00d40198f7f1efa03ec7c080dd00da1bf43c190a6807f3bac01f8f80801b0fd426f806d001a1bf201fc43700663dfc2ed843b0872393c7bd804b21ce078c130817703263cb402380df007d011e0cc80071d5a03bc02387290e72057a023c199000e3ab407780331efe3df4235805b010203ec4ca82a309be3e147c181ab2116365c117803500da098c19786fc807f093c7b6403d800a176c32786451eda52e47c44033807a3dec04480fb0bb63e040238d9700aa0374ada86fd0e6e09cc0198f7d08ee57dc7c3803f1dd601d40688eaf218e065c0d48f851e5a43dc7bc846702b901d62ed80fb01123e0402380331efa11dcafb803f1dd600f47bd8d972b6a1c040658f811b2e037402a85db048e3de40cf88b3114a35446b08f62807f069c0a180f3233d00ce07d803d1ef6011c6cb95b50e0a1ebc37e878d0e02037402a803f1c9e00cc6c880751dd64d4c0d681a7002a3cb403e80a7033a3e1423c92d4814f119401e8f7b0112176c38b825701a211ec7c489a50c5a097c7b183c51eda10dc967407588ca09cc07d803d1ef6011c6cb95b50dfa1c9c38080dd00aa176c1518f850a5a3abc796825700fa066438b40478ffa00fe0038ead021e00cc0d68eeb0a5a3e140d080071d5a03bc02b807b007a3dec07d85db1f0201dc06c8177007e119c7be8477213a431c1f1841504ae43fc08d403f87ca119415184e10e5e1e548eb403d8066001c75680fb027a393c0d78f7d1f0201dc06c81791e5a422c6cb822f0a521bf40d68eeb06b20882019c00701aa393c07f803f00ea00cc7bd844b082604da019c03302ee03fc0638f2d007a3e140038ead01e203547278f8301f646f4023871e806701d406a8e4f01fe00fc01e8f851f06001c75680fb0bb6029c22590431f023dec1fc856f0966044c28884dd006642447754113800e3ab43e080478e4e4fa4023407581aa393c07f803f007a3e147c180071d5a176c7be84db00ea029c21b844b1f023dec3ba964b2b9901d601e8f851f063df40038ead018e3cb407880d51c9e03ec0bb8075027a3dea07fc03d1f0a03fc7c04047a3223baa01ec11301aa393c01e80a3089e11342ed81ab0dd900f60038ead1f060354727811308963dec259803d1f020fe421b80c71e5a03c407d85db008e02940bb91bd0e4a1e2c1cc85972429011e0038ead1f0603ec01f804682270354727804902263dec29580071d5a031c79680f101aa393c7c180fb0bb6029c0bb91bd0e3e1cdc0c99193070a057c0cc819b1dd63de4170813e8227035409e8e4e818f088406a8e4f030e031c06a8e4f1f0203fc7c1856f0aba001c7568f99089611347bd9043096629a42c086e104f629c420b8a6e818f03547278f8101fe00fc7c1856f08ce02240038ead01f6176c0bb8f99086e112c7bd803d09660fe408984930f5a1e4439587890f324c2c9f483930732144c7be8eeb06da025423b921f018e36e48fa41139f020354727817701be04c207fcd9701ba03fa06ac0071d5a0354087cf2d02f201da06ac10f01aa0882087c11308ee3e0c0038ead1f0201dc0bb81791e5a043c775822101b2119c26e811482273df47c180071d5a03ec7c0807702ee05e4796810f1dd614b47c2856f022508862968f84822711940d08112821f14b484d90910a92496a06acd9701aa03fe6cb8f831f02101c0038ead01f600d403686fd0e4e4fa477581a70e0a1ebc3e3856f08ce03fc7be84db0ac103fe07f8f8680ef001c75682211f02001c756803901f609e47c18077021e45246cb916127e104de1bb880c821f0fb46d78f7c80ef09e47c1810f1f0203640038ead007203ec2ed8f7f0876025c3858723022204dc6cb830307c601da181c10f01f6001c75680391f023e0c7bf843b026e365c06c80970e221ebc23185db092613a4b248d2b1ef904de203813684f33e0406c80071d5a00e407d82791b2e0c0c7bf911d22ad0c0e13c8d97021e3e0406c80071d5a00e404580fb035e3df48b088f084f3422c087cf811ef6473c385872301f6001c7568039021e09ce0038ead044303bc078853c835f104484e413d8bb6112c773808906ee142c0f1411580f6001c75680fb0bb603bc0d0911b04ae431a089c0ef09c215941514075a61651f48de40338bb600cc695803306ea15b47c080071d5a03ec6cb803501ba01d41ec80cd08c23e1c20488c901fd01d67c08d9701ba001c75680350ada) (ReplayFast.packedGroup 6 0xb9e15690db1886116a170c51911ed0b3e36283172ab50af618f917f12210a8e18b890a853313d42b842939f5a2afa13fce7301be035c6ac413d827a061c73d4003810a021c041812b2b3e000a13ec615139d09ee00b86ac83f70a340fd404b8c0e17740254279862e1d82139c51729ad09ae8a4826a81ab0bdc5c740c7a812031c06a415f8dc2057a09ec1a5027909b634c867084d753a44d9426581b2455a131c379136109862a184ba84bf52ac2f042578ab22a4a0fac31d03e909562c9946a849307b445042479d320822117c54b1661089e015898080c7141c0314221907e2cea0fdc6112b5d05fe18f817e83eb184c91c41e783de1d4a0f1c5b11b2d0596471816483b30c7c51e41d78a3601020eac2f729d2006a0d7c8f7059d035630d81af281209f41d280d4837b123458d41afa31e09f20d3c6c3274d050e1af8142833b0e7c97e419b8c26207a0cbc3a7108e43f43f84161859a051c76f83fd1da9049e77d8dc7028e3afa055c0ab02da0abca6e811f0246238c02082c321660794492850b1e42065c149819a81570134157804101562e84af380ab00520b0c8968193055e238c7e88127005a2e2c4594127815600a409388e32bce3f442ea82c3225a24dc49a869a815708ccaf3912d03260abc47182ff058607b40f28c411bae069c87182231d0206742b5802f015626443bb80ed1e923c240cc81610e761c344b987fe833b44b40c988e300560674a1c82031165069e16182af11c648cc18980f7005e0a4c459419d855e01048cc81931165066e0c982af00824f4c28185211f92263480c81ed1729065e0cb82af0366130a0cbc2e305ce24020c9c2af0082420c14f8193048607b4189834b1882560c02688e303ca03dc0b6943912b218dc2ea901f126a25720c9c041037621a415788e3118203acadf8c7082f31e74ac9845e81730c8405c41718d460ab4957415f8dc625a20aec0d90e8504f60c391dc827304740928752826f161c5204131a9560b2208dc51905fa2b5a08ac6e50c3604548b186670afa07b48fd90ca822b186c37289b50af2199c519865c8173151c30c8800814b4aa46e5409d819a02e406581ab218e362a044c09d01122364a3c854d022a046c37382af2992029405d85b8823702742a6811a822b02742a6811502370124a644115855e027404488d91c32046c04488d90a9a1b944799479013a38640148431005e045409b82af0832076491890a10619045604e808911b21b942a688f30dce18742528883005204c408a82b527f63f444bb842f086240ec2b58137299245743304131811223642a686e511e60274014861d03e9045646c86e5013a129436f86e700c2518437c888302120224a3c84eb055e4fec85981f10b72427c0ab80bb014a04c44f6811512c230f2098cd070d1e243a08ac06128f2232c687811517f64e9208ac06111960abc9fd8edb274a4cdc1868a1d0fca0c8c437409d81122364372854d11e61b9c04e84a507660e841da83a71aee00a408a8fd123323b6c2dc9233019e09fca2741158a9a236437288f3013a0ed41d083b3074e35dc36f85d5022a48fc217903b0cc221e434d852307e5045604e88d90dca0ed408a8130826f089ca014131811251e42a6861d10b20774098402980520af208dc52f216504562a688f30229027646c86e50c3a022408d809c826318749e681fa823751e42a688f30b6e014405281fb022b10bc218852d241635dc187409d91b21b7c08a91830dca082404494790dce027400f88cb09d6518440187e128c213ac8c18209071201449a88edb1f3a0c8c08d8b050f3e300a08dd2b11a3d027646c86e507120224a3c86e70dbe01449a88edb1f3a0c8c8c18209013a04c408d897d0d6220243ee8137142e4c245604137a66e2c4a098c9ff2801046e09882090f3e046c5f293b120c6596c50b4131a29e472c30686170dee334208dd1430f3e4ec204ec8cb09d628eca30879f013904562a693af11b21b944798212813b30246018bfb294d0226a1d86e5026202242a688f3023602740b88115026e0a642cf9232826f022408d824f2a860452098c0890492046a05bc1d726a90226044943b0dce1b940e54089822a10c4296808924c2075c05b41158a9a20fc08a854d0a6212ac41f811b01424ebc921411b8c3a07ea08ac54d275e10c49284113968612345be411183ee0794200410f82ae0c8c8d140ff83f2001a07dd58b221a3542079cd47069503c627c93ec81df4c9400340d5a5fa4b8c02891c4818f104497140a78c2a1bca03bc2f52bbe063c0ea4075835256a2036c01f2199012e315828d0fed011e94c96050f9e14ca01fc19b1ac1002e7f9800a807b2c545a940359b4224247074033a64a218a003c5db01f6001c75680331efe00fc4588d97006a011c1f180771ef60dd47c08f8701ba001403686ff220a00f421b843b1c9e078c87381770326012c1308f2d01e2044425783c303ce2bba01ec0fb1162365c02383e3000e3ab401a8f8101ba01b438287af00663dfc2318f8700ea3e0c24984950ade3e140d5803c80ef01d47c1804707c6001c75688b11b2e00d40198f7f01f612cc0de8f8080eb011c4588d97007e00cc7bf80fb08223e047bd95b50dfa1e0c6aa40479162365c0238f7b077a09b2023c03f06ea0f6423e942929f200cc1398047035a3fd45368538808f)) (q (ReplayFast.packedGroup 6 0x254c47789070d86182c55e400d8002219417f8963000202b400689290a2e1354591400d815a24a4483891b001a1dac3da8e3b109900364b186e1001a01f445a94af114502b6006831712c601f403d807f0a8248b4aed87450e821d1c3da91310efe0c2433d80ad120e228c44686df1216256a056c963000201e445181ed05ee0b9c06a400d87f22312004d26703d608947908e4c8003258c1fc8001001251e405682f7015a003403e808100f639e407d8f46815b22dc004800d118a0d1403e808100f601fc18b887d11460c941828f4d1d061db40c6875b0fde07d44ad86df110e24ec9138952801b0024006807b00fe289c462887d22a21de43ab81f50562256a006c00d0a5a01f403f88c5116e02b41a288a3064a3cea056c07d00fe0bdc79c400d8012003403e807f144e231445b8767060d0036056800d01c2038c05840e18316038207dc18b28f5038e03d807f05ee397a070d47b0163231445b8325114502b60049586801b00242f1807d00fe3d0c494807d00fe4f6c0048f3f0ade3d04071800d2a5a113c05480192a6d003603e807f0d6e3ce2004c009001a087c03c816d1c8e01f403f807b1c7e0894056952526ad02b65a291b0801b002403c80ad01624874252800d248a05ac92140b183da020403f8209118a22dc49d8953062e4d92056c54f24ea02b449440af8586142a006cdf503561f62004c0090c3e5472004c0091252256c051800d091a23ba006c07d010201fc7ab8f3f048a4d8c7a28f5d0c8e3d6a004c0090dbe24a40b680a311de003445f88af014601f403f86c5062e256c477853f245e18443d187a52262200c3348308815b23bc4ad800d92a6020403d84430f461fa4898861100fa01fc30088b7118a19e4a954009831a471a000c6e10aaa00048e386e1043a01ec03f800927b658b49d68e630a5a39a40d68e3309c2246a004c24b24d900061fc800900021b8447b8fa680130fe4000855529d20034004946f015a061c040807b00fe07046d38e651aae442407d8e57041639c2056c51b0dc214b42c0400987f253a400682731292146c1f1800128f649b42aa856d02ee01ec03f8009032a02cc94c80ad015e399c4868d4d275a396474985b31d1102be03d807f015e398471b890d0292394c0fc882e815f12cc48340ad810201ec7438e8d1c72052408b40098a3605dc056800900fa01fc0708187015e09347528f411e7a1c846c340af815a002403e80810161003628d94e9000249b42aa8177015a002403e808126fa10ac0e0800d015e061c227807101633d646c78ea70e423d4a057c1950a5a115a006c61d0c6e020403d844908a6369c7468e8b1d1e02cc6ab8e710c9205345044001a4da00340578001031e11240c28e46815f0034091811f24da1b84040807b00fe169c1dd83c10892114c73292f51ed500360c2800d268e01f403d807f015e38fc6a481c1121a03ec71e820b1c8102be7d5800d268e49b403e80810856187447b8185015e113c7a340af80fa01ec7238e431a92390484e81b7061500362aa86e129d2146c1a380012c06106c178944280031b8428d90ed068e3eac0c280ad000202c4057807d00f6391c7248d49221638c49d6814b001a39120ebc1d70f2d0fe64b186e305f6121c17c8207129203fc45143eda292102a1f3c0230056116c880435b86b6346406a835b1a3251ec35182f7055a07a45c58b0a86b70f9c1f688130f0220243ab835b055a2c349598323061a085c58682b10fe6345a1f6c0172a2d0d6e1fc8c87002e0fb41fc83fb13aa27fc1fe86150f960d6c54743fd8cda501c3e58a8f0c2a2ac21fdc1ed1a050fe61f689d50f960f9c1fc88130f02242c0448d1687f328048328cda87db3cdc00b81ed1a0628046438615109632fc149855919b654541c4840d09f6389412b8c4a87cf275460343cf855e46621e5c3cb0cfe005c1e7861704660fb440487dd07cd0f2e33f83cf0796185c1198597055a44dc54786a50cbe29241e685831dc50fb6a6d86b087cf38b4568411b8246046c93443cf87ce0b2411985972bbe0bd4af995f51db64a4c156861704660f3c89b889917810f9e33f83cf04660f96513947920ed0f3e00b82090cdd0f2e0bb8095002e0c8430b82330b2e28942a082ad0796577c17a95f5012a44dc44c8cf087970c8430b8095002e2894104913726a20f2c356869324750f2e2a082090c2e202440987dd0f02166c2c1915317f24fec59f43c7878e025430a8017079e0f2c19089bc87970f1c5438615012a14fc1e543cf878e287c04a86150a8e0f2e83b8632878f2c1c6028a8b050a454ca6383308133036421d858f01310f1626c957322d64bda1dec02f1aee58c21dac6e72401021e0028083010e02147688eb910d90aee15d9478874316142eb812c873346dc67243938726175c2ee89f6872727cc2f489fc870b249ca71425384a654b2130cf310cee09821bcc391292e0982103c207264e0daa1b8c4e313910dbe61184f709ce49e41d6892f09ce49e41ce926906de03a407b8389009e129474c8371003e19fc97f8db911f61f84407951686e3281427d8cde86df308c273876509ed0d76650854318dd0d6653c854519390d26252834886873be40a38dc2822f12cc08b85130f8a1c9219cc2f729ce006a197cd2d20f50c2e62a82872915066e18c86c503350c0e07b818512b1) (q (ReplayFast.packedGroup 6 0xb5c020805300a24abc1df80fd0ee200346f540538d0a5332027d0071bae0fd480c83150589008e35282ad05ee05c48498807097e24cc345401380a60354156804f00a6009406082dd104a008c020801500a24abc00983bf0aae015c0f28deb182e15fc375405780a2564c02b40c1a1b6008e02780530b1a564c00a80c1200e375c1fa80231319030601280532b26005415682dd104a0c541f9404f8182013cac98025002a0ab4a5880d9187a036c09191d307760b7451b40dbab260054a5883ff01b304543b783f28183030402094b10136030e08a81ca8183009486d82dd29620054156959307e62094039c5230dca01440784027ab2600541f94025ab2600541f9802705ee010400a80250d4a014c0398c3d0d26564c1c484e70a42132429180c10afe15ec36e908510ae18142158b771c4a335c4728dc48183470cb0080510af60882039c5090a42148c7b08e9529a1014e2d3802705ee564c00a83f30a4213248d48522804b0104ac98027004a0bdc0298073002a5952039c1e90b4a014415683a500e60bcc21680c1124e177a039c1e9055a04ac493868a80a700940289593002a014c02bd1c104c60fca029c2ad255e004c0f2818d1599009602882ad00a6474c0298015004a014412a81f0804b009c029801305860ab40f2923d031a0bdc8e685230c4a46aa009c051004a004c0f885570945014e15685a5079a005401382f72b265952013d593002a24d2011c4cd0a410056013807300ae00541ba9205055a01444e5401586ea014c90282ad0082008c00a8db129f22ccc17985bb2179015e0138375240a0ab4061955500ad030e3428027242642740d6853880e701cc01340579b6203340a0405386ea481402b80730052014a039cdb108fe0dd402f83dc80af0dd402b837511c64814156804100e60c4c06182c503ca3514082816915c9030e156831306ea238c02780f7248501ce1ba9205044a014c00a837503da438c06c80db077e155c990405391c60ab46ae402780a600b401582ad004e0dfc00c807311f60f7c0678203019a511c05e871907021a8c0e285210a461544651407380a60064039896f055a0b641c0405380a6015e05e83d880a7014c020812b00ae56fc23f81fb03ea0b5417b920507ba1484291942b00be15ac331405780a6010459983d880a717340e283d9019a07d417b92050a42148c02b805300ba198a02bc00103ea0bdc291856d0a420f6423080cd017a030c84e85cd07ba50a490282ad00820bcc2e181fd064e249c260818d03de562c3308c41059a015c0cf8049038e05dc11d827f012205840108e0b092e384a11dcfe11fb639d46e3812723e507ee9a381c483eb4d1c4b741d586760daa0e4d0b1110506dea5b915483570aec783418fa5d207ea0c6c1eb124d062e0c5820b04223e8a0c5cad51fc506061078ee8829334bc197409d85f23c643718149040e22cc371879704a247ec2be809d20aa1b0204ec6e311d61e5c14a825123f6060434186810f2e14642be86e3058a4a5454b83030392027429c4181a63a469a0a4c8eb0d06581a08bc1f9132503661258eda80773a6406c811d097200ea06cc3ad03de07a45d3403b807615741d6854b0a624ef41be833e8077047449b811d027204947e283ad10a6152c28781ed0b2e0b0c01d80d9070e0f4c0d840d9875a214c2db919506fa107201dc36d24f2139c2a5885307c612bc69e85311a763fec218837d285e58bc8028e7f00760e5c3c4870b0f5a4044754846501b210fc8e78aad092503ee065833d085a0ba2071c7790909038634882e481030c641db407f863a0e8203ec321074101e62f483912b621fe40fd400d8afe072a000c95300f2000400f800c80f3254c000801f00f21fb4405807b86de1ac203cc00100fa0d3c030808100f601fc03c860712761804336827b10121d5c0fa80e080f3038c4a480fb12b624ec000807d069e01842c58be700f2000400f808100fe45ac14e8fbc80f3000403e834f00c201e415a955c81f7256c000807d069e0184071894900f2187407d8583127656348c785eb1fe503ee0718949010201fc301862912761874000807d069e018435280790b165024ac6805f074642f2071c08100fe1624300893b0c1a03860f6887c8163181ca2e407d918a02c403e80e1127501f603e80e30002228cb12895a81c702c403e800100f20ab449d895b0bd620d4a2995148163231400082c9002e00344a9407d918a20243ee87b30fd602c4071895b02de24ec91380010592577c08495f3002e23a430a826100fa4a4447c81f1129212949a640e392b6038600081ef03d207b403d807f0dce186c978870f003e4e6c73540b1918a02c400082c901c102c640487570162231440487dd01c2183c3f5922710ee01f6000801700f201f404095f305ea0ab4aef81e52522166c4a485830d4a1a2c07182b91e8d038e35280f9070600ba070c8090eae24ec0f6887d0163184c03d807f0475003699b9277244d00061fc88c50002003443e400180020c7c03e807b00fe0a14058823d0d9e06043a3877f22a502c63ad877d22a500060008864815b07541ed400d815a003449440ad800221941fc88c5063e258c040807f0dc2152426a8fa111de24ec4a9854726c900361fc88c50002219418f800d116e258c2a0922d0e921d1c3bf890b12b61b7c30f808920aa) (ReplayFast.packedGroup 6 0x1a6006897518ad017e2fc8147108a049a02dd0bb0ae5015ea58805b00ae4f04240883c80af017c17c86df0c3601a45b2805b05f638341a681ef03ce1a04341802b058a3a5c4c8805680d3010402fd4b100be07b402d91e92781017e30d86df0ccd016e06390e880af233c9ca85388017037c233800a80ab1b84029c8f7129d00d60c580348007000c006800505ea1d3c16180b5017e19040e6400380a6162c35280170d52003415681ed03d207bc00282f50586147c74e80032179014e08a81ed001a001417a829f05864e4c0f781e9055a162c352804f1012005c34680231a6e014c02a907715b61f0a02ac2ad001a001416181ef03d2162c3528555240642f2029c08d106642f2027c01700f50126675804387962bfa000c00108e900fe00083e8806f000470a4027800245d2005c0010e3500162c5802704ea00dcac385a90dae253c36d8f1f0016005c00293930d4a00fc0fe833f07ae0f549d685c10092010c02982df009e24da024c3d500924f1401781031c39014e755835f230d010e53b838f1f863e947e38fcd1cda10f42fd8c8a807f162c00580050d4a4efc98a83d5126d00de2c580271e3e09d43529343006e0b8c98a85c707ae586201bc58b004e1a9413a82b521660bbc0fe82c5009a040c19f4027804e0e7c0058005076236e4352858b04aa169c0279544804f1a948a4839f001600141d88db928a6005c2c58411212600dc49b400b8b16009cac49149200e0954005803f0839009e00585c107ae162c0138411082a3c7c0294027804e002c9c993ad201a404c352858b0b824efc8498043212e020c4ce88ec8087010c2d584131bae0f8c00585c1000e0b1c2d383ad2032424c1eb858b00a604545f387cd246222cc7db8e0303a23a043a586fd27e1014e4598e170c79010e849802700164e4c9d6900d202617041ea83d70b161a9478f8ffd084610e402188ed1b725864175400b804e162c35285c72266017c0ff901307aa162c2e39393275a014c20884130015014e80693930b1609d42d48ffd121a1b5c21c92b9129e322a005c58b0b8e424c21183b112a2002c6a98037820203e46b28a0a804f009c01b858b04aa5624803833f007f45246eb85a7202600fc806847b136d00fe06e846500b60f8c2d5960f06e61e3c3c987910f361c243968053056a0adc0f082df010a3edc7f8803f1e91014e2c586a528a6014c6a980831d02109cb0f809304c9014e16380ed0202041407c8f091e923b1c0cc81470269013e07c82c4806f009c314858b27260f5c1ea85c1000e404c1b783e30b2e406420884150b523ff46eb8605086a00dc06e900d10b61ac440786f50416194a013c58b27260f8c2cb86a5203e171c899914907ae0f546eb901308d20dbc80c841104ea3ff44868435006e4ae439e900c8047593c143828d15910056234815c802704645a6400d801a0bdc00a400d801a172c00940158046003462a80130bd2311400288f51121004e006802318aa0ab402080270d52004c027801503da0b1462280ab0c1e44dc44f863300a645dc45d8a3f17a215141738bca80a70054895886904863a0494091591e923b440bd8a34809f004c011800d004e31544dd8837009e07b4622860f00a60a3452d8911004a07643bc853b185a1f742584053801a01460208bd4809f0b0c0098027268e00340118c551376010444a829f0616371c75f814d0d62204c3c0890b17a9004e006804117aa009c3549347002600340118c5500820a3402790db1f96046405592eb037621a48ac944704de255a027c0270d524d1c00985550046003462a89bb055a0104161804f053e0e3c434824f032607b436e819522b231142bf82a50c1e44dc934826f035a58fc4e8840a809f0004161800d0046315414680270d524d1c009855513760b1c6e381271d7e015403482d705b605344318f770d62062c133880f102615fc2bd8fe10dea1e0436e8fe5054618140d184670ca60ccc38d4027804e013c0068c56809f1a8c17b86bf1706504c28e4027809e00340138a58809f00340bb8c57004f0bdc5c183ea804b183c347828d0579008e012875900460faa012c0410046030ca58800d0082311462b8ad318a2161c0274023a9624d1c00689bb0136008c01280131ec218e42aa94d1004e22cc1618aa3110606b429087c8809f3b8c5ea4027801a52c404d8023268e009400994ed0c724d44020958b0cb2513c34d4025801a52c42e54023801a52c404d8c45268e26ec1568041004618e47b0919d023e07041628dff05b6315c9fd801715a6049c1428bcb10962f22011c00d2962026c6228023268e004c002852303a607ac0128123070900969a38013187a1a9400b80050a4600344dd82ad255e13f401282c5265209dc16d85631be2051c78d40258d4a0ab495782c315b22aa2011c00d18ae0f2c5694015853e0c2c7e54013801a26ec020852309e2383c80c82c308da102c16d9573043e35ec0c5400f8d4a562488385c4801b003400a800e801b009400a804100261a94006802305b64c52011c58b0d4a0ab4a2990db055a20940f684c7110a3a5c471812b2b3e021a006c0130d4a564c00a82ad04aa0034412804f000a35741f392ae801b00340098023002a009416d958906f601cc013400d802a564c1f98013002a0094156959304aa008c62086a5104a013c16d85c92b12))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c024828305160ca4576891d2b42020c0ae40dd832603740058259032a0f9434681610412062a0b0cf61032603740058259032a0f940b041938cfe013c40987810796065c8a98192832f3d841e540dd81ba193433f8017032a1f742cb8a5f0332065c1c48a0e833305ec1e54197a5fe096a0b0c5970d1a297c0b087c2832b2024027867e832701cc00f8061009e20243ee83d117de09f499b8bdc82f70f44039404380860254039817b009214544a5804f10121f7400b85a1071249e20bdc095009e20243ee801702f6064c99b8a44832705ec50f8095009e4f44409417b812a013c409878102f6454c04a81930a8a2bb20c9c00b16d6013c40483e50d1a062e6af87c282f72fbc2a28ac9009e2024005932f170d005699b8c0a8017005433f804f10261e0440887d51012005c16383cb07ca1a340bd81a728f20bfc50c8983158621d457d835306ae1434878857704ba068c8d6800a82f70054a3c820901ba05d633f804f10121f7400b933714590056a3c801480c71a343e1866b0cea1b0c8e494f11206281200ac06300290376024807280c712942a880950b2e0374352804f10121f7400b807306b616744294015812a013c404801707ca05ec7b08015012a013c409878107ca262450f806317de05d44884063809e20243d9801700c638ec3078af2802b3d8404a856d07ca185c3198095009e20243d987dd002e00541ac93371522330471d8a02802b1b241f28617012a013c404818b1f3e005428383508317013c409878110121d5c5f78eb7064648cc10b87f2802b1b241f2807307c6025430b804f101e1bd440487570fba005c7cf8023125a4da49c78ef1002a491a0bdc7dd266e165c52f8a6525b505c630a937882c32b842a18aec82bb13fc2b941538a361e5a0a0d1ed21ad02ae020800d015623f209ac00d028904ae0858e3b09de4f2208fd267124a107c11180090ad2255a08ecacf008102fe02080bf0ab610340f28a50817f010419b83ab0239009e0f68d0f0146156c60880271ec23484aab860f0bd2047c5e381eb2b4e0abc05f87e50f020d54191830d044a332a08fc1ed1a1e009c7b08d210bd2183c60882a30ef2347c3ee85870b31009e67d81ed1a1e1a3c6088625086e282c4408e9d04124174a308d1f0c8602243048bc7062e4e9449188670bde009a08ec04102de348408f854d153601246648625141604741b08a4e823f181c68f411d978e0c6caf68b5519c904064cd841b00a103f60248208810b143c0394075a9d2336a013c4670f86209c39887790346054c1ab825d0516009a024d2cb009101c634f91be80931d9428a83a7153a012404480a0809301243b2851500e24e4c54e8d0f010a5184580807519f603f42a08a9a81fb1a3c40087d701f3348455b8d1e80eb2a6c1908b18809301c49c9808516021d9428a8a9d09ce01d400f867f2802012436980f91515012600f94011602012492e8a8a81f3222407bc321160d03b694087d881430ebc117408580e228441d388831d3207942b540718eca14541d38557014201c404240a1894a0e9c4418e9900ea047435380a1243a40e2050c3a71106049474c811d133e01d4353923a810b021420e407580ea189445e8071074e03b403a8625117a02842ab83a72ad24a9407b926309a103de08e82ad098223ea042c4a52bee48fc23e81b080eb0e9c04284a511063a649fd82ad02460b0c08e81b511f6084c9a8919d05d201d420e90ab07c103c615682f5113103b620e83a70aae20a206fd15315c103769fc91c081b7263c0284055a9d2015206cc40d04ad031e1c4838d26760142060c2f513aa0cd435289008037003400d40bf913a168205ac6a329cd026e30d939307522cf48404085832e11c2041c467004d01de14b86e70c3e01da03ccfbb19024cdc646406980760032029c54f0c4a028c218839b08b90146029805100aa01a2028c00d00822f5403480510136547404180b5188a1a3c04d8b371876014c03486a118aa0a3430780852c722e3415786d103d630b48e980792652307a041c09b069e01a410480830da24c0a042c0b5188a31542f4828d0d1e026c1a78069106e2b4c14f831d010a1b441048ac6816b026c1a78069106e015c0d781ed18aa08246168ad306161a4418e815b158e4c0a04dc34f0395020e03486d102464d1c4dd88f71fea1412029c053189501fe9928f9080f707e475a40538b56003459b81f9001a01a447b80ee80a301a436d805318aa52a4028807b183d01460418c4b0136014c62a80692962015c6228041106e014403f8b268137014c62a861f15a501ee04d80690a86151c05a807b03f223dc003405180d2014c62a8057188a1d44028407b810601ec0348c270da2295205ac05318aa01a4a58807b165e1b44510409b80d2014c62a807b008252c41e7408380d2014c35d8c5480a701a4029804117aa003459b8c4b00963142029c6d700a501ee04180690db649d462a804100f60a345ea407b8106188c020800d170201a436d927518aa31142f4868f0c4a18140288c1f171a0c5cb1b807b0a8657741398c2c8107020c04d804117aa2b4c6288083188a2e3403488610d76312a04dc041188a315414f830b0bd202160068b81068a3f5a041c0410db601a4a16829f06160034020806917020d1447b8fc080f720dc60f81bd187501ce020800d00c1) (ReplayFast.packedGroup 6 0x2c03981e70232000c0ee8661054e136202dc0472b5a014c005808503da01cc02d81e71c3a058c0e6405b808e0824a3c825900c2013c404868d15b6289c3e14053801601cc1d490ef232a01cc1d493930de1011e0058115008e1884021942300a601cc9c983a9039e022c0e180610046013c03b88090eae3ffc0418c0e80a7010c023800b00e607bc02d4047801607b4023800b022a000c033802300a601de5898b170bb22c32033c6e905ea577c8a484cf116603148b74053808e01cc00580032a2a07a40299431009e202408a868d00ee019c6468079190d01de60795cb0d5e5222033c00b022a008c023804f10121d5c198807300060dbc1f181e900a650c440786f50ada007c4b8865712ce123c241844100ce0c74041406784821d0c25a404780c2070c00581150a9201846528067290207a40f78073008e007c1b786ab10121da405187b32272169c2d194310d524f140468a970162018c5118a7b142a0abcac186a7216601dc1ea8a1f0b9218a41368a3081632a646718cc71c762822051c2490bd607bca1889371bda2a840148227011a096451187731076055c58b8b7d1a3a2a345e240838016302c2ec8003180d01e6315867080ef01e40be914906c601dc45c4079a2920d8c2fc807782061072033c00b00e6007c320851506de564202dc62107524f8c0e740538a2a2712021c1ed0017002c0218a8b00e6002ca00801f06de014c02d80490d1a48ec34986ab10162c1c05c8c8080b7014c021800b00b603dc545405b803e002c02d80672802002c24e40678086002c641405b80a6002c4c240538086007c0058a8b00a632dc1b78cd70d2e1aac40487b31c7627ea029c04300a6002c49e811100e5014e0058d09003e014c0058ceb13f61434358880910221f540058ceb15161a3403980491902597c4158e2b1f623432029c00b151633ac2a08d09003e1a3465b84ff0d62202440887b30fd61f540298c810252597c71589fb02164ee44d5882b096e10e4686867726ea17f2029c01f001633ac65b807307c62a2c21b89fb09fe1ac440887d50e6620243d98541001643c408593b91c7626ac0aa8ee5096e119c03381a109420e542b387c70f09010e02d800b008601dc686805300162dc4b1281c319d624f45158cb709fe01e453a8c8080f308741b3811c80a7010c0058d0d1a1224f402d8077038601cc00f804f2bbe57cc17a94ab1012203c1b781e5021204642858cb704121ecc3f586f5097a014c640943916c6340a03bc00b00ee51e45de407780162c1c18c8b01038601cc0059401003e0dbc9c580fd27f9016e0058061009e204c3c0805b160e454c602405b8086016c312863b00e601840f5855b009e204c3c0800b180a3434994839b01060a8c5de405b808601cc8c9825700c2013c404800b0d1a24f46848c051a1a06fc08f8eed0161010e021817b00862a0c3028f610c72016c027880900ee002ca00868d038603940df87c280ef245c021405b8086070c030404380f2187c02180d900c1010e03c804300b6131408f405b8c3e49240c493b6808701cc0058ceb00f2010c1498257009205ac074404380f2079406e836f00ee153c47981eb1e42007c10480a300b6079482983772342010c28540a3841201e430f81e501be0dbc2a788f303d63c84354801f2652464c01780a300b754842ae805a81bf46545848aae81bb018430f80d98dce4c7203cc07900c21b9c86c807900c251e403986a90016500400f8095041222240058b471779025640c855902460124a6b8aa315a2059c9fd88830d4e467420894e514ba18d4824407980e651e4005804f10120254a55804901ca01e204ac095009e2024a3c86a9001650043468209128a1f0c07295df05ea0464afa81b92292511c28f910f2af5025602788130f02181452f855b012a49241a040958016454c5834079801650043468a5f27fa1f0a036c09b12e9005e1048139075a0042005c0dd094a002c33f40158ab22ffc571400b8016185400b804f10121f7499b859b0b064a4468982ad2539002e33f8015191a013c40487dd0016179499b400b80da037400a800b00f202541da8be2812b037403c806d002a04c45ef4079802a025400b804f10121f7499b8c89002a002c0368f3317c501b6036801f01ba00540058c91172e187c3aa8079063e299c039855901b101e600a80dd0b2e31bc63c84f30cfe0ad434b86ad10121f7406f93ff00f22baa06fc4a51c4d01b618b86c5069e007c00a80dd0016018402788090fba037c6468c6f0c124bfc0368389052605d206fc01501ba002c74a8c9081bb19fc00b804f10121f7499b801501ba05c464640dd802e013c42a880881470df428f8100802b0054039800b0c4a506a00ac67f009e20243ee8017266e19fc00a80730016013c40487b30146012454a8a05198638ec66f40a3814607acacc924281070794206802e8087028c2ad82c30789005602788090fba005c99b895480170054589801500160b2402788090fba005c2cb86172bbe57d494880f11a25005600582c9009e20243ee8017266d002e33f804f10261e04005801507ca008c1ab40158cfe013c40487dd0bda0052005c00b01ba010c2b683cb15720374021856d0796287c06e80430ada165c1e38073012a013c409878110221f541e5864307ca2b242a083e30ada1aa443d80df06ae)) (q (ReplayFast.packedGroup 6 0x224001807700a6009403941e180a60c7c03b4025817200920eed0d51c7501f603e8002826f010c05c813683b301ac6e5407d8112005c03e805283a33f440b041cf83da005a0e6c31700ed072618e8076838f153c0b682af0be20c4a0e2c28906260c3c10b8323284d06fea3c80b782da02dc0e187f50aaa0abc0f5840d06260ef411184ab0a6e10cc4ab40b78a9e05b405b85370a6611e4a9240b7815212ac25680b6837b01cc24680608107020c146808482f305e41c54153837a01040a9805b0082054c0e1817b0216014a0dec109069201020dac54b0a6106c60b385d7000506be68a94e70d4606bc5b985e916d106be2ee85d716d906b60d6901280a30fbc02841ad87e201420d4c40900a1069e1fb805083471014028406b80d601420d0c5ef00a1067e1e48050833317d402840f181e2577a0cbc61506f102662318098832b247c12f403b96ca00ea0c9c543149905e62cb8904812b0104a558094828b003406e410f96ae043c55240b1821605ea044c197011206540248051032614ec25293f523360f64058800307661884134885f0586263a058c195009202248cd8193094a4fd41ec80510a7602c430e8041001a05140bc834501ba2c42058c073032a012402885e7001a05140588af88113065402480890155065e029854700d90656029854500b5064e030854100a5062e6ca8d93046a352a09dc06100ee2a9402940099e6600240d48291112500263ac8f331f6a1d6479981cb0eb206a479981cd02763ccc00494fa8007000c68740bf800602fa013c003004d03e600180f880d3000c034403b800600ea0bdc003141505d6001839882cf000c68c41638006244a0b0c00316dd0576001899682ab000c455413980062dda098c003150104a60018872823f000c465411d8006223a089c00313a5040e00189ac8203000c4bd40fd8006266207dc00309a503de00195ec81db000c53b40e98006555a072c00315bd037e00191e681bb000caa640d98006550205cc00328c102c60018e048153000c4b240a38006257a050c0031751026e0018ccc811b000c5a0408b800631b2042c00317c1020e0018c8e80f3000c57e407780063042039c0031a4101b60018c9280cf000c5e3406380063392030c00319f5016e0018cc880a7000c54d404f80062bd2023c0031989010e0018d1e8053000c5bf401780062c62008c2851651002e1078dd28007002c0018017002201cc00fc2f500090046008800b010a005c00189d5002e0044001804705ea577c0da80fb01d9005e00581ed00160044042800b002225d400b80030d52007c44b83ad0392220c0f482c10ad61a9c987401f802e002c00886a900523a649fd86a7055e2ce200bc00b002225d400180172b761b5cae483ad00523a6444182c3081e292c0214017802e00444ba800b075a011c050401780160214008c00b03da004402380170d520dbc00f8ff50a3e28bc16183ed1409010e50a9233126e48c41ea8d9c802f013c00b94790d8601cc021805314722c5a021c04f002e508c02394790d86002c0218209003e4e4c1b786b1271620443ea806106422a1c9c18a66809f1b0c027860706de002c021801f008e01cc9c9805b04121ac49c5881106321f54030cae110562bfa02dc01f176e2ae45d2828709fe0b4c9c1805127262e5a027c6c3009e014e00880470412007c029950100d9014e00580430b1600440238975185e50c4104801f06de4e2a027c043008e0824005801f06de1ac440487b3009e0c6458b8aed09da2bda027cbc5174a13b45d540438022011c10480030016007c029825900b6013c021806118e6018a027c05b00a600440238003001607b4a24806100ce2c4c0278b1680cf0964a248209003e019c5e1831900db508c8a14067a8920824306804f0d2a0c645e24061a3b201b202dc05304b2004402382090006002c00f932500b6186c79986e725e2561c030806700ee183434a8319164a07bc0fc80a91ed208dc72d407784120964a248bc3003e0c64a18914280cf007c589820915722b84305951710121a34864931d143d018658682590412007c030806397821a52030cacb1241016e12c8209003e1a34a8b88091c5e1f0c0f6805b176e0c6457f405b803e545c40786f528922f0402d804f10922c4a02dc01f1a3a17dc02d8bc480a7002c0f6805280b7294c089865080a700440238209003e51e400b95171012202c02d86cb00a601845874053a8f21b2c00f951710121a34033801f2a2e202ca3c805280b70824346805b28f2082400f86c700c5019e54c8cf9042a2c5a030cb130d1a4a8454a4053a8921a340278b0d25422a3a027c07915e1005e008800b12ea238c03340118006011c00f86a90c5d000e030804f1012011c005801f0d1a07b40f781e90006181436d861b0b4e0e3c00b80231f9634dc16187c3048e0044104400380c2002c0f680030a761534029943107ca01da029c00b0a9a14ec0f68061009e20243ab868d15b6005c3e1854f0d8647240118b130662323200bc00b03da0f92001c00b03da01cc35480470006005c04d805280b7508c3e140178006002c0f481ef03da01cc023805b002e41dc0f68061286201de0f68073009e202434687c310860964033c02903cd005e123801680b71aa4029c6eb0db9000e02386a900061bac98e400380b6011cad6805300c2) (q (ReplayFast.packedGroup 6 0x496200fcb7911050076004800b0082012401d8131003a000c347817b0c4e007c2ac8ad706ce1b72004c00b0082012401d8131003a000c347817b1e660794004801f1f5a095c56b81231fea063415f816b020d007e05c808900c601b4029806100ce06f427a95d68013079400580490076000c471818d03d6152c004839d00de139c036806100e61f4c07c4009805e05cc004401d80161ba402085150aa20ee405481030222002c0ca8053008201240368153278a005c04980b3058638d2005c025001600b4020801d002e016c143804f0bba17a40b38003272601b401f815302f6007c014817500c6040c97c84ef0f6e1ec43dd875b0ebe1cd40a8820f06620b4402982ab0185007e00f8040807f009401f8067037e014c02d817b0182020a01fc00b009e17740b38025008217a4001939300da190c0de806100b61a440168017050e007402886c50632066c07087c30f721efc0ef87f90caa01e4835802902ea018c081808f02f63a74097849f05322344272855f007d013e027800b005a005c14386430206021404082c32231021602d804f004a018c0bd84ef0206054c28f90ae81033afc0a18ea2809f002c0168017050e0094af9804f00f2000c76d929300ce21740214079804a0bd4020800b0c86001406f404f804a0bd4020802d0016190c03c9437009e00140f489d520fa08a406c8fb8809f00b400580252be6016c3488017003a3b6c94980f7009d01e601282f5001600b45218016809f020403340478196437200ec02500160824023801d0006010c04481bf005a005c5a88066808f016c2a1806c805b016c0f68003001617a4016806d02e21f8c3dc854302ba011c362802500a2428c18d8053038601848aa8062808f00b4036800b03da000c2f4864300a2150c1c881710fc61ee40238067037a02dc2228053026e05f406b4047804a054c0cb849f00c500b6016869100b500b601680530112009405f8067063603dc005864300a2200c3f081ed01f2000a016c625004a08741b380470a1600b401580191995011e1b4888a801701cc023804f004a1b9c03c840f000e3a7428f9149001628ba03cce9d004a577c08482091e66023465680790136021424f80032bea022c25b408d80b60094aef81091e66005c0318085251e000cafa808b8f6e1f8499680f102cd021601280412bbe02a4373861b03d2079c00280f5282e05ec28f9149145e002c0f1404f80e6011c042811500060094799805b009e070c0bd808927420aa47b0806d0722010c163817501ee161c03184ef0cf9013e01480731ec200940398f33022a4d44af98edb0086011c02d80030786023402780a1011608641c88fae811b010c0398115000600940a9849f032601b2042c115004a3ccc15781bf2741011e02d8073008e0184012817b02a60214046806d0a86018c09984ef278e4be2046c8d5004902160128043022a000c0a982f513164a9c7b0808c808f00940bd8073008e042c029806302de153c03688df008606dc0014047810a00940bd8501008e014a042c02502f60bd4041c0290256018a023c54f02de237c0368043254e000a012c08500e6016c023805300ee1a440238089010a014418f80b10106009414f80ed01324a2c0a482c31a490266191930d02ae011c044806303ba05ea041c05101ee4e243bc8914808f01440238101021a01dc02d806d0d22150c04180170172056c191809900ce0ad4a6e409980ee020c00b81c9008602e4070875d051208e2041c0770002019c07b83170b221f840418043294a0262086c0c3010a04040238051001a010c087816701be009c0768139021a17742129338821f00349c98003004e010c5a88016821b1884991905c820302140394047808e030e0df8066808f011c03b40838bd20262023c02901860404155831705fe0374042817b008e020c086404782f602142a18047051a04360a0811282030bfc1a280dd010a014417e8d3901d258da061c2ff068a037404280510186009c076829f1509030e17f834501ba021410480c30c4a07b431d82fd0a160a3c6208ff08187021407680172446010a042c0c30002019c06181ed0006016c08080c30eb2082402880430b0e04341c4808500ee01b400080f70d22207c3a387c30ef2187c2a6932908aa109492c835300a60c04058817e810b0004094831726520212086c0c30eb2082402881cd026d04060218077018607b400183172775035e74e84bc8187030c7b08017017201dc1048051291e016a061c0d7023e005c02980c300da024c03b828500b60144001815d13864adc3ae867301c1035e028806d00ee005c02d8543050a1a4400b81bf01ee040406c906c8147185404cc1ed0005014602880030c12010a028c0430c1a073a01cc039034e01446e84039835a375a004c53728be14ca000c0250eb207b400180430b0e182405c8009287a1a3c05b80890466014c03b81e100c2000436a84a50e9248cc98681eb042e08940ab8173005e49645ab922b06da109401c80992c9a06d2000c05b016e0784051807700a607b400180430b0e182405c80250012190c34780890466018440186d50fc21e043a4810f005248cc986813b042e055c195832d1e5e49645ab922b06ae11bc086881701ae48942ba88d70001043e02d8077016e014c0f680030086182405c868f0162043a012c1ed016e) (ReplayFast.packedGroup 6 0x7c89190cf00020274001401f8002000c00b82c4802b153c00080030022005402380410f2e146400f8303058a1a24298401f802200540238534802b000400186e3064606e4243800f069a0dac07580d103aa005423e88eb0d060b1490b81910a690056000801300061b8c191836b01d6010400a82a1296638343419149083a486c16240158002000c00a80178d0623aa00ac00100061b8c191836b058a09440c8928c8027000400186e306460dac07580572635003e17c800080070004191801100061a8c15694b1001a0bac1768013296a07f428c947b0eee013402e81192b5a213c6d280cd07aa003a009c00100060ab419186a305da000406a8001001a0ab4351800516ca51ec009877680074524000801f1256000c02b8323002a01ac0f68b65053e021c45993250d42253c531858b03de1b5c0e982c52bfa06744274015800607b4000800300ae007c14f8939002a36ea001c001003e24fc45380170052000c2f4894307b624ac0138c0f1a022f12014c01f1d8e24ac16282b3027e3c240a391491bad005e00f88a7002225a41918109002e0094091892b115a13bc94787bb0e6a00a40138b2506063b42013c001003e009c49f40298266053a013c0030bd2250c1ed8b7c804b00440e54017803e076c95f8016803f0c8cac192330676076c00bc347116500460009087002e009400f8009268e24ac0358011127e06846eb40118002005c00f8025001224ac035934700ae07b402a829f12724c944a18dbb01fe0a1c0084017802e00960eb8000802f007c00b834529f6560c157809e802f007c00b91971b9600947f681a91fe100968438000803f53bc0004017800200940f68055003e4c94013910b002e146c9a388b2804b00940148027858a3e5401340298002009488580170a364d1c0144025804a00040149087225900a600080a500aa03ba012c001004a1b8483482c50d121a0c95d86bd0a360eec0bc8fe8804b440409f8025004e007e0008fc1012202b4992801e804f45240324025a19e074c7e0801f800e08347f84017868e196a00ac2872c85002600088f72b0644b400088f70012005401c9006802b000447b80150072000447b80091b9d005600088f70012069c0d49000801706140e54009803600041579583009a010400683cf11c6002435083df017a1c6407988b280130e047c6913f28520334b3c96088007175c49f4001800207b40008009022a000c01440098016000401d8069001203b414f80ab05fa00bc8c040038016000401d803e8003007c005800100060f440304003808606fc033831701ee002c001802500da185403180a900021a3c004853f10061f8400b80dd02f613d4433855d094a546409081d10029005e0df80f70086000c0338317004a01b430a853f0086000c34788268003000400b8009001a00bc1a2817b00363fac2e681d88003002c01280090002003415794d126a216e444180cf225a0b0c1ec80da804b00940138028804b0094016802b00120004013800b009200bc62081351fe10096004802b0002002c0248024805b00ac3728deb001500ae005804900363d8400480ed188245ca013c00b00923eb40918b5d00360b12012c00d0689005e016801f0016005c012800b003e048c7d6855900120794149818d004e0f4412b8a9f2aea05aca1a4027803e002c0918fad03ca0634a7181bf005e148c00f81bf001200341a28639188200aa00bc01f037e019c00181670b0a002c00f81231f5a06fc07b800900ee005c0b18161062e009c0fb8155014e01b2016c04f02ce00b4031404f8016007c119802590d6009400d403f803621aa012c0090016046c88086a5004900b6005801f0246000c30b8009037e03f411980f70b0a067c02483d1220200943408cbd07120554520401f805a01b401f804f0eb2002400580030d1e00fc0008129011203dc05188030fc202a409d80dd003e059c0b09290803f1a9425282ad119a1a2c9a685830ad6007a027c03f005a010c0048001001204a408e80030d1e022407b86d50f02002407483568087002403b403f805a0394004811f0112000c09b806d0006002c0638028805b00b400b802d008602e400185870012047c005804901120684096402f80120512016c02d0006002c02481a0805b0024000800b0092003406e83450057006c7f840298012072a00ec0471d5d00260058041009200ec001800905ea030457180f7003a210407281670b0a058407d80890de50076799800905ea002c020803b003a129c46681b10c6e037c80f401d80120bd40058ae30182577c02080491bed002600580410076000c0248009003a3ccc0d8811d02ce00ac3f3804301be16d4014401d8082002c00486a7007600749a884a50b2900ae3ed85d72521007600580410076007400486a7004a0abc07b807d02cd0096005825715a1007600580410076002425482b300561a9c2ca4009808200740df80090016012401d80030086161c05c8131004a00b400b8089055e1a3c00583211006207c00f875b0e8e04240c1815727d608fa016c1bf00a50096004801d037e014c00580410092005c049806c803b002400580410076007404a80fb0112000c021858701720124098801f001601040248043001200ec00e80950112000c347813101f612941b291010b0e04946fb8da5073a0f541c3842501b2)))) (q (q (ReplayFast.packedGroup 6 0xfe7938ef9041a3bba000c04d004a0004a8d8029004a000402e8065007e009c0708eba807f0094043800100ba01940138ec91d760a1401f404180d606646e3403f80ae13bc579400381a2000a01bc8dd000500c604080028043010400140198022004a005c055001e153c008805501ae4d14001801700aa00bc007809d01aa035c02992d302ee0254028804128f20094a928ff500c6002c0d280cf218e026c06986dd003200c431e808b00420f5404c403180fa4404b044019845a006401880210c7a189c21b88b910c6025c05180a50e0e017c01f8dc90316016401b8da31c21017e2fc805f028e08440c0402180060354045901b0132104401040638006005c0128ff500aa0254a92800f01ae014c969805100c64494847406380060274044863d0116035404c83d500c5026603e821b11ce1072044c07d0b8e417c34385ff1b49018e00180410dba18f480d853480a7015404a80d7001e01f4029801111c6285415781eb017606248638169013e21fa029c003002e0354001801700aa003c020825300060b0c001801700aa025406b8063018e003c03e8011005e010410e805b03d6423c02888e700a60794100823123d602ac010c02110c5018e001801700aa003c020854f2681016e15f800280a701f421a837d04364c3a010c457014a0084066405180aa035c04a80110b16015c03e863d268a171a00bc0030586004403e80850106035c00b81e504020224063800f013a00d401780950dae18f42e485d30b8e07ac1c08a570356061c428401780fa02140418017012a5494934800b1be900d6041800f0db2026200bc0cb00d201f404280170106003c04e80d901c6022406b954b00220144026807d010a020c0178095001e0a1c02980630a0200d40548fd480a70a1c2f48fe309d201b2028c0d72a9600bc04a800f00a6016c02885010bd200d40519030819701f404280170106003c04e80d9011208240658aed063a454c3bc8cb7198e24c42f492da819701f404280170106003c071808901ae552c008802f0412032c18e80e4806b285401a816481cb00bc04a800f015a262450a81650a0200d60738034819701f40428083013a036404480e901961a4401180e52849032e2d78501162e183c32580cb1fc503a63488089050a0d5c3bc80e50f864fcc30980e881b3000c36c86d700fa162cb33819d126e0b0c06c8aa281d32b6c9c98d0c81cb34d4699850110e20292071c08900fa02140418011005e003c1048cad0d22038c5b38aff19f2184c1678871176d038e03e80850106010a070c069050a58a200bc01100fa0224042934700ba020c01780090046038400b8fd703463f4a070cdc31fbe06a47f14079810e01e465640df8c264e24071401b803629ca023c607008d03762a7809e81b702f41884099a21602aa017c099005d036608290d2803b007453940cd81b22d0a00bc0cd26d60282003c007002d02d600383e4800302d400040d9800e173a02ac0550001015e02b800081af001cab940d585c20002068c3390001033e003813c819b057c00040cb800e2392063c00712810316003838e8187001c0dd40c189aa000205fc007045502f600388688177001ca3440b9800e0d2a05bc0072b3902ce00389688163001c45340af800e2782056c007144d02ae003918a8153001c49f40a7800e250a052c0071255028e00389388143001c456409fa4ea000204ec0072b59026e00395fa8133001ca7d4095800e087a049d26d00010246a748000811f52cc000408d800e5102045d5b7000102268748000810f146c00040858d720002041c6e10001020635a800080fb1a8400040798a32000203bc6df000101d60038be280e7001c5c3406f800e2922036c00717ed01a60038bee80cf001c5ed4065800e0d12031c0071345018600389a680bb001c14f405b800e2b02029c00712f101460038ac4809f001c595404d800e303a024c0071809011e0038c0a808b001c6034043800e2ff2020c6b7000100fe7058d9f041a3702011c007004500ee03a80008073001cae34015800e0052005c007001500be003920c805b001c00883ce8057001c6db40298052000428c8024805349a4013c2c30005009600088f70005007e1358000803b001c0e5801b800e00040088b5319422fbc18f800300362764a748133007a007416587630ef644ec1aa8cc705020a14b158aec803b001c0008003003653a428d8323115a4c3487a8e7b218e039c8dd4015a1ea0a92008c00105ee000a007c007039500368b88b24800f000417d8002800b3b2c1088d668007000400182ad000e436c08c800d0d462d343d38005219e45240ac80af1aba2462003c003001e0092001c00300224d140628a1a8007000c0089345003e001a008c0150021004e0208009068900460008011003a004a00fcff103e6083446991971f81004e00080130dc6081c8a4800311a500762439572802f269c1468a08802b02ec87c919504e222ca009c0112ae5000e000801100061b8c191801506d603ac00e80010006005c00080130006153c16281850a661a0447540138002000c02087970a32004453f8013003e4e843418e0c803f000400186e306460dac128928d0a9a007c000801100060c8c371836b00821e5c24380152bee465c53f80130a322a5c02240158002000c02087970022005453f80130a32) (ReplayFast.packedGroup 6 0xc40048013000e28242778ce28027139c01c80350052006427489e6801300542eb85850026002400d804d011e01b427180748027282400c808f06e2279a004c015001200942eb85851dba004c047801700f200e40154017802e18e466784e318f1004e0038b17004232442718ce28013175c2c2868f002215b40138edd0012001c5be8b1700422d2c64882cf298a2f14084803280130044047803b0012008c0178013026600b401b8ef28077037400bcaf709c62b8200ac003002a340c022803b0062345c00b808f19b6321c71487bb0f0203748a98b0c80770054500801116ea2a3c0958cda802f139c01c8cdb09ce005c00a84e919e100a62b680290a02002201cc025002e23fc4da40358056333c27789f08067153c157816d011900c63218000805300a4064402f805200f2015c0291959009e0148208800b0014af84021800a087200fc00512fd006e0148068803300a44ec4015805232fa009c02916a500360148cb6801300a465040078052331a002c0770001000e02b8001804200040088003000a006c0524005800600e400880db0002002c1c9829b1f21000e00580010022282450080070bba045c7bb400180020424008800301b60062001c00900020034085806f10e2004c0088ff50022014400185dd0016029a001c001002201440048109000645240058021017e031c02f8a068007004402a8003000a029c0188ff50bba0fb2009c001002204240098003006245247fa849080270084063801e80130004004828d002a04240108019003e002c008805b229200ac2ee8199014e02bc0138013001f021c007402b9fea049a013c05b0212537400cc02100220064032802f055e02bc013402180160044992401fa292218a00ac0110002031c015801480130044000801f0012008414080c70057000c7fa803100550086008805100ca002c8a48032801300a40008109003e004400482af005a02bc00d8027001602548a487c9004200c48f792f511ce2b72013c08722921f2200fc001001a042c54c401b8022007a006c00d005201a41468cc6801b00a400681ed00d2004400d8209195a00746638b53196e1a3c30785e9059e2e9479b8cc318ce063c99b401d8052007200dc0290002000c0188027003600ae04981c1018a4654009400d8052000402e80e1004a003404380272292004a013c029010600441dc85550039004e0848012801b00a4070805d00220004084800d006245247fa80138686053441c400da29200a4070805d00220004084800d09ce053441c8035010900360069479001d0036014820901c20174034801101420194a2d8b031faa34c483d80210c0a2a2483a800e800b00a403484ef00d90006006800103da01240028001001600341fd801103da2dc40258d08801b003401680270ada00040f580c7211e004a013c005001600340008011055e02bc01680090bd2009c04380c1005601b401d8b5b0096337a015c0290bd200ac5ba8b53168613bc2e8402b805204cc7938ef309de2c52013ccf116ce291c667400d804a00440028001001a01540f680c1004e00a4032802b007e1a44277806d007602c4b228d3f16b62eac1ae8278807f00a403280a10c6e259c81a402b805217a42ee804109de32ba013c00d000203040f6808700aa00440328005004e3b24818910b035e3c3c02040278052028405380a90ba20332006c0290022003403486910086140402780730d8a0aac013807d00da127c94781330d3e1ec43af87bd0dde01c455a84e4804f0044992800100220034027800500ca00fc01580a7004e01ea01fc011009e002c02285dd03f201fa015c0110bd207b4054400d802200140068bb701660c5c5b38ccf051a4b12006c00d0022008e0148ca1174a34045a9400d802200142808023251e1eec3c08735054600340a7402380521a441048011000a2d6c5d5828d2c72181c66f4005800a004401691490026007e01580b88027009c2fc4005802201940288005232e02f40618013001602dc04391ba80270044009400180460174031801f0002343400f85d70016345a00fc001004a004402e801f010e0244011803f035e0104099804709de3af48858ef8808f00a402e8011004e3a6c0d9803701423aea020c5dd007500fe75f8fe322163bec0a583471b8d007e000803f00ba0124011801e807f01740008023005200fc00f8cb6807f00a41048011003e2c1c5b88613063a00fc66b401f8bd2018a000c001003e4d1c02e80230081007e014805d00220004029806900da13bc0118047009e04cc00f80b5007d007e01480690a7608242a18083003e0154043806707721774793405380a6000402e8011004601640358aab15ee028c9628ab880d700a4032861300d6009c6928ebf1d76177405080a7093e13bc0488209249d01ae03280b1004e3aea02cc029006e01649f2806b1942020406f8a7d055e05b40e24081804e3492035c03700b204cc0058b750bba018e0138ebe80b3009c74d40538052017400886d3063a2bb401193e5015a2bdc27792f9005a00dc3dd8ee91df61cd41078150807f04cc24f84ef249e349c8858d2480030044000803f23de003a01fc06500a20174002d149004e001475d401380264d1c035803f00a3546c026403f804e359a000c01116fa00040128029010e0174016803719c604cc01f84ef198d)) (q (ReplayFast.packedGroup 2 0x1bc095806c800b00c400380150bae00440098a091326002430f81f9000a003a009c031002a001c00e8011002e0794102801316fa28c430f831f16b6007c71d40138bae07e4000800f804a004c0078fa2802f007400b8751143e04ac57b4017803a00445188aab265a2d245ad40098022264c3a88988800f) (q (ReplayFast.packedGroup 1 0x140038a8b0002023c06e8003001a32042a1869100922c1c52f9487038e4b5a003c00300222dc44fd800d0256335a002c011000e00740028061009e) (ReplayFast.packedGroup 0 0x8a4800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33055 : (runProg 6 (evenMask 217) (s33055,get4 s33055 0) p33055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h80 h82 h84 h90 h94 h104 h107 h109 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33055 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3833,(R (R Z7749 u28 28) u104 104),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R (R Z4897 u63 63) u76 76) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1833,Z5640,Z1833,Z1833⟩,⟨Z2744,(R Z6869 u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4316,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,(R Z5038 u117 117),Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R (R Z5742 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R Z5299 u117 117),Z1461,Z1461⟩,⟨Z2255,Z5855,Z2255,Z2255⟩,⟨Z3353,(R Z7250 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z676 u16 16),(R Z4778 u76 76),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u65 Z1701 65),Z5509,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u104 104),Z6760,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3619,(R (R Z7592 u28 28) u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,Z7769,(R u65 Z27 65)⟩,⟨Z1046,Z4954,Z1046,Z1046⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5663 u107 107),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 Z2815 126),Z6892,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z292,(R (R Z4366 u63 63) u127 127),Z292,Z292⟩,⟨(R Z1231 u84 84),Z5210,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u57 Z2091 57),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3046 121),Z7049,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z484,Z4656,Z484,Z484⟩,⟨(R u62 Z1520 62),(R Z5427 u117 117),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5872 u63 63) u127 127),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3413,(R Z7278 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4829 u76 76) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,Z5548,Z1743,Z1743⟩,⟨(R Z2586 u18 18),Z6814,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3670,Z7627,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4030 u76 76),(R Z7813 u116 116),(R u65 Z63 65)⟩,⟨(R Z1102 u18 18),(R Z4982 u107 107),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1939,Z5695,Z1939,Z1939⟩,⟨(R (R Z2877 u117 117) u127 127),Z6921,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4464,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5241,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2166,(R Z5783 u117 117),Z2166,Z2166⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7128 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4698,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1591,Z5462,Z1591,Z1591⟩,⟨(R u62 Z2364 62),(R Z6693 u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3451,Z7339,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z799 80),(R Z4852 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1762,(R (R Z5580 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2658,(R Z6834 u104 104),Z2658,Z2658⟩,⟨Z3725,(R Z7688 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),Z5006,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,(R Z5713 u117 117),Z1977,Z1977⟩,⟨(R (R Z2927 u104 104) u116 116),Z6974,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4518 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,(R (R Z5267 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2207,(R Z5814 u107 107),Z2207,Z2207⟩,⟨(R u126 Z3302 126),(R Z7168 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4730 u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u80 Z1642 80),(R Z5490 u117 117),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2422 u45 45) u63 63),Z6735,(R (R Z2422 u45 45) u63 63),(R (R Z2422 u45 45) u63 63)⟩,⟨Z3574,Z7567,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1817 u107 107),Z5606,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u20 Z2675 20),(R Z6851 u104 104),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3780,(R (R Z7725 u104 104) u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R Z7753 u28 28),(R u1 Z12 1)⟩,⟨Z969,(R (R (R Z4902 u63 63) u76 76) u127 127),Z969,Z969⟩,⟨Z1837,(R Z5648 u117 117),Z1837,Z1837⟩,⟨(R u62 Z2777 62),(R Z6875 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4330,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,(R Z5043 u117 117),Z1197,Z1197⟩,⟨Z2041,(R Z5747 u117 117),Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z7018,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R (R Z4588 u63 63) u127 127),Z440,Z440⟩,⟨Z1472,(R Z5303 u117 117),Z1472,Z1472⟩,⟨Z2259,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2259,Z2259⟩,⟨Z3373,(R (R Z7255 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z682 80),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1712,Z5521,Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6770,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z7596 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3939 u107 107),Z7775,(R u65 Z31 65)⟩,⟨Z1070,Z4960,Z1070,Z1070⟩,⟨Z1894,(R Z5668 u117 117),Z1894,Z1894⟩,⟨Z2825,(R Z6896 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z296,Z4380,Z296,Z296⟩,⟨Z1235,Z5219,Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z5771,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,Z7095,Z3071,Z3071⟩⟩,⟨⟨Z493,(R (R Z4671 u63 63) u127 127),Z493,Z493⟩,⟨Z1556,Z5440,Z1556,Z1556⟩,⟨(R u109 Z2330 109),Z6245,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3424,(R Z7290 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4838 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1750,(R Z5557 u107 107),Z1750,Z1750⟩,⟨(R (R Z2607 u116 116) u122 122),Z6818,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3689,Z7636,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4042 u76 76),(R (R Z7825 u104 104) u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1108 82),(R (R Z4990 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1956,Z5700,Z1956,Z1956⟩,⟨Z2888,Z6928,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z329 71),Z4472,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,(R (R Z5246 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2173,(R (R Z5788 u63 63) u127 127),Z2173,Z2173⟩,⟨(R u62 Z3182 62),Z7141,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z550,(R (R Z4707 u63 63) u127 127),Z550,Z550⟩,⟨(R Z1603 u127 127),Z5467,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6715,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3458,(R (R Z7360 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1773,Z5587,Z1773,Z1773⟩,⟨(R Z2662 u116 116),Z6838,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3753,(R Z7693 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4194,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1148 7),Z5014,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R Z5718 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2937 57),Z6979,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4539 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1388,Z5274,Z1388,Z1388⟩,⟨Z2243,Z5840,Z2243,Z2243⟩,⟨(R u126 Z3306 126),Z7216,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z631,(R Z4738 u76 76),Z631,Z631⟩,⟨(R u80 Z1652 80),Z5494,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u109 Z2429 109),Z6741,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3591,(R Z7576 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z4883 u76 76),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1821,Z5611,Z1821,Z1821⟩,⟨(R u20 Z2679 20),Z6855,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3801,(R Z7733 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,(R (R Z7760 u28 28) u104 104),(R u65 Z19 65)⟩,⟨(R u20 Z989 20),Z4924,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1846,(R (R Z5652 u63 63) u127 127),Z1846,Z1846⟩,⟨(R u62 Z2786 62),(R Z6881 u116 116),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z265,Z4348,Z265,Z265⟩,⟨Z1212,(R Z5051 u117 117),Z1212,Z1212⟩,⟨Z2047,(R (R Z5751 u63 63) u127 127),Z2047,Z2047⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7032 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z462,(R Z4602 u107 107),Z462,Z462⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5308 u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2264,(R Z5863 u117 117),Z2264,Z2264⟩,⟨Z3380,Z7262,Z3380,Z3380⟩⟩,⟨⟨(R u80 Z691 80),(R Z4811 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1729,Z5535,Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6776,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z7603 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R Z4002 u76 76),(R Z7792 u116 116),Z35⟩,⟨(R Z1075 u117 117),(R (R Z4965 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u109 Z1902 109),(R (R Z5676 u107 107) u117 117),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2851 u63 63),Z6901,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z310 7),Z4412,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5229,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2141,(R Z5775 u117 117),Z2141,Z2141⟩,⟨(R (R Z3097 u28 28) u64 64),Z7101,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z500,(R Z4680 u117 117),Z500,Z500⟩,⟨(R Z1578 u63 63),(R Z5445 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6497,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3433,Z7325,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z746 71),(R Z4843 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1754,(R Z5568 u117 117),Z1754,Z1754⟩,⟨Z2623,Z6822,Z2623,Z2623⟩,⟨Z3707,(R Z7645 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4062,(R (R Z7844 u104 104) u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1115 82),Z4995,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1968,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1968,Z1968⟩,⟨(R Z2899 u64 64),Z6962,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4494,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),Z5255,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2183 u122 122),(R (R Z5803 u107 107) u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3192 62),(R Z7147 u104 104),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4716 u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5471,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),Z6722,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3515,Z7367,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z823 1),(R Z4863 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z5593,Z1791,Z1791⟩,⟨Z2667,(R (R Z6843 u28 28) u104 104),Z2667,Z2667⟩,⟨Z3759,Z7698,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4214,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5019,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z5732,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),Z6986,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4554 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z5279 u107 107),Z1392,Z1392⟩,⟨Z2247,(R (R Z5846 u63 63) u127 127),Z2247,Z2247⟩,⟨Z3328,Z7224,Z3328,Z3328⟩⟩,⟨⟨(R u109 Z641 109),(R Z4745 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1666 1),(R (R Z5498 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2475 u64 64),Z6751,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,Z7581,Z3610,Z3610⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R (R Z4888 u63 63) u76 76) u127 127),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1825,(R Z5618 u107 107),Z1825,Z1825⟩,⟨Z2683,Z6859,Z2683,Z2683⟩,⟨Z3823,(R (R Z7739 u28 28) u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R (R Z7764 u28 28) u116 116),(R u65 Z23 65)⟩,⟨Z1032,(R Z4933 u117 117),Z1032,Z1032⟩,⟨(R (R Z1865 u104 104) u116 116),Z5658,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u62 Z2792 62),Z6888,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z270,Z4358,Z270,Z270⟩,⟨Z1224,(R (R Z5055 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2055,(R Z5756 u107 107),Z2055,Z2055⟩,⟨(R u57 Z3022 57),Z7041,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1509 62),(R (R Z5312 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2282,(R (R Z5868 u63 63) u127 127),Z2282,Z2282⟩,⟨Z3386,(R Z7267 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),(R Z4820 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1738,Z5544,Z1738,Z1738⟩,⟨Z2581,Z6809,Z2581,Z2581⟩,⟨Z3661,Z7615,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4022 u76 76),Z7799,(R u1 Z40 1)⟩,⟨(R Z1098 u18 18),Z4976,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1925,Z5691,Z1925,Z1925⟩,⟨(R (R Z2873 u117 117) u127 127),Z6911,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4420 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R Z5234 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2160,(R Z5779 u117 117),Z2160,Z2160⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7108 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z517,Z4688,Z517,Z517⟩,⟨Z1582,Z5454,Z1582,Z1582⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6533 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3443,(R Z7333 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z787 80),(R Z4847 u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1758,(R Z5573 u117 117),Z1758,Z1758⟩,⟨Z2652,(R Z6827 u116 116),Z2652,Z2652⟩,⟨Z3713,(R Z7651 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4102,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),Z5000,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1973 u104 104),(R Z5708 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2908,Z6967,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z338 7),Z4506,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1374,Z5262,Z1374,Z1374⟩,⟨(R Z2188 u122 122),(R Z5809 u107 107),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 Z3202 126),Z7154,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z602,Z4724,Z602,Z602⟩,⟨Z1637,(R Z5479 u107 107),Z1637,Z1637⟩,⟨(R u126 Z2393 126),(R Z6726 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3530,Z7384,Z3530,Z3530⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1813 u107 107),Z5602,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2671,(R Z6847 u28 28),Z2671,Z2671⟩,⟨Z3764,Z7704,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z194,Z4248,Z194,Z194⟩,⟨(R u71 Z1171 71),(R Z5026 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),(R (R Z5737 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4575 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1427,Z5292,Z1427,Z1427⟩,⟨Z2251,(R (R Z5851 u63 63) u127 127),Z2251,Z2251⟩,⟨Z3339,Z7244,Z3339,Z3339⟩⟩,⟨⟨Z657,(R Z4771 u76 76),Z657,Z657⟩,⟨(R u65 Z1694 65),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2484 80),Z6755,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3615,(R Z7588 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u20 Z926 20),(R Z4892 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1829,Z5633,Z1829,Z1829⟩,⟨Z2729,Z6865,Z2729,Z2729⟩,⟨Z3827,(R Z7744 u28 28),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R Z7750 u28 28),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R (R Z4898 u76 76) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1834,Z5641,Z1834,Z1834⟩,⟨Z2745,Z6871,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4322,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1187 20),Z5039,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2033,(R Z5743 u117 117),Z2033,Z2033⟩,⟨(R u121 Z2957 121),Z7003,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4584,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,Z5300,Z1469,Z1469⟩,⟨Z2256,(R (R Z5856 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3355,(R (R Z7252 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z677,(R (R Z4780 u76 76) u117 117),Z677,Z677⟩,⟨(R u65 Z1703 65),Z5515,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z6761,Z2507,Z2507⟩,⟨Z3620,(R Z7593 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R Z7771 u104 104),(R u65 Z28 65)⟩,⟨Z1051,Z4955,Z1051,Z1051⟩,⟨(R (R Z1870 u104 104) u116 116),Z5665,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 Z2816 126),Z6893,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z293,(R (R Z4367 u63 63) u127 127),Z293,Z293⟩,⟨Z1232,Z5211,Z1232,Z1232⟩,⟨(R u57 Z2093 57),Z5768,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3048 121),(R Z7051 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4662,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1553,Z5428,Z1553,Z1553⟩,⟨(R (R Z2293 u76 76) u107 107),Z6049,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3415,(R Z7283 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),(R Z4832 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,Z5549,Z1744,Z1744⟩,⟨(R u82 Z2593 82),Z6815,(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3671,(R Z7628 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4032 u76 76),Z7822,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1103 82),Z4985,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1948,Z5696,Z1948,Z1948⟩,⟨Z2878,Z6924,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4466 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5243 u117 117),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2167,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2167,Z2167⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4700,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1600,(R (R Z5463 u63 63) u127 127),Z1600,Z1600⟩,⟨(R u62 Z2365 62),(R Z6695 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3452,Z7340,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z800 80),(R Z4853 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1763,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1763,Z1763⟩,⟨Z2659,Z6835,Z2659,Z2659⟩,⟨Z3727,(R Z7689 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5008 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z5714,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2928 u104 104),Z6975,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4528,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1384,Z5270,Z1384,Z1384⟩,⟨Z2212,(R (R (R Z5815 u63 63) u107 107) u127 127),Z2212,Z2212⟩,⟨(R u126 Z3303 126),Z7175,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z626,(R (R Z4731 u63 63) u127 127),Z626,Z626⟩,⟨(R u80 Z1649 80),Z5491,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2423 u45 45),Z6737,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3575,(R Z7568 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4873 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R (R Z5607 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u20 Z2676 20),Z6852,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3782,(R Z7728 u116 116),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R (R Z7754 u28 28) u104 104),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1838,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1838,Z1838⟩,⟨(R u62 Z2780 62),(R (R Z6876 u104 104) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z247,Z4332,Z247,Z247⟩,⟨(R u20 Z1199 20),(R (R Z5046 u63 63) u127 127),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2042,(R Z5748 u117 117),Z2042,Z2042⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7022 u104 104),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z453,(R Z4594 u107 107),Z453,Z453⟩,⟨Z1487,Z5304,Z1487,Z1487⟩,⟨Z2260,Z5860,Z2260,Z2260⟩,⟨Z3375,(R Z7256 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z683,(R Z4803 u76 76),Z683,Z683⟩,⟨Z1723,Z5530,Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z6771,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,Z7598,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3966,Z7778,(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R Z4962 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1895 u45 45),Z5670,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2826,Z6898,Z2826,Z2826⟩⟩,⟨⟨Z298,Z4400,Z298,Z298⟩,⟨(R u57 Z1248 57),(R (R Z5221 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5772,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z3092 u64 64),Z7096,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z494,Z4676,Z494,Z494⟩,⟨Z1558,(R (R Z5442 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u109 Z2332 109),(R Z6453 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3425,Z7320,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4839 u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1751,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1751,Z1751⟩,⟨Z2613,(R Z6819 u28 28),Z2613,Z2613⟩,⟨Z3690,Z7637,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4046 u63 63) u76 76) u127 127),(R Z7828 u116 116),(R u65 Z68 65)⟩,⟨(R u82 Z1109 82),Z4991,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1957,(R (R Z5701 u63 63) u127 127),Z1957,Z1957⟩,⟨Z2890,Z6959,Z2890,Z2890⟩⟩,⟨⟨(R u71 Z330 71),(R Z4478 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1362 u28 28),Z5247,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2175,(R Z5796 u107 107),Z2175,Z2175⟩,⟨(R u62 Z3183 62),(R Z7143 u116 116),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z555,(R (R Z4708 u63 63) u127 127),Z555,Z555⟩,⟨(R Z1604 u127 127),Z5468,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6718,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3498,Z7363,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4859 u76 76) u107 107),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1787,Z5588,Z1787,Z1787⟩,⟨(R Z2663 u116 116),(R Z6839 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,(R (R Z7695 u28 28) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4196,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1149 7),Z5015,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),(R Z5719 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),(R Z6980 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4540 u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1389,Z5275,Z1389,Z1389⟩,⟨Z2244,(R (R Z5842 u63 63) u127 127),Z2244,Z2244⟩,⟨(R Z3315 u127 127),(R Z7217 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4739 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1654 u94 94),(R Z5495 u117 117),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6743 u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3593,Z7577,Z3593,Z3593⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z4884 u76 76),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1822,(R Z5613 u117 117),Z1822,Z1822⟩,⟨Z2680,Z6856,Z2680,Z2680⟩,⟨Z3803,(R Z7734 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z4925,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z1848,Z5653,Z1848,Z1848⟩,⟨(R u62 Z2787 62),(R Z6883 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z267,Z4350,Z267,Z267⟩,⟨Z1217,(R Z5052 u117 117),Z1217,Z1217⟩,⟨Z2052,(R (R Z5752 u63 63) u127 127),Z2052,Z2052⟩,⟨Z3018,Z7033,Z3018,Z3018⟩⟩,⟨⟨(R Z464 u26 26),(R Z4604 u107 107),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2268,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2268,Z2268⟩,⟨Z3382,(R Z7263 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1734,Z5536,Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z6806,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7604,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4008 u76 76),Z7793,(R u1 Z36 1)⟩,⟨Z1076,Z4966,Z1076,Z1076⟩,⟨(R u109 Z1908 109),(R Z5677 u107 107),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2857,Z6905,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z317 7),Z4416,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5231 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2151,Z5776,Z2151,Z2151⟩,⟨Z3104,Z7103,Z3104,Z3104⟩⟩,⟨⟨Z503,Z4682,Z503,Z503⟩,⟨(R Z1579 u63 63),(R Z5450 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6499,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3437,Z7326,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z748 71),(R Z4844 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1755,Z5569,Z1755,Z1755⟩,⟨Z2632,Z6823,Z2632,Z2632⟩,⟨Z3708,(R (R Z7647 u28 28) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,Z4064,(R (R Z7846 u104 104) u116 116),Z88⟩,⟨(R u82 Z1121 82),Z4996,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1969,Z5705,Z1969,Z1969⟩,⟨(R Z2900 u64 64),Z6963,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z334,Z4496,Z334,Z334⟩,⟨(R Z1366 u28 28),(R (R Z5257 u63 63) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2185 u122 122),(R Z5804 u107 107),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 Z3193 62),Z7148,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5472 u63 63) u127 127),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2388 126),Z6723,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,Z7371,Z3524,Z3524⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4864 u76 76) u117 117),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1792,Z5595,Z1792,Z1792⟩,⟨Z2668,(R Z6844 u28 28),Z2668,Z2668⟩,⟨Z3760,(R Z7700 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4218 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1165 71),(R (R Z5020 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z5733,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),(R Z6987 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4564,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5282 u107 107),Z1393,Z1393⟩,⟨Z2248,(R Z5847 u117 117),Z2248,Z2248⟩,⟨Z3333,(R Z7225 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4747 u76 76) u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u1 Z1672 1),Z5500,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6752,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3611,Z7584,Z3611,Z3611⟩⟩,⟨⟨Z917,(R Z4889 u76 76),Z917,Z917⟩,⟨Z1826,(R Z5619 u107 107),Z1826,Z1826⟩,⟨(R u20 Z2684 20),(R Z6861 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3824,(R Z7741 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R (R Z7766 u28 28) u116 116),(R u65 Z24 65)⟩,⟨Z1038,Z4934,Z1038,Z1038⟩,⟨(R Z1866 u104 104),(R Z5659 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2809 126),Z6889,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z288,Z4360,Z288,Z288⟩,⟨Z1228,(R (R Z5056 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2056,(R (R Z5757 u107 107) u117 117),Z2056,Z2056⟩,⟨(R u57 Z3032 57),Z7042,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,(R (R (R Z4619 u63 63) u107 107) u127 127),Z473,Z473⟩,⟨(R u62 Z1510 62),Z5418,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2285,(R Z5869 u117 117),Z2285,Z2285⟩,⟨Z3388,Z7268,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1739,Z5545,Z1739,Z1739⟩,⟨(R Z2582 u18 18),Z6811,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3663,(R Z7616 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4024 u76 76),(R Z7801 u116 116),(R u1 Z42 1)⟩,⟨(R Z1099 u18 18),Z4977,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z1928,(R (R Z5692 u63 63) u127 127),Z1928,Z1928⟩,⟨(R Z2874 u117 117),(R Z6912 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4424,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),Z5235,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2161,Z5780,Z2161,Z2161⟩,⟨(R (R Z3119 u116 116) u122 122),Z7119,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z519,(R (R Z4691 u63 63) u127 127),Z519,Z519⟩,⟨Z1584,(R Z5455 u107 107),Z1584,Z1584⟩,⟨Z2348,(R Z6557 u28 28),Z2348,Z2348⟩,⟨Z3446,Z7334,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z788 80),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1759,Z5574,Z1759,Z1759⟩,⟨Z2655,(R Z6829 u28 28),Z2655,Z2655⟩,⟨Z3715,Z7672,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4108 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5001 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u104 104),Z5710,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2913,(R Z6969 u116 116),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z340 7),Z4508,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,(R Z5264 u117 117),Z1375,Z1375⟩,⟨Z2194,(R (R (R Z5810 u63 63) u107 107) u127 127),Z2194,Z2194⟩,⟨(R u126 Z3207 126),(R Z7156 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z605,(R (R Z4727 u63 63) u127 127),Z605,Z605⟩,⟨(R u80 Z1638 80),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 Z2394 126),Z6728,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3531,(R (R Z7390 u104 104) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4869 u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1814,Z5603,Z1814,Z1814⟩,⟨Z2672,Z6848,Z2672,Z2672⟩,⟨Z3775,(R Z7710 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4249 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5027 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R Z5739 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4576 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1433 90),(R Z5294 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2252,(R (R Z5852 u63 63) u127 127),Z2252,Z2252⟩,⟨Z3341,(R Z7246 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z661,(R Z4772 u76 76),Z661,Z661⟩,⟨(R u65 Z1695 65),Z5506,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2487 80),Z6757,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3616,(R Z7589 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z943,(R (R (R Z4893 u63 63) u76 76) u127 127),Z943,Z943⟩,⟨Z1830,Z5636,Z1830,Z1830⟩,⟨Z2735,Z6866,Z2735,Z2735⟩,⟨Z3828,(R Z7745 u28 28),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R Z7751 u28 28),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1835,(R (R Z5642 u63 63) u127 127),Z1835,Z1835⟩,⟨Z2772,(R Z6872 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4326,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1193 20),Z5040,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2035,Z5744,Z2035,Z2035⟩,⟨(R u121 Z2961 121),Z7005,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4586 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1470,Z5301,Z1470,Z1470⟩,⟨Z2257,(R Z5857 u117 117),Z2257,Z2257⟩,⟨Z3359,(R Z7253 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z679 80),(R Z4781 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1704 65),Z5519,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R Z6762 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3632,(R Z7594 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,Z7772,(R u65 Z29 65)⟩,⟨Z1054,(R Z4957 u107 107),Z1054,Z1054⟩,⟨Z1871,Z5666,Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z6894,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z294,(R (R Z4368 u63 63) u127 127),Z294,Z294⟩,⟨(R Z1233 u84 84),Z5216,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5769,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z3059 121),Z7056,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4668,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1554,(R (R Z5430 u63 63) u127 127),Z1554,Z1554⟩,⟨(R Z2294 u76 76),Z6127,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3420,(R (R Z7285 u104 104) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z4835 u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1746,(R (R Z5550 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u82 Z2596 82),(R Z6816 u116 116),(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3675,(R Z7633 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4038 u76 76),(R Z7823 u104 104),(R u65 Z65 65)⟩,⟨Z1105,(R Z4987 u117 117),Z1105,Z1105⟩,⟨Z1950,(R (R Z5697 u63 63) u127 127),Z1950,Z1950⟩,⟨Z2884,Z6925,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4467 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5244,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2169,Z5786,Z2169,Z2169⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7134 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z545 u107 107),Z4704,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1601 u127 127),(R Z5464 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 Z2367 62),Z6713,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3454,(R Z7348 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z804 80),(R Z4856 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1764,(R (R Z5585 u63 63) u127 127),Z1764,Z1764⟩,⟨(R Z2660 u116 116),Z6836,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3732,(R Z7690 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4119 u63 63) u127 127),Z141,Z141⟩,⟨(R u7 Z1145 7),Z5009,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z5715,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6976,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4532,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1386,Z5271,Z1386,Z1386⟩,⟨Z2213,(R (R (R Z5816 u63 63) u107 107) u127 127),Z2213,Z2213⟩,⟨(R u126 Z3304 126),Z7179,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z628,(R (R Z4732 u63 63) u127 127),Z628,Z628⟩,⟨Z1650,Z5492,Z1650,Z1650⟩,⟨(R Z2426 u63 63),(R Z6738 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3579,Z7569,Z3579,Z3579⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z4874 u76 76) u107 107),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1819,(R Z5608 u107 107),Z1819,Z1819⟩,⟨Z2677,Z6853,Z2677,Z2677⟩,⟨Z3783,(R Z7730 u116 116),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R (R Z7757 u28 28) u116 116),(R u1 Z16 1)⟩,⟨(R u20 Z977 20),Z4922,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1839,Z5650,Z1839,Z1839⟩,⟨(R u62 Z2781 62),Z6878,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z262,(R Z4334 u107 107),Z262,Z262⟩,⟨(R u20 Z1200 20),Z5048,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2044,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2044,Z2044⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7023,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z458,(R Z4598 u107 107),Z458,Z458⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5306 u63 63) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2261,(R (R Z5861 u63 63) u127 127),Z2261,Z2261⟩,⟨Z3376,Z7258,Z3376,Z3376⟩⟩,⟨⟨Z687,(R (R Z4804 u76 76) u107 107),Z687,Z687⟩,⟨Z1724,(R (R Z5531 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u121 Z2541 121),Z6772,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3642,Z7599,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3990 u76 76),(R (R Z7789 u104 104) u116 116),(R u65 Z33 65)⟩,⟨(R Z1073 u117 117),Z4963,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1897 u45 45),(R (R Z5671 u63 63) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2832,(R Z6899 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z302 7),(R Z4408 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5222,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5773 u63 63) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7097 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z496,(R Z4677 u117 117),Z496,Z496⟩,⟨Z1559,Z5443,Z1559,Z1559⟩,⟨(R u109 Z2336 109),(R Z6493 u28 28),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3427,(R Z7322 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4840 u76 76) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1752,Z5566,Z1752,Z1752⟩,⟨Z2619,Z6820,Z2619,Z2619⟩,⟨Z3691,(R Z7641 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7830 u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1112,Z4992,Z1112,Z1112⟩,⟨Z1959,(R Z5702 u117 117),Z1959,Z1959⟩,⟨Z2891,Z6960,Z2891,Z2891⟩⟩,⟨⟨(R u71 Z331 71),Z4486,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R Z5249 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2177,(R Z5800 u107 107),Z2177,Z2177⟩,⟨(R u62 Z3189 62),Z7144,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z561,(R Z4710 u117 117),Z561,Z561⟩,⟨(R Z1605 u127 127),(R Z5469 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6719,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3501,Z7364,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z4861 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1788,(R Z5589 u107 107),Z1788,Z1788⟩,⟨(R Z2664 u116 116),(R Z6840 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3757,(R Z7696 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z163,Z4200,Z163,Z163⟩,⟨(R u71 Z1158 71),(R Z5017 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z5723 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),(R Z6982 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,Z4548,Z387,Z387⟩,⟨Z1390,(R (R Z5276 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2245,(R Z5843 u117 117),Z2245,Z2245⟩,⟨Z3319,Z7218,Z3319,Z3319⟩⟩,⟨⟨(R u109 Z635 109),(R Z4741 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1659,Z5496,Z1659,Z1659⟩,⟨Z2454,Z6745,Z2454,Z2454⟩,⟨Z3594,(R Z7578 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z4886 u76 76),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1823,Z5614,Z1823,Z1823⟩,⟨(R u20 Z2681 20),Z6857,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3805,(R (R Z7736 u28 28) u104 104),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R Z7762 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R Z4928 u107 107),(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨Z1853,(R Z5654 u107 107),Z1853,Z1853⟩,⟨(R u62 Z2789 62),Z6884,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z268,Z4352,Z268,Z268⟩,⟨Z1222,(R (R (R Z5053 u63 63) u117 117) u127 127),Z1222,Z1222⟩,⟨Z2053,(R Z5754 u107 107),Z2053,Z2053⟩,⟨(R u57 Z3020 57),Z7037,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4610 u107 107),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R Z1499 u125 125),Z5310,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2279,Z5866,Z2279,Z2279⟩,⟨Z3384,Z7264,Z3384,Z3384⟩⟩,⟨⟨(R Z703 u94 94),(R Z4816 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1735,(R Z5538 u117 117),Z1735,Z1735⟩,⟨(R Z2556 u117 117),Z6807,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3651,Z7612,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4012 u76 76),(R Z7796 u116 116),(R u1 Z37 1)⟩,⟨Z1079,Z4967,Z1079,Z1079⟩,⟨(R Z1920 u117 117),(R Z5678 u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2858,(R Z6907 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4418 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),Z5232,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2157,Z5777,Z2157,Z2157⟩,⟨Z3107,(R Z7105 u116 116),Z3107,Z3107⟩⟩,⟨⟨Z514,Z4684,Z514,Z514⟩,⟨Z1580,Z5452,Z1580,Z1580⟩,⟨(R (R u109 Z2345 109) u125 125),Z6519,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3439,(R Z7327 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4845 u76 76) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1756,Z5570,Z1756,Z1756⟩,⟨Z2635,Z6825,Z2635,Z2635⟩,⟨Z3710,(R Z7648 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4086 u107 107),(R Z7849 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),Z4997,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1971 u104 104),(R (R Z5706 u63 63) u127 127),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2902 u64 64),Z6964,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4500 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,Z5258,Z1372,Z1372⟩,⟨(R Z2186 u122 122),(R Z5805 u107 107),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7150 u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5475 u107 107),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2390 126),Z6724,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3527,(R Z7378 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4865 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1794,(R (R Z5597 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2669,(R Z6845 u28 28),Z2669,Z2669⟩,⟨Z3762,Z7701,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4237 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1167 71),(R Z5022 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),(R Z5734 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),(R Z6990 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4566,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 Z1421 90),(R Z5283 u107 107),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2249,(R Z5848 u117 117),Z2249,Z2249⟩,⟨Z3335,(R Z7228 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z646,(R Z4748 u76 76),Z646,Z646⟩,⟨(R u65 Z1689 65),(R (R Z5502 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6753,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3613,Z7585,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z4890 u76 76) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1827,(R Z5622 u107 107),Z1827,Z1827⟩,⟨(R u20 Z2685 20),Z6863,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3825,(R Z7742 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R Z7767 u28 28),(R u65 Z25 65)⟩,⟨Z1041,Z4935,Z1041,Z1041⟩,⟨(R (R Z1867 u104 104) u116 116),Z5661,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u126 Z2812 126),Z6890,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z289,Z4362,Z289,Z289⟩,⟨(R Z1229 u84 84),Z5208,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,(R Z5758 u107 107),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z7043 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1515 62),Z5421,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3390,(R Z7270 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),(R Z4826 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1740,Z5546,Z1740,Z1740⟩,⟨(R Z2584 u18 18),Z6812,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3665,Z7617,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4026 u76 76),(R Z7808 u104 104),(R u1 Z44 1)⟩,⟨Z1100,(R (R Z4978 u63 63) u127 127),Z1100,Z1100⟩,⟨Z1931,Z5693,Z1931,Z1931⟩,⟨(R (R Z2875 u117 117) u127 127),Z6919,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4452,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),Z5237,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2162,Z5781,Z2162,Z2162⟩,⟨(R Z3120 u122 122),Z7124,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z531,(R (R Z4692 u63 63) u127 127),Z531,Z531⟩,⟨Z1585,Z5457,Z1585,Z1585⟩,⟨(R u62 Z2360 62),(R Z6559 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3447,Z7335,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z794 80),(R Z4849 u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1760,(R (R Z5576 u63 63) u127 127),Z1760,Z1760⟩,⟨Z2656,Z6830,Z2656,Z2656⟩,⟨Z3716,(R Z7676 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4110,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),Z5002,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1975,Z5711,Z1975,Z1975⟩,⟨(R (R Z2925 u104 104) u116 116),Z6971,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4510 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1377,Z5265,Z1377,Z1377⟩,⟨Z2196,(R (R Z5811 u107 107) u117 117),Z2196,Z2196⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7158 u104 104),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z620,(R (R Z4728 u63 63) u127 127),Z620,Z620⟩,⟨(R u80 Z1640 80),Z5488,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2401,(R Z6729 u116 116),Z2401,Z2401⟩,⟨Z3534,(R Z7391 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4870 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1815 u107 107),(R Z5604 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u20 Z2673 20),Z6849,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3776,(R Z7716 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z5740,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),(R Z6997 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4578,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5296,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2253,(R Z5853 u117 117),Z2253,Z2253⟩,⟨Z3351,(R Z7248 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z669,(R Z4774 u76 76),Z669,Z669⟩,⟨(R u65 Z1698 65),(R (R Z5507 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u80 Z2493 80),Z6758,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3617,(R Z7590 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z958,(R Z4895 u76 76),Z958,Z958⟩,⟨Z1831,(R (R Z5637 u63 63) u127 127),Z1831,Z1831⟩,⟨Z2740,(R Z6867 u116 116),Z2740,Z2740⟩,⟨Z3829,(R (R Z7746 u28 28) u116 116),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R (R Z7752 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),(R Z4901 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1836,(R (R Z5646 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u62 Z2774 62),(R Z6874 u104 104),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4328,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1195 20),(R (R Z5041 u63 63) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2036,(R (R Z5746 u63 63) u127 127),Z2036,Z2036⟩,⟨(R u121 Z2962 121),Z7010,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,(R (R Z4587 u63 63) u127 127),Z436,Z436⟩,⟨Z1471,(R (R Z5302 u63 63) u127 127),Z1471,Z1471⟩,⟨Z2258,(R Z5858 u117 117),Z2258,Z2258⟩,⟨Z3372,(R Z7254 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z680 80),(R Z4782 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1706,(R (R Z5520 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u57 Z2512 57),Z6767,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,(R (R Z7595 u28 28) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R Z7774 u116 116),(R u65 Z30 65)⟩,⟨Z1060,Z4959,Z1060,Z1060⟩,⟨(R Z1893 u45 45),Z5667,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2821 u117 117),Z6895,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z295,Z4376,Z295,Z295⟩,⟨(R Z1234 u84 84),(R Z5218 u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2117 121),(R Z5770 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7062,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4670 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1555,Z5431,Z1555,Z1555⟩,⟨(R u109 Z2323 109),Z6191,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,(R Z7288 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1749,(R Z5556 u107 107),Z1749,Z1749⟩,⟨(R u82 Z2605 82),Z6817,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3677,Z7634,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4040 u76 76),(R Z7824 u104 104),(R u65 Z66 65)⟩,⟨Z1106,Z4989,Z1106,Z1106⟩,⟨Z1955,Z5699,Z1955,Z1955⟩,⟨Z2885,Z6926,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4468 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨Z2171,(R (R Z5787 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u62 Z3181 62),(R (R Z7135 u28 28) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z548,(R (R Z4706 u63 63) u127 127),Z548,Z548⟩,⟨(R Z1602 u127 127),Z5466,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 Z2368 62),Z6714,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3456,(R Z7356 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4857 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1765,(R (R Z5586 u63 63) u127 127),Z1765,Z1765⟩,⟨(R Z2661 u116 116),(R Z6837 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3750,(R Z7691 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4120 u63 63) u127 127),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1146 7),(R (R Z5011 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6978,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4536,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1387,(R Z5273 u117 117),Z1387,Z1387⟩,⟨Z2242,(R Z5839 u117 117),Z2242,Z2242⟩,⟨(R u126 Z3305 126),Z7185,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4734 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u80 Z1651 80),(R (R Z5493 u63 63) u127 127),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2427 u45 45) u63 63),Z6739,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3589,Z7571,Z3589,Z3589⟩⟩,⟨⟨(R u82 Z897 82),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1820,Z5610,Z1820,Z1820⟩,⟨Z2678,(R Z6854 u116 116),Z2678,Z2678⟩,⟨Z3784,(R Z7732 u116 116),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R (R Z7759 u28 28) u104 104),(R u1 Z18 1)⟩,⟨(R u20 Z980 20),Z4923,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1844,(R (R Z5651 u63 63) u127 127),Z1844,Z1844⟩,⟨(R u62 Z2783 62),(R Z6879 u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z263,Z4344,Z263,Z263⟩,⟨Z1210,(R (R Z5050 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2046,Z5750,Z2046,Z2046⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7026,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4600 u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5307 u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2262,(R (R Z5862 u63 63) u127 127),Z2262,Z2262⟩,⟨Z3378,Z7261,Z3378,Z3378⟩⟩,⟨⟨(R u80 Z689 80),(R Z4807 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1726,Z5532,Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z6773,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3644,Z7601,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3991 u76 76),(R Z7790 u104 104),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),Z4964,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u109 Z1899 109),(R Z5673 u107 107),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2850 u63 63),Z6900,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4411,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5223,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨(R (R Z3094 u28 28) u64 64),Z7100,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z499,(R Z4679 u117 117),Z499,Z499⟩,⟨Z1564,Z5444,Z1564,Z1564⟩,⟨(R u109 Z2339 109),(R Z6495 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3430,Z7323,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),(R Z4842 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1753,Z5567,Z1753,Z1753⟩,⟨Z2620,Z6821,Z2620,Z2620⟩,⟨Z3696,(R Z7644 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7838 u116 116),(R u65 Z70 65)⟩,⟨(R u82 Z1114 82),(R Z4993 u107 107),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1960,(R Z5703 u117 117),Z1960,Z1960⟩,⟨Z2897,(R Z6961 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z332 71),Z4490,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z5254 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2180,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2180,Z2180⟩,⟨(R u62 Z3191 62),Z7146,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4712 u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1606,Z5470,Z1606,Z1606⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6720,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3512,Z7366,Z3512,Z3512⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4862 u76 76),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1790,Z5592,Z1790,Z1790⟩,⟨Z2665,(R Z6841 u28 28),Z2665,Z2665⟩,⟨Z3758,Z7697,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z180,Z4206,Z180,Z180⟩,⟨(R u71 Z1161 71),Z5018,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z6983,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4551 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z5278 u107 107),Z1391,Z1391⟩,⟨Z2246,Z5844,Z2246,Z2246⟩,⟨Z3321,Z7223,Z3321,Z3321⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4742 u76 76) u107 107),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u1 Z1663 1),Z5497,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z6746 u116 116),Z2459,Z2459⟩,⟨Z3609,Z7579,Z3609,Z3609⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z4887 u76 76),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1824,(R (R Z5616 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u20 Z2682 20),(R Z6858 u104 104),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3806,(R Z7737 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7763 u28 28),(R u65 Z22 65)⟩,⟨Z1023,Z4931,Z1023,Z1023⟩,⟨Z1859,Z5656,Z1859,Z1859⟩,⟨(R u62 Z2790 62),Z6885,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z269,(R Z4356 u117 117),Z269,Z269⟩,⟨Z1223,Z5054,Z1223,Z1223⟩,⟨Z2054,(R Z5755 u107 107),Z2054,Z2054⟩,⟨(R u57 Z3021 57),Z7040,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4614 u107 107),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u62 Z1504 62),(R (R Z5311 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2280,(R (R Z5867 u63 63) u127 127),Z2280,Z2280⟩,⟨Z3385,Z7266,Z3385,Z3385⟩⟩,⟨⟨Z705,(R Z4819 u76 76),Z705,Z705⟩,⟨Z1736,(R (R Z5541 u63 63) u127 127),Z1736,Z1736⟩,⟨Z2560,(R Z6808 u28 28),Z2560,Z2560⟩,⟨Z3653,(R Z7613 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4014 u76 76) u107 107),(R Z7798 u104 104),(R u1 Z39 1)⟩,⟨Z1084,(R Z4975 u117 117),Z1084,Z1084⟩,⟨Z1924,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1924,Z1924⟩,⟨(R (R Z2872 u117 117) u127 127),Z6909,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4419 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),Z5233,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2159,(R (R Z5778 u63 63) u127 127),Z2159,Z2159⟩,⟨Z3116,Z7107,Z3116,Z3116⟩⟩,⟨⟨Z515,Z4686,Z515,Z515⟩,⟨Z1581,(R (R Z5453 u63 63) u127 127),Z1581,Z1581⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6527 u116 116),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3441,Z7332,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z751 71),(R Z4846 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1757,(R (R Z5571 u63 63) u127 127),Z1757,Z1757⟩,⟨Z2651,Z6826,Z2651,Z2651⟩,⟨Z3712,(R (R Z7650 u28 28) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4100,(R Z7851 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z4999,Z1129,Z1129⟩,⟨(R Z1972 u104 104),(R (R Z5707 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2904 u64 64),Z6965,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4502,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,Z5261,Z1373,Z1373⟩,⟨(R Z2187 u122 122),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3201 126),(R Z7153 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z599,Z4722,Z599,Z599⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5477 u107 107) u117 117),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2391 126),Z6725,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3528,(R Z7383 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4866 u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1797,(R Z5599 u107 107),Z1797,Z1797⟩,⟨(R u20 Z2670 20),(R (R Z6846 u28 28) u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3763,(R Z7703 u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4239 u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1169 71),(R Z5023 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z5735,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z6993 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4570,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1424 90),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2250,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2250,Z2250⟩,⟨Z3337,Z7239,Z3337,Z3337⟩⟩,⟨⟨Z652,(R Z4749 u76 76),Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5503 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6754 u28 28),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3614,(R Z7586 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u20 Z922 20),(R Z4891 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1828,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1828,Z1828⟩,⟨(R u20 Z2686 20),(R Z6864 u104 104),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3826,(R (R Z7743 u28 28) u104 104),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R (R Z7768 u28 28) u116 116),(R u65 Z26 65)⟩,⟨Z1044,(R (R Z4936 u63 63) u127 127),Z1044,Z1044⟩,⟨(R Z1868 u116 116),(R (R Z5662 u63 63) u127 127),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z2813 126),(R Z6891 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z291,Z4364,Z291,Z291⟩,⟨(R Z1230 u84 84),Z5209,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u57 Z2086 57),(R Z5759 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),Z7044,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4654,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1516 62),Z5424,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3412,Z7275,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),(R Z4828 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1741,(R Z5547 u117 117),Z1741,Z1741⟩,⟨(R Z2585 u18 18),(R Z6813 u104 104),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3668,Z7622,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4028 u76 76),(R (R Z7810 u104 104) u116 116),(R u65 Z62 65)⟩,⟨(R Z1101 u18 18),Z4979,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1937,(R Z5694 u117 117),Z1937,Z1937⟩,⟨(R Z2876 u127 127),Z6920,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4459,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5238 u107 107),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2164,(R (R Z5782 u63 63) u127 127),Z2164,Z2164⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7126 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4696 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1590,Z5458,Z1590,Z1590⟩,⟨(R u62 Z2362 62),(R Z6595 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3449,(R Z7338 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z4850 u76 76) u107 107),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1761,Z5578,Z1761,Z1761⟩,⟨Z2657,Z6832,Z2657,Z2657⟩,⟨Z3722,(R Z7683 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4112,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),Z5005,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u104 104),Z5712,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2926 u116 116),(R Z6972 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4516,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,Z5266,Z1378,Z1378⟩,⟨Z2198,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z2198,Z2198⟩,⟨(R u126 Z3301 126),(R (R Z7165 u104 104) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4729 u63 63) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1641,Z5489,Z1641,Z1641⟩,⟨Z2408,Z6731,Z2408,Z2408⟩,⟨Z3572,(R Z7393 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4871 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1816 u107 107),Z5605,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2674,Z6850,Z2674,Z2674⟩,⟨Z3778,(R Z7723 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4252 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z5036,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z5741,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),(R Z6998 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4580,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5297 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2254,Z5854,Z2254,Z2254⟩,⟨Z3352,(R Z7249 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z675 u16 16),(R Z4777 u76 76),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u65 Z1700 65),(R (R Z5508 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u80 Z2499 80),(R Z6759 u104 104),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3618,(R Z7591 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z961,(R Z4896 u76 76),Z961,Z961⟩,⟨Z1832,(R Z5639 u117 117),Z1832,Z1832⟩,⟨Z2741,Z6868,Z2741,Z2741⟩,⟨Z3830,(R Z7747 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33055 ok33055)
