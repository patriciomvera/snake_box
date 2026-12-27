import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s36606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 882806692369694746) (lf 57349)) (node (lf 126456052375686) (lf 963856087936090140) (lf 126456052375686) (lf 126456052375686)) (node (lf 99740291233317385788735498) (lf 8486484164185122619456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 59930162520133) (lf 891787497707831304) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 900799099506311300) (lf 3359079) (lf 7305793448880598712356) (lf 900799099506311300)) (node (lf 12886352044) (lf 128649974464552) (lf 12886352044) (lf 12886352044)) (node (lf 15101206673) (lf 9150639020528540401750) (lf 15101206673) (lf 15101206673)) (node (lf 61030076604459) (lf 936849886690279432) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403111059) (lf 94567328481320) (lf 111063426596938) (lf 10403111059)) (node (lf 105565935550622) (lf 8633977040986658373676) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332287348821) (lf 138001997414420) (lf 53332287348821) (lf 53332287348821)) (node (lf 974951) (lf 7231871351402665394188) (lf 974951) (lf 974951))) (node (node (lf 2214846487) (lf 14362001419) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 125356540198966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843421) (lf 138001461362730) (lf 1843421) (lf 1843421)) (node (lf 3383707) (lf 891820483057057812) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335429) (lf 3195205) (lf 882796790993436704) (lf 1335429)) (node (lf 58827831894059) (lf 7822320292945868685340) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832722061) (lf 8265096218100487585864) (lf 14832722061) (lf 14832722061)) (node (lf 1892455) (lf 693629111553441800) (lf 1892455) (lf 1892455))) (node (node (lf 11611021453) (lf 3539315) (lf 972878685722574886) (lf 11611021453)) (node (lf 1507506) (lf 1008923970718318632) (lf 1507506) (lf 1507506)) (node (lf 14430134467) (lf 128657893703776) (lf 14430134467) (lf 14430134467)) (node (lf 7315742821) (lf 7453376393276635529224) (lf 7315742821) (lf 7315742821))) (node (node (lf 14429642899) (lf 864785690750451723) (lf 1044943977549987910) (lf 14429642899)) (node (lf 4765294659) (lf 125355869110316) (lf 4765294659) (lf 4765294659)) (node (lf 123709622509769) (lf 1130525562327777302) (lf 123709622509769) (lf 123709622509769)) (node (lf 1693419988130267224) (lf 1044939576550686732) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 53330676293649) (lf 15033171979) (lf 53330676293649) (lf 53330676293649)) (node (lf 40136939708425) (lf 1117002666804314170) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025195735) (lf 16845881528) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293455) (lf 1044957166320730132) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 130854232637472) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 117658213859356) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436465227) (lf 9150611991234194735176) (lf 5436465227) (lf 5436465227)) (node (lf 9076870068535266394310) (lf 972852292208558088) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1187975) (lf 3506557) (lf 8191291208715307974694) (lf 1187975)) (node (lf 105015642841239) (lf 15704342568) (lf 105015642841239) (lf 105015642841239)) (node (lf 120960776315090) (lf 1130494775062216712) (lf 120960776315090) (lf 120960776315090)) (node (lf 131407411994831) (lf 8781695088973470040072) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 50029725442067) (lf 12214255627) (lf 999906882167226436) (lf 50029725442067)) (node (lf 46734143692805) (lf 8265006136212335362102) (lf 46734143692805) (lf 46734143692805)) (node (lf 9150593986187843240136) (lf 137999849668640) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 892989) (lf 101165404733460) (lf 892989) (lf 892989))) (node (node (lf 11476983971) (lf 16643981323) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745161) (lf 1117012562409111610) (lf 57730333745161) (lf 57730333745161)) (node (lf 53332690018337) (lf 1130512371275055172) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 7674611229068567592982) (lf 3277083) (lf 3277083)))) (node (node (node (lf 188423) (lf 3539291) (lf 999913472794427424) (lf 188423)) (node (lf 1062946280693858444) (lf 128653330300956) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 13282196222757367775272) (lf 8191102041038283653128) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5435957257) (lf 819740903416971292) (lf 936849889374634032) (lf 5435957257)) (node (lf 16711688377) (lf 1008900880973905964) (lf 16711688377) (lf 16711688377)) (node (lf 135804653084887) (lf 1130494775330652172) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 7305604284502109274124) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 963880277192015879) (lf 7969930296323065118788) (lf 18143888236565)) (node (lf 117111478853765) (lf 116560447045686) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224371956933029609626) (lf 138001461313572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303889002688) (lf 101166210138132) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 125905692565637) (lf 8412490002516081475612) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107668906181) (lf 109964048269376) (lf 128107668906181) (lf 128107668906181)) (node (lf 1153045214564909264) (lf 6051162634893771505672) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326247) (lf 7969885235038023893014) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548869) (lf 3440955) (lf 7305793443383040573466) (lf 548869)) (node (lf 26940786663433) (lf 1053928081825677340) (lf 26940786663433) (lf 26940786663433)) (node (lf 14698504387) (lf 8634085138372831739968) (lf 14698504387) (lf 14698504387)) (node (lf 107598678076771388835266596) (lf 999873890375335944) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 352267) (lf 3391851) (lf 8560181053094384680996) (lf 352267)) (node (lf 105564995944592) (lf 1026926274868150312) (lf 105564995944592) (lf 105564995944592)) (node (lf 5839167571) (lf 123159932829786) (lf 5839167571) (lf 5839167571)) (node (lf 13355929156955920744490) (lf 882809989696618504) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 945853788618670227) (lf 116557292929064) (lf 127556101013608) (lf 945853788618670227)) (node (lf 175926223011888) (lf 116559775957036) (lf 175926223011888) (lf 175926223011888)) (node (lf 66526963769431) (lf 1130488178931875862) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 8191102043237306908684) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375596055) (lf 1008926169741606923) (lf 6375596055) (lf 6375596055)) (node (lf 127007486189767) (lf 900825483422728250) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810589) (lf 1130517867088445482) (lf 1810589) (lf 1810589)) (node (lf 3260681) (lf 909835981346619412) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3211591) (lf 891806189405683744) (lf 1335431)) (node (lf 129204227498147) (lf 8633977032190565351452) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027366541) (lf 8265105225299742343240) (lf 14027366541) (lf 14027366541)) (node (lf 61029808136231) (lf 7305604282303086018568) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11611119757) (lf 3424633) (lf 891817190964641830) (lf 11611119757)) (node (lf 30239992635415) (lf 1008926169741606952) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 128658162139236) (lf 1744981) (lf 1744981)) (node (lf 15906726117) (lf 8560181037701221892104) (lf 15906726117) (lf 15906726117))) (node (node (lf 12416376969) (lf 11543085063) (lf 1044946176573243466) (lf 12416376969)) (node (lf 13624713411) (lf 9150638997438796218412) (lf 13624713411) (lf 13624713411)) (node (lf 14564384969) (lf 1130493676758532122) (lf 14564384969) (lf 14564384969)) (node (lf 141303956185273) (lf 7969885229540465754124) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1335331) (lf 15301640199) (lf 1335331) (lf 1335331)) (node (lf 57730333745223) (lf 1026937269984591930) (lf 57730333745223) (lf 57730333745223)) (node (lf 123710025162911) (lf 138003206307928) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227925) (lf 101165136347158) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 118760007204896) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 8634058096983858167836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302214727) (lf 8265105231896812109908) (lf 5302214727) (lf 5302214727)) (node (lf 9076870068535266164902) (lf 828752500516749320) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695883) (lf 3408255) (lf 855780697632538666) (lf 1695883)) (node (lf 9076626847213796245654) (lf 7379517379178834346028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 138001461084168) (lf 1761367) (lf 1761367)) (node (lf 16040935630) (lf 104463000043532) (lf 16040935630) (lf 16040935630))) (node (node (lf 50031738707987) (lf 128652189450298) (lf 1044943977952641094) (lf 50031738707987)) (node (lf 11953940559313576148996) (lf 9150449851752004452406) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 52232909840411) (lf 16845881376) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056429) (lf 999883785980035092) (lf 2056429) (lf 2056429))) (node (node (lf 15235113123) (lf 963856087935942684) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125765) (lf 1117015860944044090) (lf 119310502125765) (lf 119310502125765)) (node (lf 12986944728738600517664) (lf 1130525565549002822) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211553) (lf 104465953898518) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1237127) (lf 3318163) (lf 828753601907441700) (lf 1237127)) (node (lf 3154468903) (lf 954863182198259752) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 128657088397396) (lf 1712209) (lf 1712209)) (node (lf 136904835899593) (lf 7305676339897124077576) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9731940489) (lf 963856091224653852) (lf 7305793455477668479024) (lf 9731940489)) (node (lf 1414163272302936090) (lf 1116987273641410604) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 122609976631495) (lf 138001461116940) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 101164465258508) (lf 2056371) (lf 2056371))) (node (node (lf 18143888187405) (lf 13422911560) (lf 8560226107782356140102) (lf 18143888187405)) (node (lf 15369543813) (lf 8412679167994082541622) (lf 15369543813) (lf 15369543813)) (node (lf 6510321755) (lf 1130500274633703462) (lf 6510321755) (lf 6510321755)) (node (lf 3219847) (lf 999890383049900052) (lf 3219847) (lf 3219847))) (node (node (lf 30239321546787) (lf 819740897981153308) (lf 30239321546787) (lf 30239321546787)) (node (lf 119311039013001) (lf 8265096213702441074752) (lf 119311039013001) (lf 119311039013001)) (node (lf 7181475939) (lf 7305541231908302716936) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 8191291199919214952470) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 8191246166121964421146) (lf 548875)) (node (lf 57727649128485) (lf 7822284264148849655836) (lf 57727649128485) (lf 57727649128485)) (node (lf 8634058124478159274122) (lf 8634103152771341254720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130307766132933) (lf 6051207670890045292552) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1400971) (lf 3195245) (lf 7305703377987562766374) (lf 1400971)) (node (lf 3691405331) (lf 13422362664) (lf 3691405331) (lf 3691405331)) (node (lf 6107619411) (lf 8634112174264247173210) (lf 6107619411) (lf 6107619411)) (node (lf 131407411765419) (lf 1044939576282251272) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10182981046450943836164) (lf 125353654517800) (lf 936856486981271620) (lf 10182981046450943836164)) (node (lf 106115691389105) (lf 9150548925446248644652) (lf 106115691389105) (lf 106115691389105)) (node (lf 66526426865737) (lf 1130496975025029142) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577781975) (lf 7231916387398939181068) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819095703) (lf 1053962166686400523) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 1008911876090232890) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510338139) (lf 138001461411888) (lf 6510338139) (lf 6510338139)) (node (lf 3195149) (lf 1044943972181000212) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3342663) (lf 882802288551657504) (lf 1597579)) (node (lf 1053936882281627786) (lf 8043735265026314502172) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906414733) (lf 8412697192288196706376) (lf 15906414733) (lf 15906414733)) (node (lf 128108608643271) (lf 747672307484590088) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385035) (lf 3539321) (lf 7674728331454972461094) (lf 385035)) (node (lf 1396180759362289686) (lf 14630469672) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 48933972254741) (lf 136354877866086) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906676909) (lf 8560199052099731406856) (lf 15906676909) (lf 15906676909))) (node (node (lf 12349259912) (lf 864791188308672523) (lf 1071971072872398928) (lf 12349259912)) (node (lf 14161600707) (lf 954863182198292534) (lf 14161600707) (lf 14161600707)) (node (lf 15101272277) (lf 138001058578458) (lf 15101272277) (lf 15101272277)) (node (lf 1153058410315186360) (lf 8560226075896518934540) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6644080675) (lf 1053968765970890854) (lf 6644080675) (lf 6644080675)) (node (lf 57729796874309) (lf 1026938369496236090) (lf 57729796874309) (lf 57729796874309)) (node (lf 8265145767599913156766) (lf 138001998397510) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3211543) (lf 7305649325995941199894) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9463472261) (lf 3408215) (lf 891820483057057824) (lf 9463472261)) (node (lf 130303739125925) (lf 8486511165991677591580) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 9150548947436481200212) (lf 7449731143) (lf 7449731143)) (node (lf 57731273498697) (lf 7674584199774221926408) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 927828394321723526) (lf 85771235328007) (lf 909831589742592042) (lf 927828394321723526)) (node (lf 1515703) (lf 8412535047308448284716) (lf 1515703) (lf 1515703)) (node (lf 48934106488855) (lf 1130517864806744072) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 972854491231715340) (lf 974931) (lf 974931))) (node (node (lf 120407060603027) (lf 954868679756480523) (lf 999917877283504216) (lf 120407060603027)) (node (lf 125907571876035) (lf 8265042165009354391606) (lf 125907571876035) (lf 125907571876035)) (node (lf 12765561280206010400794) (lf 138002668584992) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1941725) (lf 118753161642004) (lf 1941725) (lf 1941725))) (node (node (lf 10773096719422698307588) (lf 10469310492) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107132035271) (lf 15435874362) (lf 128107132035271) (lf 128107132035271)) (node (lf 123710025179345) (lf 1130525565817438282) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178789) (lf 1071957876451164182) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134925950981) (lf 3490145) (lf 828759099465662500) (lf 40134925950981)) (node (lf 26941189365801) (lf 1053942375476805672) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513254010252492816) (lf 8634058128869695373398) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1117020816129425608) (lf 7231916385199915925512) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14026940553) (lf 1008892087498440732) (lf 7969885249331675054128) (lf 14026940553)) (node (lf 4094124077) (lf 8043645201829859950636) (lf 4094124077) (lf 4094124077)) (node (lf 135804116066455) (lf 1130517865075179532) (lf 135804116066455) (lf 135804116066455)) (node (lf 1126035161941164210) (lf 972854491231813644) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 121506572230797) (lf 981902375571374166) (lf 8781650087062056714310) (lf 121506572230797)) (node (lf 47833655337027) (lf 8412697182392592056374) (lf 47833655337027) (lf 47833655337027)) (node (lf 6510321693) (lf 1130512369261789222) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 909823886718533652) (lf 3285391) (lf 3285391))) (node (node (lf 88858040197222780681601030) (lf 7896026204447548293148) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7969930299079227113608) (lf 9150539929242110165056) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369789635) (lf 8559919828922833928200) (lf 15369789635) (lf 15369789635)) (node (lf 3506477) (lf 101165404782618) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 891802890870751264) (lf 77978150488493595035746308)) (node (lf 10920940888539839889416) (lf 8412580074508629049372) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14027415693) (lf 9150639008433912496192) (lf 14027415693) (lf 14027415693)) (node (lf 1062977070778040484) (lf 7305586267904576503816) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 882806693175001126) (lf 9887580933094851559428)) (node (lf 12282388643) (lf 1008922871206674472) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 136354072559706) (lf 14698586323) (lf 14698586323)) (node (lf 9224444023324234301610) (lf 7674728314962298044424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10256632915856606773254) (lf 136348502523944) (lf 909835988728627270) (lf 10256632915856606773254)) (node (lf 140750441922744) (lf 8412724198492798189612) (lf 140750441922744) (lf 140750441922744)) (node (lf 123709622509781) (lf 1130511268676403222) (lf 123709622509781) (lf 123709622509781)) (node (lf 2039929) (lf 104465953816588) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749213) (lf 1117012563684425818) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646665) (lf 1116998268757737530) (lf 1646665) (lf 1646665)) (node (lf 6376087639) (lf 1130517867491098672) (lf 6376087639) (lf 6376087639)) (node (lf 3162383) (lf 999913472794427412) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 12752191520) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 116558702215196) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472298791052) (lf 123158724870216) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 135805324288199) (lf 882780298318970888) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647199) (lf 3391869) (lf 7969885243834116915238) (lf 647199)) (node (lf 105015777091751) (lf 15033172008) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400518164) (lf 137997836255240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 61030076833871) (lf 8781587002582412951560) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14497022088) (lf 1008906381418037302) (lf 1044957171689521246) (lf 14497022088)) (node (lf 1613893) (lf 12214288438) (lf 1613893) (lf 1613893)) (node (lf 136904298930377) (lf 1130514567479771162) (lf 136904298930377) (lf 136904298930377)) (node (lf 2056427) (lf 891795194289242132) (lf 2056427) (lf 2056427))) (node (node (lf 11208532131) (lf 15704342535) (lf 11208532131) (lf 11208532131)) (node (lf 57729259970569) (lf 1008926169741606970) (lf 57729259970569) (lf 57729259970569)) (node (lf 1004422578034032798) (lf 138003206357080) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326231) (lf 7231871356900223533078) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 936857579513495584) (lf 13221601413)) (node (lf 792728653582860428) (lf 8634103132980131954716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 9150566961834990714964) (lf 14966989007) (lf 14966989007)) (node (lf 66527500738633) (lf 7231871349203642138632) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 117656804573195) (lf 7969903260431649685546) (lf 3288473613)) (node (lf 16711622839) (lf 900814488306401324) (lf 16711622839) (lf 16711622839)) (node (lf 103367511405016791359471638) (lf 1130488178260787212) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 679987) (lf 7674521151578461880332) (lf 679987) (lf 679987))) (node (node (lf 981871590655615114) (lf 1026926277485690944) (lf 7674737355146901635140) (lf 981871590655615114)) (node (lf 14295834821) (lf 8043735279319965663286) (lf 14295834821) (lf 14295834821)) (node (lf 122610245001371) (lf 1130494776941264932) (lf 122610245001371) (lf 122610245001371)) (node (lf 25636552798) (lf 891802890870751252) (lf 25636552798) (lf 25636552798))) (node (node (lf 125905692565667) (lf 7822194192156302082076) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147913) (lf 7822320312737077985344) (lf 128106595147913) (lf 128106595147913)) (node (lf 141302345441489) (lf 1130534363252768862) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 7674728322658879438870) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152083120300038) (lf 3424613) (lf 7674638258362913259556) (lf 9740205152083120300038)) (node (lf 11215841098488869093392) (lf 119852807700520) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206735) (lf 9150593984532266614870) (lf 15101206735) (lf 15101206735)) (node (lf 61030211084363) (lf 104465953783816) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1543675923) (lf 10470121500) (lf 8560226095687728234544) (lf 1543675923)) (node (lf 4094009373) (lf 105564659515436) (lf 4094009373) (lf 4094009373)) (node (lf 9076770979996205891734) (lf 16844587028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 991351) (lf 6493992581253686394892) (lf 991351) (lf 991351))) (node (node (lf 120956816408716) (lf 1026938372113596502) (lf 8781623070961850581072) (lf 120956816408716)) (node (lf 56630687899719) (lf 8634085132875273601078) (lf 56630687899719) (lf 56630687899719)) (node (lf 14832853205) (lf 1130525563401519142) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 108864402407444) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952352403462) (lf 100066027552796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 8634040102376557953088) (lf 1663051) (lf 1663051)) (node (lf 15504007331) (lf 792708304429285384) (lf 15504007331) (lf 15504007331)) (node (lf 3260721) (lf 828753601236353050) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 891813891624452122) (lf 90117)) (node (lf 26940786663461) (lf 981870486714007580) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198019) (lf 8634058116775067467840) (lf 13893198019) (lf 13893198019)) (node (lf 107598678076773038304280644) (lf 909801896485748744) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1138699) (lf 3457383) (lf 7674728330355460833316) (lf 1138699)) (node (lf 11879678096) (lf 475176) (lf 11879678096) (lf 11879678096)) (node (lf 123709085524113) (lf 136353804124246) (lf 123709085524113) (lf 123709085524113)) (node (lf 58830516477995) (lf 972878683709308936) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12013723795) (lf 3892641803) (lf 114361961480272) (lf 12013723795)) (node (lf 12819284126) (lf 109962706092076) (lf 12819284126) (lf 12819284126)) (node (lf 48934106603593) (lf 138002265882644) (lf 48934106603593) (lf 48934106603593)) (node (lf 974935) (lf 7305658327697637818380) (lf 974935) (lf 974935))) (node (node (lf 6375612447) (lf 1117010364392734806) (lf 6375612447) (lf 6375612447)) (node (lf 118210990497987) (lf 126456051843126) (lf 118210990497987) (lf 118210990497987)) (node (lf 15101304989) (lf 1130511270018580522) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 936856480001851412) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597573) (lf 3227973) (lf 891803990382395424) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 7896107269240841109532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906463885) (lf 8412670170690432434248) (lf 15906463885) (lf 15906463885)) (node (lf 61029942616135) (lf 6125012661583527231496) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293049477) (lf 3252619) (lf 999900283486847014) (lf 95118293049477)) (node (lf 1458340) (lf 1035945568885194792) (lf 1458340) (lf 1458340)) (node (lf 14430134419) (lf 9150639026026098540640) (lf 14430134419) (lf 14430134419)) (node (lf 7315742765) (lf 7674737322161552801800) (lf 7315742765) (lf 7315742765))) (node (node (lf 14429708439) (lf 864785695783780396) (lf 1071965575314260038) (lf 14429708439)) (node (lf 5033730115) (lf 9150611975841031946284) (lf 5033730115) (lf 5033730115)) (node (lf 136904298930391) (lf 1130531059885998102) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956299961) (lf 7305793435686459179020) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10625612834976808796176) (lf 1117015861950873696) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852103) (lf 963886874261880890) (lf 48933703852103) (lf 48933703852103)) (node (lf 123710025195727) (lf 138001998348358) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 7231817313704694988822) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3260753) (lf 108864402407456) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 8265123215508996046876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465223) (lf 126457259802696) (lf 5436465223) (lf 5436465223)) (node (lf 9076870068535266394278) (lf 999873890375434248) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1302673) (lf 3539325) (lf 8560226090190170095654) (lf 1302673)) (node (lf 105015642742935) (lf 16643981352) (lf 105015642742935) (lf 105015642742935)) (node (lf 118761551708356) (lf 1130496974085505032) (lf 118761551708356) (lf 118761551708356)) (node (lf 131407344877774) (lf 747674506507747340) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 50031738724379) (lf 105557411708939) (lf 1044942878441013316) (lf 50031738724379)) (node (lf 55530236715013) (lf 8412580088802280210486) (lf 55530236715013) (lf 55530236715013)) (node (lf 1794139) (lf 138000118136864) (lf 1794139) (lf 1794139)) (node (lf 761917) (lf 104463939616788) (lf 761917) (lf 761917))) (node (node (lf 12013854883) (lf 16644137080) (lf 12013854883) (lf 12013854883)) (node (lf 99135754527527676485877828) (lf 1026943867054456890) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 53332689952801) (lf 1130514570432561222) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 7231916392896497319958) (lf 3375389) (lf 3375389)))) (node (node (node (lf 319495) (lf 3178845) (lf 1044949469739221024) (lf 319495)) (node (lf 3288719403) (lf 136349911810076) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 125358553464916) (lf 14966972615) (lf 14966972615)) (node (lf 136904835916005) (lf 8560036922513145774088) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288604689) (lf 85765799510027) (lf 972878686393663536) (lf 3288604689)) (node (lf 32439015923739) (lf 1026915279751823404) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610110881943) (lf 1130496974353940492) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 7969687071156861091852) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 1008916274136809479) (lf 8560226106682844512324) (lf 18143888236557)) (node (lf 125907571875973) (lf 9150539923744552026166) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224362949183415074970) (lf 1130514568150859812) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 882796790993436692) (lf 3162371) (lf 3162371))) (node (node (lf 15369281669) (lf 8633850931400998748188) (lf 15369281669) (lf 15369281669)) (node (lf 119310502109321) (lf 9150485886046581620800) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153045214430691536) (lf 6124949611188743929864) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3424553) (lf 8191246163922941165590) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 548871) (lf 3473723) (lf 7674728324857902694426) (lf 548871)) (node (lf 57727649128487) (lf 10469457948) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772246211) (lf 123158187999296) (lf 15772246211) (lf 15772246211)) (node (lf 128108474425541) (lf 1044909887320129544) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 614411) (lf 3457387) (lf 8560226089090658467876) (lf 614411)) (node (lf 1466419) (lf 12885426216) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 8486529214475047567450) (lf 6107603027) (lf 6107603027)) (node (lf 13355938164155175485482) (lf 891817188951375880) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 46731190509587) (lf 116553870016523) (lf 130854635896942) (lf 46731190509587)) (node (lf 175926223011872) (lf 8265105209906579554348) (lf 175926223011872) (lf 175926223011872)) (node (lf 66526426882121) (lf 137998775877654) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130791) (lf 8560036924712169029644) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579287) (lf 1026940568519524363) (lf 10671579287) (lf 10671579287)) (node (lf 127008023060679) (lf 954868679756480570) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826911) (lf 1130525563669954602) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 936857579513495572) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3227975) (lf 909820588183601184) (lf 1597575)) (node (lf 94569476931722) (lf 109961632350236) (lf 94569476931722) (lf 94569476931722)) (node (lf 14832771213) (lf 8412679177889687191624) (lf 14832771213) (lf 14832771213)) (node (lf 108203214782563847118798886) (lf 7674539163777948139528) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 6346382602072256233604) (lf 3449251) (lf 1044939578295517222) (lf 6346382602072256233604)) (node (lf 65424633159703) (lf 1026940568519524392) (lf 65424633159703) (lf 65424633159703)) (node (lf 51132995625029) (lf 9150639028225121796196) (lf 51132995625029) (lf 51132995625029)) (node (lf 1941739) (lf 8781541966586139164680) (lf 1941739) (lf 1941739))) (node (node (lf 14563860617) (lf 11543830572) (lf 972891881070067792) (lf 14563860617)) (node (lf 14161584323) (lf 136350985551916) (lf 14161584323) (lf 14161584323)) (node (lf 16711885015) (lf 1130494776270176282) (lf 16711885015) (lf 16711885015)) (node (lf 141303956054201) (lf 8191246158425383026700) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2617548835) (lf 15301640203) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964745) (lf 14227767354) (lf 48933166964745) (lf 48933166964745)) (node (lf 122610245099727) (lf 138003608961118) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277077) (lf 882787994900365334) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 122058542137376) (lf 2483200005)) (node (lf 97318390292645) (lf 119857237147676) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 8412679184486756958292) (lf 6375989323) (lf 6375989323)) (node (lf 9076870067985174806694) (lf 855774098280972296) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 3441023) (lf 104465954062378) (lf 1302663)) (node (lf 9076653869361651826838) (lf 7822239236948668891180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721043) (lf 891787500862357512) (lf 52232775721043) (lf 52232775721043)) (node (lf 16040902862) (lf 891789696731086860) (lf 16040902862) (lf 16040902862))) (node (node (lf 85231410240267290920763402) (lf 475143) (lf 1071965575716913222) (lf 85231410240267290920763402)) (node (lf 11953940565910847266820) (lf 7822320307239519846454) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 12765570287955625001034) (lf 138001863180320) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2056413) (lf 12348293140) (lf 2056413) (lf 2056413))) (node (node (lf 1351717) (lf 1008892084880736284) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 1053967664244621370) (lf 128106595147973) (lf 128106595147973)) (node (lf 12986944727638820388896) (lf 1130534361642156102) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244321) (lf 891813891356016662) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1368199) (lf 3342687) (lf 7305658340891777351716) (lf 1368199)) (node (lf 7449468971) (lf 981884780365135912) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 136353669906516) (lf 53331750412361) (lf 53331750412361)) (node (lf 1117020816129425608) (lf 7453250292487068925960) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11879456909) (lf 981870489734168604) (lf 7674728336952530599984) (lf 11879456909)) (node (lf 11584825526706189451290) (lf 7379562415175108132908) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 118211661586583) (lf 1130511268005314572) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 104463000141836) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477269) (lf 1053958868151468043) (lf 8191327255104513048646) (lf 33537319477269)) (node (lf 125908377182341) (lf 117659958689846) (lf 125908377182341) (lf 125908377182341)) (node (lf 6241869909) (lf 138001058676774) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 891806189405683732) (lf 3227907) (lf 3227907))) (node (node (lf 30239724216359) (lf 7084369465202851627036) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 8412670166292385923136) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181492323) (lf 7453115184498247565320) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 8560226081394077073430) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 747687700647411744) (lf 286739)) (node (lf 57727112224777) (lf 7896071240443822080028) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027415749) (lf 125357211287616) (lf 14027415749) (lf 14027415749)) (node (lf 130307766132901) (lf 6124994647185017716744) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1663115) (lf 3285391) (lf 7674638259462424887334) (lf 1663115)) (node (lf 1499315) (lf 1117002666804314152) (lf 1499315) (lf 1499315)) (node (lf 5839151171) (lf 126458467762266) (lf 5839151171) (lf 5839151171)) (node (lf 129207851638955) (lf 1071961174046523400) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1243039678052057092) (lf 126453166161960) (lf 972885284000301124) (lf 1243039678052057092)) (node (lf 141300197744817) (lf 8486484153190006341676) (lf 141300197744817) (lf 141300197744817)) (node (lf 66526963769417) (lf 1130500273559961622) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781943) (lf 7674638245168773726220) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579351) (lf 1053962168901124186) (lf 14966579351) (lf 14966579351)) (node (lf 8486466154191170060422) (lf 1026926274868150330) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332690001999) (lf 1130511270421233712) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244301) (lf 936859778536783892) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3457353) (lf 891809487940616224) (lf 1335443)) (node (lf 128654337392778) (lf 8265096193911231774748) (lf 128654337392778) (lf 128654337392778)) (node (lf 1062970472298791108) (lf 119860189937736) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 135805726957799) (lf 792708304429383688) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647179) (lf 3187075) (lf 8191237165519779430438) (lf 647179)) (node (lf 11437512780695877238806) (lf 1026943867054456872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51132995510293) (lf 136355146301546) (lf 51132995510293) (lf 51132995510293)) (node (lf 1941677) (lf 7969930263337716285448) (lf 1941677) (lf 1941677))) (node (node (lf 14496743560) (lf 963870381587218443) (lf 999917876880851032) (lf 14496743560)) (node (lf 15235342531) (lf 981884780365168694) (lf 15235342531) (lf 15235342531)) (node (lf 136903762026697) (lf 138001461231642) (lf 136903762026697) (lf 136903762026697)) (node (lf 1153058410315055288) (lf 8781587004781436207116) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2886000675) (lf 15435874315) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 1053959967663112250) (lf 44535120437257) (lf 44535120437257)) (node (lf 1008928926708973726) (lf 111063426048074) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227927) (lf 7674584207470803320854) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 936856480001851424) (lf 11074084997)) (node (lf 97318390243469) (lf 8634085118581622439964) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 8265123246295321624660) (lf 7449862223) (lf 7449862223)) (node (lf 57731273498665) (lf 6494001586253917896712) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187857) (lf 85770966892555) (lf 999903582290165802) (lf 1187857)) (node (lf 16711622839) (lf 8633895976193365557292) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 1130525561388253192) (lf 52232641372183) (lf 52232641372183)) (node (lf 974899) (lf 999876089398591500) (lf 974899) (lf 974899))) (node (node (lf 120407194820755) (lf 963875879145439243) (lf 1044953873557291096) (lf 120407194820755)) (node (lf 14295802051) (lf 109963377180726) (lf 14295802051) (lf 14295802051)) (node (lf 12765570287405265141786) (lf 138003608223776) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 140754267504860) (lf 122052099178516) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 88255274378863047984037892) (lf 1116978477548240924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912455614601) (lf 15704342586) (lf 114912455614601) (lf 114912455614601)) (node (lf 141302345490649) (lf 1130534361910591562) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195173) (lf 1044939577221775382) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 855780697229885476) (lf 9740061023700435124228)) (node (lf 35737416622121) (lf 12214255656) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513262256791076880) (lf 119861129461846) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 136355080093896) (lf 7305703361494888349704) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14027202705) (lf 1026906486276390940) (lf 8191246178216592326704) (lf 14027202705)) (node (lf 4094124061) (lf 8265006130714777223212) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571270) (lf 1130525561656688652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 991349) (lf 999876089398689804) (lf 991349) (lf 991349))) (node (node (lf 10537353356) (lf 981902372551442443) (lf 8191291228506517274698) (lf 10537353356)) (node (lf 56629748359235) (lf 119858981978166) (lf 56629748359235) (lf 56629748359235)) (node (lf 6241820701) (lf 1130514568285077542) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 936845484885409812) (lf 3293443) (lf 3293443))) (node (node (lf 88859811084653856798556166) (lf 8043600157037493141532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560226109437932765320) (lf 8043744292016778559552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369789603) (lf 675614712372822024) (lf 15369789603) (lf 15369789603)) (node (lf 3522861) (lf 104463939665946) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 936838887815544864) (lf 1106053)) (node (lf 10920940892388331929608) (lf 8486367050803601473564) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14832722117) (lf 136352327729216) (lf 14832722117) (lf 14832722117)) (node (lf 1044961022799544484) (lf 7674521149379438624776) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 9887652990688889487364) (lf 3359091) (lf 891813892429758502) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 1035944469373550632) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 125359358771296) (lf 14295916739) (lf 14295916739)) (node (lf 9224435015574619766954) (lf 7969876220142187741192) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10256777031044682629126) (lf 136348770959400) (lf 936857586492899398) (lf 10256777031044682629126)) (node (lf 140750441922736) (lf 123156845821996) (lf 140750441922736) (lf 140750441922736)) (node (lf 119311441764553) (lf 1130512368188047382) (lf 119311441764553) (lf 119311441764553)) (node (lf 13872496543863466164312) (lf 891813890684928012) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 53330676293663) (lf 1026943869403299936) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535120453701) (lf 954873077803057210) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376087631) (lf 1130525564072607792) (lf 6376087631) (lf 6376087631)) (node (lf 3211535) (lf 1044949469739221012) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3342667) (lf 108863999754272) (lf 1089541)) (node (lf 59926672416811) (lf 9150539909450900865052) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970471896088716) (lf 9150593976835685220424) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 131407143526599) (lf 891787497707929608) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647215) (lf 3416479) (lf 8191246172719034187814) (lf 647215)) (node (lf 105015777091735) (lf 1117015860944044072) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307530437) (lf 1130485978969063432) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449960527) (lf 8191327221019652587528) (lf 7449960527) (lf 7449960527))) (node (node (lf 1269787) (lf 1026920777309929479) (lf 1071978769453793374) (lf 1269787)) (node (lf 46734143692867) (lf 1116992771199549494) (lf 46734143692867) (lf 46734143692867)) (node (lf 15101272265) (lf 1130525562596212762) (lf 15101272265) (lf 15101272265)) (node (lf 2056411) (lf 936831191234035732) (lf 2056411) (lf 2056411))) (node (node (lf 11476967587) (lf 15704342539) (lf 11476967587) (lf 11476967587)) (node (lf 57730333810761) (lf 1026940568519524410) (lf 57730333810761) (lf 57730333810761)) (node (lf 1843297) (lf 138003609010270) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 7305658333195195957270) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 999907975236206624) (lf 13221798021)) (node (lf 1062946280693907620) (lf 125354795368476) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040730831) (lf 8412724220483030745172) (lf 16040730831) (lf 16040730831)) (node (lf 66527500738601) (lf 7305658325498614562824) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957261) (lf 123154362793995) (lf 8560226092389193351210) (lf 5435957261)) (node (lf 1581241) (lf 954857684640153644) (lf 1581241) (lf 1581241)) (node (lf 122610110882003) (lf 137998104789004) (lf 122610110882003) (lf 122610110882003)) (node (lf 13651122103079349665842) (lf 6125012663782550487052) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 981870491076804746) (lf 12886007872) (lf 7969885260326791331908) (lf 981870491076804746)) (node (lf 15369576645) (lf 8265096208204882935862) (lf 15369576645) (lf 15369576645)) (node (lf 120410684874907) (lf 1130496975964553252) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018081) (lf 936838887815544852) (lf 17249018081) (lf 17249018081))) (node (node (lf 15369281699) (lf 7895981168451274506268) (lf 15369281699) (lf 15369281699)) (node (lf 119311039013061) (lf 7896107289032050409536) (lf 119311039013061) (lf 119311039013061)) (node (lf 1013431976714764496) (lf 630578715964833800) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227943) (lf 8191237156723686408214) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9731907717) (lf 3457381) (lf 104465954013220) (lf 9731907717)) (node (lf 11215908654132681310224) (lf 123151745237032) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123709085573321) (lf 125358687682646) (lf 123709085573321) (lf 123709085573321)) (node (lf 61030211084331) (lf 882806691161735176) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1812111379) (lf 1116978478555529244) (lf 8560262124484747264048) (lf 1812111379)) (node (lf 105565935550622) (lf 9150449846254446313516) (lf 105565935550622) (lf 105565935550622)) (node (lf 9076798002144061472918) (lf 137999849668628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147495) (lf 855774098549407756) (lf 8121147495) (lf 8121147495))) (node (node (lf 14765236364) (lf 1035945571368353878) (lf 8560289163674697580624) (lf 14765236364)) (node (lf 98530627489893313900199942) (lf 123157516910646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1810651) (lf 1130534359494672422) (lf 1810651) (lf 1810651)) (node (lf 3449251) (lf 111063425695764) (lf 3449251) (lf 3449251))) (node (node (lf 100066766635142) (lf 9150404801462079504412) (lf 100066766635142) (lf 100066766635142)) (node (lf 12175256455500754599946) (lf 117660629778496) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772442819) (lf 101164196724744) (lf 15772442819) (lf 15772442819)) (node (lf 3309873) (lf 7305658335394219212826) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 936849887898239002) (lf 155653)) (node (lf 22542605918217) (lf 1008892084880883740) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537163) (lf 119859653066816) (lf 14698537163) (lf 14698537163)) (node (lf 107598678076773038304280612) (lf 936823494652624904) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 106507) (lf 3309929) (lf 7674737337554715590692) (lf 106507)) (node (lf 105564995944592) (lf 954868679756480552) (lf 105564995944592) (lf 105564995944592)) (node (lf 1008921229322158224) (lf 8412724223781565628506) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13355938164705535475786) (lf 999900281473581064) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 12013756563) (lf 105557411561479) (lf 118760007991384) (lf 12013756563)) (node (lf 1581121) (lf 7896161321232462676012) (lf 1581121) (lf 1581121)) (node (lf 66526426882133) (lf 138003608223764) (lf 66526426882133) (lf 66526426882133)) (node (lf 974903) (lf 7453232280287582666764) (lf 974903) (lf 974903))) (node (node (lf 2080595991) (lf 1117010364661170262) (lf 2080595991) (lf 2080595991)) (node (lf 127007083520195) (lf 128655075131446) (lf 127007083520195) (lf 127007083520195)) (node (lf 1810645) (lf 1130512369530224682) (lf 1810645) (lf 1810645)) (node (lf 3211529) (lf 999906875724562452) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3342661) (lf 936839987327189024) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 8043681221830785957916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832771269) (lf 116561655005256) (lf 14832771269) (lf 14832771269)) (node (lf 61029942616103) (lf 828747002958528520) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10537246853) (lf 3375481) (lf 1044936279760633894) (lf 10537246853)) (node (lf 1507492) (lf 14362001448) (lf 1507492) (lf 1507492)) (node (lf 14698569923) (lf 136354475212896) (lf 14698569923) (lf 14698569923)) (node (lf 7315693613) (lf 7969885227341442498568) (lf 7315693613) (lf 7315693613))) (node (node (lf 14429905047) (lf 954857684640038923) (lf 936859785516154954) (lf 14429905047)) (node (lf 5033746499) (lf 126455380754476) (lf 5033746499) (lf 5033746499)) (node (lf 15101272279) (lf 1130534358420930582) (lf 15101272279) (lf 15101272279)) (node (lf 136905775456473) (lf 7674728317161321299980) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10625756950164884652048) (lf 1117015862219309152) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729796874311) (lf 981901273039798330) (lf 57729796874311) (lf 57729796874311)) (node (lf 123710025195679) (lf 138002266783818) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178773) (lf 7305604289999667413014) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 111063425695776) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 8412697168098940895260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6376005711) (lf 128656283091016) (lf 6376005711) (lf 6376005711)) (node (lf 8781695141208057757862) (lf 1044909887320227848) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695889) (lf 3359103) (lf 8560289140584953397286) (lf 1695889)) (node (lf 7010591510958326464662) (lf 819749694074175532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120960574963908) (lf 1130500272620437512) (lf 120960574963908) (lf 120960574963908)) (node (lf 16040935654) (lf 792710503452540940) (lf 16040935654) (lf 16040935654))) (node (node (lf 50029859659795) (lf 119852807700491) (lf 936857586895552582) (lf 50029859659795)) (node (lf 55531042021381) (lf 8633941017687197483062) (lf 55531042021381) (lf 55531042021381)) (node (lf 52232909905995) (lf 138000520839200) (lf 52232909905995) (lf 52232909905995)) (node (lf 1711431637323710524) (lf 936833390257324052) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 15235080355) (lf 819740897712603164) (lf 15235080355) (lf 15235080355)) (node (lf 99135754527527676485861384) (lf 1053965465221333050) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 53332287299617) (lf 1130517868967493702) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490077) (lf 7305703369191469744150) (lf 3490077) (lf 3490077)))) (node (node (node (lf 581639) (lf 3211615) (lf 1044953867785797664) (lf 581639)) (node (lf 3288719399) (lf 981879282806915112) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 9150611997831264501844) (lf 16040714439) (lf 16040714439)) (node (lf 128108608659657) (lf 6494019600652427411464) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436088337) (lf 864776894657298443) (lf 999900284157935664) (lf 5436088337)) (node (lf 1414163272303001642) (lf 1053936877918699564) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 135804250415303) (lf 1130500272888872972) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056419) (lf 747674506507845644) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521691) (lf 1035937874786959432) (lf 8560262135479863541828) (lf 51129505521691)) (node (lf 15369674949) (lf 8043744286519220420662) (lf 15369674949) (lf 15369674949)) (node (lf 9224371956382669815962) (lf 1130525563267301412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 891803990382395412) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 94568469331996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 7896161332227578953792) (lf 128106595131529) (lf 128106595131529)) (node (lf 1859683) (lf 6493884492663606050824) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 8560181045397803286550) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155659) (lf 3506491) (lf 7453376403172240179226) (lf 155659)) (node (lf 57727112241161) (lf 1116978477548388380) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772377291) (lf 9150593972437638709312) (lf 15772377291) (lf 15772377291)) (node (lf 128108474425509) (lf 1071931485487005704) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155211) (lf 3506539) (lf 828755801064947750) (lf 1155211)) (node (lf 3959873587) (lf 1116998268757737512) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 8634103167064992415834) (lf 5704933443) (lf 5704933443)) (node (lf 131407546245323) (lf 909831587460890632) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 46731190509573) (lf 117656804573224) (lf 891820490707484740) (lf 46731190509573)) (node (lf 175926222913568) (lf 8412679162496524402732) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332287332425) (lf 1130493676490096662) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130775) (lf 855777397084340236) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819095707) (lf 1035947770391609434) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044291) (lf 963875879145439290) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690034775) (lf 1130534359763107882) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 972886377069330452) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3260743) (lf 1044928579017981984) (lf 1204363)) (node (lf 1053936882281627786) (lf 9150485866255372320796) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15906513037) (lf 117661166649416) (lf 15906513037) (lf 15906513037)) (node (lf 108203214755541699262988326) (lf 8559982879317617229832) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 139275) (lf 3473785) (lf 1071961176059789350) (lf 139275)) (node (lf 1396146124410372118) (lf 1035947767908483112) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 46734814781461) (lf 136354743648356) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906726061) (lf 7674755336560062316552) (lf 15906726061) (lf 15906726061))) (node (node (lf 14564139159) (lf 11543085067) (lf 999913478834339920) (lf 14564139159)) (node (lf 15235326147) (lf 864791188308705334) (lf 15235326147) (lf 15235326147)) (node (lf 123709622493385) (lf 1130496975293464602) (lf 123709622493385) (lf 123709622493385)) (node (lf 136904835801273) (lf 8560181039900245147660) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2885984291) (lf 15301959780) (lf 2885984291) (lf 2885984291)) (node (lf 57729259986953) (lf 981902372551442490) (lf 57729259986953) (lf 57729259986953)) (node (lf 122610245099679) (lf 138004682702958) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326229) (lf 891795194289324054) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3490133) (lf 127556100358176) (lf 4630683653)) (node (lf 97318390292621) (lf 9150566931048665137180) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 8486466160781729382484) (lf 7449731147) (lf 7449731147)) (node (lf 1908841) (lf 7305649318299359805448) (lf 1908841) (lf 1908841))) (node (node (lf 1695879) (lf 3506559) (lf 891813892698193962) (lf 1695879)) (node (lf 9076653868811560468630) (lf 8043600165833586163756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775721031) (lf 1130512367248523272) (lf 52232775721031) (lf 52232775721031)) (node (lf 131407344877774) (lf 909804095509004300) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 85232590831888008332066826) (lf 475147) (lf 972891881472720976) (lf 85232590831888008332066826)) (node (lf 13490495683) (lf 7896107283534492270646) (lf 13490495683) (lf 13490495683)) (node (lf 12765570287955625000986) (lf 138001997414432) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105581) (lf 12750946324) (lf 2105581) (lf 2105581))) (node (node (lf 55528088969251) (lf 1026906483658653724) (lf 55528088969251) (lf 55528088969251)) (node (lf 110514274869385) (lf 15301640250) (lf 110514274869385) (lf 110514274869385)) (node (lf 123710025212121) (lf 1130517869235929162) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277089) (lf 936849887629803542) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1630343) (lf 3408225) (lf 7674593222366639472676) (lf 1630343)) (node (lf 7449468967) (lf 1008906378532012072) (lf 7449468967) (lf 7449468967)) (node (lf 53331750363153) (lf 8265123247394833252438) (lf 53331750363153) (lf 53331750363153)) (node (lf 136355080093924) (lf 828759097586614280) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14026940557) (lf 981870486713761803) (lf 8191237171017337569328) (lf 14026940557)) (node (lf 1414162721943142426) (lf 7822284272944942678060) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135804653068487) (lf 1130512367516958732) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 891789696731185164) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521685) (lf 14228185172) (lf 8560262136579375169606) (lf 51129505521685)) (node (lf 8412670170696942895236) (lf 9150548930943806783542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241869853) (lf 138001461329958) (lf 6241869853) (lf 6241869853)) (node (lf 3252619) (lf 882802288551657492) (lf 3252619) (lf 3252619))) (node (node (lf 56628540153895) (lf 7379517370382741323804) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906121) (lf 8486457142587358347328) (lf 128107668906121) (lf 128107668906121)) (node (lf 15504023779) (lf 7674476113383164837896) (lf 15504023779) (lf 15504023779)) (node (lf 3391789) (lf 8560262110191096102934) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 792723697592205344) (lf 548883)) (node (lf 57727649128457) (lf 8043645193033766928412) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832771275) (lf 126456722931776) (lf 14832771275) (lf 14832771275)) (node (lf 128108474179749) (lf 6493929528659879837704) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1155085) (lf 3309935) (lf 7969786164642314584102) (lf 1155085)) (node (lf 1466531) (lf 963886874261880872) (lf 1466531) (lf 1466531)) (node (lf 5839151123) (lf 128657491050586) (lf 5839151123) (lf 5839151123)) (node (lf 9224444023324234498250) (lf 7305793433487435923464) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1237015) (lf 1105960) (lf 999906881764573252) (lf 1237015)) (node (lf 141300197695665) (lf 8634058105779951190060) (lf 141300197695665) (lf 141300197695665)) (node (lf 12691792317210438565960) (lf 138001058545686) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577650871) (lf 8191147079233580695564) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966841503) (lf 14630838362) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489772093574) (lf 1053947873035026490) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510338135) (lf 1130512369932877872) (lf 6510338135) (lf 6510338135)) (node (lf 3260685) (lf 999910174259494932) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3162443) (lf 936845484885409824) (lf 1597587)) (node (lf 1417261) (lf 8412670146501176623132) (lf 1417261) (lf 1417261)) (node (lf 990906280788394124) (lf 9150566955237920948296) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 131407277777095) (lf 101164196823048) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 385031) (lf 3219847) (lf 8560172046994641551398) (lf 385031)) (node (lf 1396180759362191382) (lf 1035951066443415592) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 102762974726248130400632900) (lf 16845881461) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1957999) (lf 8191291192222633558024) (lf 1957999) (lf 1957999))) (node (node (lf 14497022102) (lf 981884780365135883) (lf 1044953873154637912) (lf 14497022102)) (node (lf 14161633475) (lf 1026920777309962294) (lf 14161633475) (lf 14161633475)) (node (lf 14564368585) (lf 1130511268944838682) (lf 14564368585) (lf 14564368585)) (node (lf 1121531562716496056) (lf 8781623033578455236620) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 3422871587) (lf 15436177510) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745221) (lf 14362001466) (lf 57730333745221) (lf 57730333745221)) (node (lf 1008928926708908190) (lf 138002266832970) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277079) (lf 6494001593950499291158) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 999906875724562464) (lf 13221568645)) (node (lf 130304007577741) (lf 123155772080156) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 8412697198885266473044) (lf 14027448523) (lf 14027448523)) (node (lf 66527500755017) (lf 828753600028393480) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1140957193) (lf 9060024331) (lf 7453376411968333201450) (lf 1140957193)) (node (lf 12953526455) (lf 100067101294636) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038939215151174) (lf 137998104690700) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811091) (lf 855766401967898636) (lf 811091) (lf 811091))) (node (node (lf 711654513434574986) (lf 981890277923356683) (lf 1044957172092174430) (lf 711654513434574986)) (node (lf 15369543875) (lf 9150485880549023481910) (lf 15369543875) (lf 15369543875)) (node (lf 122610245066955) (lf 138004279394336) (lf 122610245066955) (lf 122610245066955)) (node (lf 210014640652382) (lf 747687700647411732) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10773348921001831055364) (lf 6715389547731715719196) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668906183) (lf 1117021358502264890) (lf 128107668906183) (lf 128107668906183)) (node (lf 141302345490641) (lf 1130525566220091472) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227941) (lf 7305793441184017317910) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205138888510980100) (lf 3375461) (lf 7231916400593078714404) (lf 9740205138888510980100)) (node (lf 35737416605737) (lf 1116992771199516712) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632502259728) (lf 8412724221582542372950) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136355080077512) (lf 7453277314084833198088) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 936845489248239752) (lf 10470088732) (lf 8560181059691454447664) (lf 936845489248239752)) (node (lf 4362575917) (lf 8412580083304722071596) (lf 4362575917) (lf 4362575917)) (node (lf 8191327264458147414166) (lf 137998775795732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958565) (lf 1071933684510359564) (lf 958565) (lf 958565))) (node (node (lf 14765236378) (lf 1008923973335646294) (lf 8560226109981379395658) (lf 14765236378)) (node (lf 47834058006599) (lf 8412724203990356328502) (lf 47834058006599) (lf 47834058006599)) (node (lf 12839366271999406669852) (lf 1130517866820010022) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3318163) (lf 108863999754260) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120682653817520134) (lf 8264961085922410414108) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443769480) (lf 8265105220901695832128) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772475619) (lf 74768938336264) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 891797393312579610) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 792724797103849504) (lf 1138821)) (node (lf 1400875) (lf 105563585773596) (lf 1400875) (lf 1400875)) (node (lf 15906463941) (lf 7896161336625625464904) (lf 15906463941) (lf 15906463941)) (node (lf 1062975421309026468) (lf 7969669054559328321544) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 95118293082253) (lf 3391859) (lf 909828290939273254) (lf 95118293082253)) (node (lf 12416606373) (lf 14227767336) (lf 12416606373) (lf 12416606373)) (node (lf 14295916691) (lf 9150612004428334268512) (lf 14295916691) (lf 14295916691)) (node (lf 9224444022773874507946) (lf 8191237149027105013768) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10256777044239291965446) (lf 819749693805658123) (lf 972886383511928902) (lf 10256777044239291965446)) (node (lf 140750441873584) (lf 9150593961442522431532) (lf 140750441873584) (lf 140750441873584)) (node (lf 136903762043093) (lf 1130514567211335702) (lf 136903762043093) (lf 136903762043093)) (node (lf 1693419988264583272) (lf 891817189219811340) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 35736342732817) (lf 1035951068926492768) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933166964805) (lf 1008916274136809530) (lf 48933166964805) (lf 48933166964805)) (node (lf 6376087583) (lf 1130531061630828592) (lf 6376087583) (lf 6376087583)) (node (lf 3244303) (lf 999917870841004052) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3178833) (lf 122058139484192) (lf 872488965)) (node (lf 24741897609229) (lf 8265105201110486532124) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472298741900) (lf 8486529204579442917448) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 135805726941383) (lf 909801896485847048) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 3441021) (lf 8560181054193896308774) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 15301640232) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510599237829) (lf 1130488177992351752) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449960495) (lf 8560262102494514708488) (lf 7449960495) (lf 7449960495))) (node (node (lf 50029859676187) (lf 1026920779927552054) (lf 1071984267011932264) (lf 50029859676187)) (node (lf 55531042021443) (lf 7822284278442500816950) (lf 55531042021443) (lf 55531042021443)) (node (lf 16711950553) (lf 1130534358689366042) (lf 16711950553) (lf 16711950553)) (node (lf 958573) (lf 972859988789870612) (lf 958573) (lf 958573))) (node (node (lf 12013838499) (lf 1117021359777448042) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852041) (lf 1053962166686400570) (lf 48933703852041) (lf 48933703852041)) (node (lf 53332690051105) (lf 138004280098920) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195163) (lf 7674593214670058078230) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3391835) (lf 1044943972181000224) (lf 1105927)) (node (lf 1062946280693907596) (lf 8634112140179386712092) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893198023) (lf 8634085149367948017748) (lf 13893198023) (lf 13893198023)) (node (lf 57731139051561) (lf 7453232278088559411208) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 2214731785) (lf 1105931) (lf 104465954111536) (lf 2214731785)) (node (lf 16711688377) (lf 963864884029112364) (lf 16711688377) (lf 16711688377)) (node (lf 119311441748167) (lf 1130493675819008012) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056439) (lf 828747003226963980) (lf 2056439) (lf 2056439))) (node (node (lf 981871590588432522) (lf 12885426187) (lf 8191246189211708604484) (lf 981871590588432522)) (node (lf 13490495621) (lf 8412670160794827784246) (lf 13490495621) (lf 13490495621)) (node (lf 9224371956933029675210) (lf 1130500274499485732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018049) (lf 999889283538255892) (lf 17249018049) (lf 17249018049))) (node (node (lf 11611185285) (lf 8043555121041219354652) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035269) (lf 8265042170506912530496) (lf 128107132035269) (lf 128107132035269)) (node (lf 1153045214564942040) (lf 5682227753418909384712) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260711) (lf 8560172038198548529174) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13490004101) (lf 3506533) (lf 1044936279626416164) (lf 13490004101)) (node (lf 106114751766673) (lf 125351036928040) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 9150611998930776129622) (lf 15101206729) (lf 15101206729)) (node (lf 59930565173291) (lf 891813890416492552) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1812127763) (lf 1116978478823964700) (lf 107764891713604) (lf 1812127763)) (node (lf 12886466742) (lf 7896107278036934131756) (lf 12886466742) (lf 12886466742)) (node (lf 9076798001593970114710) (lf 138000520839188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 7674584201973245181964) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302559) (lf 1053959967663112203) (lf 8560289168072744091736) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 9150593966940080570422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14832853149) (lf 1130500274902138922) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 118760007204884) (lf 3514795) (lf 3514795))) (node (node (lf 126455045701766) (lf 900805692213379100) (lf 126455045701766) (lf 126455045701766)) (node (lf 12175328513094792527882) (lf 8265123235300205346880) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15772442787) (lf 104462731608072) (lf 15772442787) (lf 15772442787)) (node (lf 3359031) (lf 7305703371390492999706) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 1044939577490210842) (lf 286725)) (node (lf 57727112241189) (lf 1026906483658801180) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 8412724209487914467392) (lf 15772278987) (lf 15772278987)) (node (lf 107598678058756990325784612) (lf 972852292208459784) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 221195) (lf 3359083) (lf 8191246171619522560036) (lf 221195)) (node (lf 12886352016) (lf 981890277923356712) (lf 12886352016) (lf 12886352016)) (node (lf 1728595) (lf 8634085152666482901082) (lf 1728595) (lf 1728595)) (node (lf 13355938164705535475754) (lf 1044936277747367944) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 14161240211) (lf 109960491499560) (lf 122058542874718) (lf 14161240211)) (node (lf 35738221944865) (lf 8265096202707324796972) (lf 35738221944865) (lf 35738221944865)) (node (lf 53332287348809) (lf 138004682096660) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986798679) (lf 7674593209172499939340) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596059) (lf 1008926172358901850) (lf 6375596059) (lf 6375596059)) (node (lf 118211393167559) (lf 136351656640566) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832803997) (lf 1130514568553513002) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 1044942872669356052) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3162439) (lf 1044926379994693664) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 8412616103305648078876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15906513093) (lf 9150539933640156676168) (lf 15906513093) (lf 15906513093)) (node (lf 57731273252903) (lf 7231817306008113594376) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11610988677) (lf 3408249) (lf 1071957877524906022) (lf 11610988677)) (node (lf 1499191) (lf 1117010363385823272) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 126459138850916) (lf 14698569875) (lf 14698569875)) (node (lf 1639370194860933164) (lf 8191246156226359771144) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 7896026205551422750854) (lf 981879282806915083) (lf 999910180299456586) (lf 7896026205551422750854)) (node (lf 13356277955) (lf 128654404042796) (lf 13356277955) (lf 13356277955)) (node (lf 136903762043081) (lf 137999044313114) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956185305) (lf 7674737324360576057356) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10625756967207516225552) (lf 1035953267949748324) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 44535120453641) (lf 1008922871206674490) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025162959) (lf 138002669437008) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195157) (lf 7674539171474529533974) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 114361960628256) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 8486484144393913319452) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449747535) (lf 136352864600136) (lf 7449747535) (lf 7449747535)) (node (lf 9076843046387410583718) (lf 1071931485487104008) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302667) (lf 3383707) (lf 8781650069469870669862) (lf 1302667)) (node (lf 9076653869361651925158) (lf 7084369473998944649260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120960776315076) (lf 138001058430984) (lf 120960776315076) (lf 120960776315076)) (node (lf 131407344877774) (lf 101164465160204) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 50031738740763) (lf 125351036928011) (lf 972886383914582086) (lf 50031738740763)) (node (lf 11953868501719538221060) (lf 105565330604086) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 52232909905947) (lf 16845832224) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105595) (lf 972862187813158932) (lf 2105595) (lf 2105595))) (node (node (lf 12013887651) (lf 954848888546983964) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614661) (lf 15033172026) (lf 114912455614661) (lf 114912455614661)) (node (lf 12986944728738600517712) (lf 1130522267014070342) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178785) (lf 7674638250666331865110) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1122439) (lf 3277151) (lf 1044957166320730144) (lf 1122439)) (node (lf 7449485359) (lf 11543085096) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 126458065109076) (lf 16040845519) (lf 16040845519)) (node (lf 136904835915977) (lf 855777396815904776) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5436219409) (lf 954848891969896476) (lf 1044936280431722544) (lf 5436219409)) (node (lf 1414163272303001626) (lf 11543199788) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 119311441649815) (lf 138001058463756) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 792710503452639244) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 13422878792) (lf 7969930297422576746566) (lf 15944730714125)) (node (lf 14295801989) (lf 8265105215404137693238) (lf 14295801989) (lf 14295801989)) (node (lf 1810525) (lf 1130496976098770982) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 936839987327189012) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 9150359765465805717532) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 8043735284817523802176) (lf 128107668971721) (lf 128107668971721)) (node (lf 6913040483) (lf 7231754255613330292744) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 7674755344256643710998) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3522875) (lf 7674737332057157451802) (lf 286731)) (node (lf 26940786647049) (lf 7379562406379015110684) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 8486529200181396406336) (lf 129207314768067) (lf 129207314768067)) (node (lf 125909316706469) (lf 675614713043927048) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 3539307) (lf 828759099599880230) (lf 1269899)) (node (lf 3691405347) (lf 1035937872303685672) (lf 3691405347) (lf 3691405347)) (node (lf 5704933395) (lf 125358956118106) (lf 5704933395) (lf 5704933395)) (node (lf 130307900137643) (lf 936853185225162760) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1243008891726479364) (lf 123154362794024) (lf 909834889216999492) (lf 1243008891726479364)) (node (lf 1441187618913386528) (lf 117659287601196) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 66526963769429) (lf 1130494776001740822) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130743) (lf 855780695619272716) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966579355) (lf 1053962166686400519) (lf 14966579355) (lf 14966579355)) (node (lf 7896134315035445444742) (lf 981890277923356730) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332690034767) (lf 138001058758704) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178765) (lf 999907975236206612) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3293511) (lf 101166881308704) (lf 1335435)) (node (lf 128654404575370) (lf 7896161312436369653788) (lf 128654404575370) (lf 128654404575370)) (node (lf 14832672909) (lf 9150548940839411433544) (lf 14832672909) (lf 14832672909)) (node (lf 131407277777123) (lf 738665108095631368) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 385041) (lf 3506553) (lf 7305793449980110340134) (lf 385041)) (node (lf 1396180759362289702) (lf 1053962166686400552) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 51133264076869) (lf 128658296356966) (lf 51133264076869) (lf 51133264076869)) (node (lf 1941733) (lf 8191264170624869285896) (lf 1941733) (lf 1941733))) (node (node (lf 14564139145) (lf 100059450884107) (lf 1044949475108126800) (lf 14564139145)) (node (lf 13624729795) (lf 900819985864540214) (lf 13624729795) (lf 13624729795)) (node (lf 136904298930389) (lf 1130500273828397082) (lf 136904298930389) (lf 136904298930389)) (node (lf 1153058410315186392) (lf 8191291194421656813580) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3422855203) (lf 1117018061242564708) (lf 3422855203) (lf 3422855203)) (node (lf 48933703852101) (lf 1008923970718318650) (lf 48933703852101) (lf 48933703852101)) (node (lf 1008928926708973774) (lf 138001864179780) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3162391) (lf 936831191234117654) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 130854635290656) (lf 4630814725)) (node (lf 95119232770189) (lf 8412724189696705167388) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 117661971955796) (lf 6375989319) (lf 6375989319)) (node (lf 66527500755045) (lf 7453223270889304653832) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695903) (lf 3539327) (lf 1044936280029069354) (lf 1695903)) (node (lf 12953526455) (lf 8264961094718503436332) (lf 12953526455) (lf 12953526455)) (node (lf 52232775720983) (lf 1130514566271811592) (lf 52232775720983) (lf 52232775720983)) (node (lf 974947) (lf 936825693675880460) (lf 974947) (lf 974947))) (node (node (lf 120407194837147) (lf 136348770959418) (lf 999913479236993104) (lf 120407194837147)) (node (lf 117111478853827) (lf 8043681236124437119030) (lf 117111478853827) (lf 117111478853827)) (node (lf 12765570287955624935450) (lf 138002265882656) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2105565) (lf 114354578259988) (lf 2105565) (lf 2105565))) (node (node (lf 55528357437477) (lf 1053928081825529884) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311039013063) (lf 1053968763756265530) (lf 119311039013063) (lf 119311039013063)) (node (lf 123710025212113) (lf 1130522267282505802) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326241) (lf 999900282413105174) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122313) (lf 3440993) (lf 855777398694952996) (lf 1122313)) (node (lf 1450033) (lf 1026920777309929512) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502259728) (lf 8412697199984778100822) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 128108541542600) (lf 855780695350837256) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11879456905) (lf 981870490002604060) (lf 7674737344151785357360) (lf 11879456905)) (node (lf 4362575931) (lf 7896071249239915102252) (lf 4362575931) (lf 4362575931)) (node (lf 122609976533143) (lf 1130514566540247052) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 936825693675978764) (lf 1728691) (lf 1728691))) (node (node (lf 85837127663781805736280076) (lf 14227767307) (lf 8560289158177139441734) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 8265123229802647207990) (lf 1630279) (lf 1630279)) (node (lf 6510321749) (lf 1130511269750145062) (lf 6510321749) (lf 6510321749)) (node (lf 3260675) (lf 891809487940616212) (lf 3260675) (lf 3260675))) (node (node (lf 30239724199971) (lf 7822239228152575868956) (lf 30239724199971) (lf 30239724199971)) (node (lf 8560262142083443769540) (lf 116561118134336) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15772459235) (lf 8190984947447971807240) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 738675003700281370) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548899) (lf 3440961) (lf 104464610787360) (lf 548899)) (node (lf 10920940892388331929636) (lf 8265006121918684200988) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15906513099) (lf 128655746220096) (lf 15906513099) (lf 15906513099)) (node (lf 1062977070778040516) (lf 7231799291609604079624) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 80999653353768227677749252) (lf 3342703) (lf 104465954029606) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 981901273039798312) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 9150639022727563657306) (lf 14430150867) (lf 14430150867)) (node (lf 9224444023324234498218) (lf 7453367386077380771848) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 47832446984211) (lf 1138728) (lf 1044942878038360132) (lf 47832446984211)) (node (lf 106115624272048) (lf 119858310889516) (lf 106115624272048) (lf 106115624272048)) (node (lf 12691900407449987481672) (lf 138001461198870) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1117028512710705334) (lf 8560081960708442816524) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 999903581552459926) (lf 14630469643) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466157489704943750) (lf 12885426234) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6510338127) (lf 1130514568956166192) (lf 6510338127) (lf 6510338127)) (node (lf 3326221) (lf 972891874627551252) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597603) (lf 3195211) (lf 1044931877552914464) (lf 1597603)) (node (lf 26941055131685) (lf 8634031075386093895708) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062963874826322060) (lf 8412724213885960978504) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 131407277777063) (lf 104462731706376) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385055) (lf 3375485) (lf 7674737338654227218470) (lf 385055)) (node (lf 105015777091763) (lf 1053965465221333032) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632852) (lf 1130480481410842632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7449960551) (lf 8560226073697495678984) (lf 7449960551) (lf 7449960551))) (node (node (lf 118759605059720) (lf 1008906378532012043) (lf 1071975470918910040) (lf 118759605059720)) (node (lf 8338874188302428700867) (lf 1053942375476838454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711885013) (lf 1130512368456482842) (lf 16711885013) (lf 16711885013)) (node (lf 1153058409375531192) (lf 882787994900283412) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 6644097059) (lf 1117019160754192486) (lf 6644097059) (lf 6644097059)) (node (lf 48933166948361) (lf 1117010363385823290) (lf 48933166948361) (lf 48933166948361)) (node (lf 1008928926440472734) (lf 138002669486160) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293463) (lf 828753600967917590) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11074117765) (lf 3227993) (lf 1044942872669356064) (lf 11074117765)) (node (lf 130303739076749) (lf 9150593952646429409308) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 119860995244116) (lf 14027448519) (lf 14027448519)) (node (lf 66527500754985) (lf 855775197792616456) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 105562176487435) (lf 7674755355251759988778) (lf 2214731789)) (node (lf 136902151184567) (lf 9150404810258172526636) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038939215151126) (lf 1130485979237498892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811059) (lf 7231799293808627335180) (lf 811059) (lf 811059))) (node (node (lf 8043492070650799079562) (lf 1008911876090232843) (lf 1071984267414585448) (lf 8043492070650799079562)) (node (lf 125908377182403) (lf 7896161326730020814902) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245066907) (lf 138004682096672) (lf 122610245066907) (lf 122610245066907)) (node (lf 25636552814) (lf 792723697592205332) (lf 25636552814) (lf 25636552814))) (node (node (lf 11611185315) (lf 7379472334386467536924) (lf 11611185315) (lf 11611185315)) (node (lf 119310502125705) (lf 16643981370) (lf 119310502125705) (lf 119310502125705)) (node (lf 123709890961617) (lf 1130534362313244752) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162407) (lf 7453367393773962166294) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3391845) (lf 7305703376888051138596) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 116553870164008) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027448521) (lf 123159664394326) (lf 14027448521) (lf 14027448521)) (node (lf 1925227) (lf 7674638242969750470664) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 10469212171) (lf 7674755358550294872112) (lf 1204243)) (node (lf 4362575901) (lf 8633941012189639344172) (lf 4362575901) (lf 4362575901)) (node (lf 9076798002144061571222) (lf 137999044263956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 958549) (lf 6125057699778824273932) (lf 958549) (lf 958549))) (node (node (lf 120956816408716) (lf 1008923970718318603) (lf 8560262142076933308496) (lf 120956816408716)) (node (lf 56630151028807) (lf 8486511180285328752694) (lf 56630151028807) (lf 56630151028807)) (node (lf 15101305051) (lf 1130522264866586662) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 114361557975060) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120685952419553286) (lf 8412535038512355262492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8560262142083443753096) (lf 8412679173491640680512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15504007363) (lf 747672307484491784) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 972862187813208090) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 101166210138144) (lf 1204357)) (node (lf 58827831877675) (lf 9150449837458353291292) (lf 58827831877675) (lf 58827831877675)) (node (lf 13624713357) (lf 8043735289215570313288) (lf 13624713357) (lf 13624713357)) (node (lf 1062977070777794724) (lf 8559964864919107715080) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 10537279629) (lf 3424627) (lf 936849888703545382) (lf 10537279629)) (node (lf 12349489316) (lf 981902372551442472) (lf 12349489316) (lf 12349489316)) (node (lf 14698602707) (lf 126458870415456) (lf 14698602707) (lf 14698602707)) (node (lf 1941613) (lf 8560172030501967134728) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546408279781031942) (lf 94561892663307) (lf 999907981276201030) (lf 84023517546408279781031942)) (node (lf 1597507) (lf 8486529189186280128556) (lf 1597507) (lf 1597507)) (node (lf 14564384981) (lf 1130517865746268182) (lf 14564384981) (lf 14564384981)) (node (lf 1693419988264583256) (lf 999903580276899852) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 53330676293661) (lf 15033491552) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259987013) (lf 13422362682) (lf 57729259987013) (lf 57729259987013)) (node (lf 105784551419033653416149022) (lf 1130534360165761072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260687) (lf 1044953867785797652) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 127555697704992) (lf 1409359877)) (node (lf 26941055082509) (lf 8412679153700431380508) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 125357748158536) (lf 1695823) (lf 1695823)) (node (lf 131407143297191) (lf 936823494652723208) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 3473789) (lf 7674755353052736733222) (lf 1187979)) (node (lf 105015642841255) (lf 15435874344) (lf 105015642841255) (lf 105015642841255)) (node (lf 990910679573217476) (lf 137997836353544) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13503516619794991923246) (lf 8560289124092278980616) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 32437539397651) (lf 12214919222) (lf 891820491110137924) (lf 32437539397651)) (node (lf 55531042054213) (lf 8043645207327418089526) (lf 55531042054213) (lf 55531042054213)) (node (lf 16711885001) (lf 137999715434528) (lf 16711885001) (lf 16711885001)) (node (lf 893021) (lf 999881586956746772) (lf 893021) (lf 893021))) (node (node (lf 15235063971) (lf 16644104312) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 14630469690) (lf 57729796874249) (lf 57729796874249)) (node (lf 53332690018385) (lf 138004682752110) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244315) (lf 7453250300183650320406) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3490139) (lf 936859778536783904) (lf 73735)) (node (lf 1062944631225090188) (lf 126454307012636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972619) (lf 123159530176596) (lf 14966972619) (lf 14966972619)) (node (lf 66527500509225) (lf 7674593206973476683784) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288473609) (lf 136348502523915) (lf 891813893100847152) (lf 3288473609)) (node (lf 2039993) (lf 981879282807029804) (lf 2039993) (lf 2039993)) (node (lf 122610110881991) (lf 747674511809495052) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 855768600991186956) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 1116998268757737479) (lf 8560181070686570725444) (lf 1286173)) (node (lf 125908377215173) (lf 8486457137089800208438) (lf 125908377215173) (lf 125908377215173)) (node (lf 9224371956933029675162) (lf 138001058660388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248821441) (lf 792724797103849492) (lf 17248821441) (lf 17248821441))) (node (node (lf 15369347237) (lf 8264916049926136627228) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 8412616123096857378880) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153045214564942032) (lf 630578716770140168) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309863) (lf 7674737329858134196246) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13490069641) (lf 3539301) (lf 891817190830424100) (lf 13490069641)) (node (lf 105564995944592) (lf 126450682773544) (lf 105564995944592) (lf 105564995944592)) (node (lf 14027399313) (lf 126458199326806) (lf 14027399313) (lf 14027399313)) (node (lf 59930564976683) (lf 909828288926007304) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5570256915) (lf 94567060045864) (lf 108864403341382) (lf 5570256915)) (node (lf 12886466718) (lf 8265042159511796252716) (lf 12886466718) (lf 12886466718)) (node (lf 1777753) (lf 16845881364) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 828753600296828940) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214846491) (lf 14362402902) (lf 8781695136252470034526) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 8634103147273783115830) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101305045) (lf 138001058709546) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 127556100358164) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981061849222) (lf 954848888547131420) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328519692063694858) (lf 8412697187890150195264) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1876069) (lf 882780298318872584) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 104465953931290) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p36606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18a41be52eba4aa4ba60198232a5cf018c39c81f124e606a41198d7ca5cb13bc2dc52b98e761ce422684511b2e48346ca52ab8d020c942a48400a4e3023c9385259a41a372258ad259255649fc6d68b15257235fa960c0f701fa4a3c69652b99b5a496458a874701124ae418e82fd05fe0a9c161817d032a063496052df9582087c54152bf80e6001408c52bb80a6477a95ccdad24b22c546c74d5b812611540684b15a55649fc035874b0e761ce415c830303f6031c067817d032a063401b81a9037205dc20892b9162a35146978ce51aba35f46cd8d9702c6152411e89dc962b01849688d5b25762c5411b823919b94aee1338d4f19de34e46e880e302c6114c9494d5b8e9605dc39d8ce31ab634b46a18d871b1608fc0b1854913b94ae60c880c724fe4aec688525980d64ae40dc92bf1b5a1d1c92c817d032a06440c6831d05fa0a9c96f52e3a5b602f23b8c77101794b8645187b2a5bf023495b92d12582363a96ec4d31a294b061338d151a8e34c403080fd01c6046496092db8f664b66451879c8ee31dc43cf52598e8e49623fdc7750ff54b5e0c281871a414b56004837ca5a71a0468e52d1810e022469652cf81ce037c66852cd9a5e061468952cb9a5a061468852bd91661eba95cd2bd00d61ba495c81faa527018494952c980c2010406e92c780e64b1605e926ba4d61e0a961c4d3023d4b0668a8dab00c2114c05e52bf857207ea95ec749011a4adc12d874b004200cc94792bd018605d405547c191261f0258ac26b01121cec39c844d0d022c5411287e70ed21e6c05e80e31a4e15246a952bd8e8e0bfc18182b906394aee019928f006e1cec39c80cf032a06442088d131a1a342468e8d21046e1a042a48b14a5730ae414f52b78e72070411952b586220ae417e47718ee21ed408c52b384ca018c05e926f0f3a0c143b682fd0fb60a9c0f852b1860a0a9c17e5289a5121f5a901c277240607c2957c8b30fad4ab645a87bca5571d2439c825d04c24aa604881bb04654a9e4598826a54b22d43cd52a38eca4a863e381a4a52303f40309290a53f068c05e929da4d61f1a94dc73b2533023c0ac52978dd21b74034806b0592499294ac7650f0601ca949c0fd017a4a463cc879b0f3a1d943b4876d0f8e1ef43d981a5029a163408d528f831a4952946c11900e64a2e3d7928991661e0a943c2db05f94a1608792838f924a0645a87a69b5b4a0416d8daca5030bf41688daca4ff1ce493ec091045d47be04991eea4f72324444c8bb111149e63ef80bd0eea1e82938c73b24e149de3c9876d0f52043a93ac08f24e149ce0d981f0a4e304040ae526f84ee49b605e87f524d722cc3cc4d0782c2341a934c73b0e72113c22592679b9648346e9526581960c0a931c52509ed49860618302a4bf01ac92ec1b903f5496e1698730a4b30c7417f525780aa473292ac73b24a7023c0ae51ad8df246b2401c3590b0a12fa3bfc77f100549460e181c50de1493e333872e8efb1df4457524d824a0b22925c6f90eb1487e90f88048ef722a43bd8817061149261378308a48f0a4c1505245832a0bfa921c70f05a61cca920c8710efa48fe40d830aa47b1e04409523b8376015c0f252398e0a1d6291bc497245948d640987fd918e1ff2919c195060148c616f82a0a45f125c28f922d8b0e1302915c2db05411c7e379871ea45315ec3a952278e1a14ac912c75d05ba1cca44fc89f0db5212e455884aa447217c439880c90b7231c42d522190b6487e46388a4a43b1dec40082b0909f231c427521b8d5615ec2068432a433171c90bc8a9115621ba90ac6170ea212fa909c705055d484637b8503091212d2907c091037608b2906c09308ba0cbc2085209a4123acc1d28ea4a4171d6c39b5209a3fe3adc1d48ea2a40f1d6c33a520584f2480e3eb88b30fe9480606180c50b6947fe1dd83a31d5147f603683910e220e3a8fdc82d23f3224c3da51f780da11748fac3910c6218e437851f38192033401c41bf8e8a21e445588bc837b06f40df86f089eb1c4427a806d08ba0e428f8c06d08ba0e3a8f7c45f082147b623380d0a3d7160421c51e98dbe1bac27b51e78eba1cda8f2c70b0e69478e2208472a3c3160421e51df80ce0fac04051dd8d661d4a8edc06701de02028ecc37b23af11bc41391d5916620f28e7c6dd09ee473a27dc4fb0dc213d28e9c7470e96178a2e7c5d50b9e1d4a8e8cccf0a92334a8e7c739176516ce22b806d078e0c9c1c845af8b66033c2d751cd80ce03c41ef8080a397019c22b83d30721472622b83d3071d471e25084a30dde470c14f51c58e8a0c2445c88bb1029470e0f181db007147062c48752a37f231c45b51bd838208aa8ddc6f30e3a18148dcc8a710ef22ec43b51b78dce46d635991b38b021d4a8d8c5690a9946be37986f90c8e192c32686b5235b1c748d5c757235322948d3c8c7118946963ad82d9234714f439951a1820e055a8cfc6eb0dc207ec323519da33a317c2828c76a33b14242878c4ea3371bcc37f871ea333466417782f71415466650e82f3172d465e5f782f51611465617b82f915f1464e50e82f513c9464624d849d007146368c6918f8d462b028c6c1df14cd462e146918985de0b928c3c5690b1a4616248854aa307460c284850b17b9460e5ed851317e946068c08b4d0a262d9a8c0c5090a162d4238dc6f30e35) (ReplayFast.packedGroup 6 0x228c6d8831f10564bc294ec5c3017a4a740d3539f81860a1a9b7c18d26dd335e9c68cd6a73b1cec39c844b089e34749068d1aa7370634063805f0e761ce49ac8d4901ba01cc3c18785116622d43cc87af0f224e5c058826504d236446c0935d271a08cc11a8ce90066025c9ccc15f02b54e5e0c68d4901ba063c6dd817d00be1cec39c8cff01f2046c2698db1241a36d4045844b01791ae613481b301121ce43cf87dd017a07e431086b90d9a49a46ec52a9a5c21efa952c019017a4a943b34d5d8e7235749548d7c846306ec11853958822365a411c8a310454e4e3d1837f10632044418539181d635b49c7c311050d4e360468739049a08ba988d31101794e2e3cd80bca71302f48eac47523aa1e623d3c7a7021d4e1e04892b6a70b057c0b18bf919cd08c639c8091049608c29c1d3210f254e0607e8118a6ff063417f42238112088a9becc03042e1f944564c038de6300a187c2f504ea0c3a9bcc275182d4da61778308a62f056460c806f05a249c4098526b9192498e45d8806a42f017c06e81810346046497087ca88f71d2c39d87470b5e16e423d85e2a39f21144088796992f0a246944c1982b20b446984bf9811a03ac129931697ab22a440b47798ef221125e5c1cb05451dce4348772978b1c745dec745114e22ec45c47e591321f925cac0bd24d601d2572c01f00a228260bd815a8efb1df44264949a42e1722402c2031ac105666408739100a252439d86e915ca2d146998cff05460b6c5ca8a0902b2030c13f8d4904a605a46744b958e9605ec144c0eb04a60a225a2c31105f92b9639d8739100a2ef49b486e90dce0a8c99f9371196a364408a82db05be2e545ea827515ca077c5e5865b1806229446388c52496162c2cc85911766473c2928bc4900b1ce44028bf9192e2d12601c6f90e392fe64029379192e0bf46d09371022a32d438293690e720b7c60c8bf90b16492c46288c9118e22ec45288070e3a4d5c32d82f11822077c57b4bf98e761ce460186dd0dce36ec2cc859117f2498c604537b99f635a29bcc6e905454dd616d829e9947232442ec8bb10b9325e16d8c818dd20a82402d369060a0bbc17e9371196a04546d09375051a0b9c4028809101e231c455881f1026229440088cf26ee0b7c91c87390e76325c36e86e70b1616642c88c8124c6328a9bbc6ff0e3a0abc1058308a6eb1ce45c248a9915622a29b9c7a101794dc6699936fa4e2345a9b6d2711a614dae42988731199212645d8848a6d31ce45605367882236d29b2c2331b0148f6184923d10094d8e38185950eb14d869928db4a6bf36d42268dbea6bb023c39c822ea6b706a41185271831649c29acc03f19fd4d5e14682e6a6ab1ce49a9c45b0d911e9e3d388b50f094d4669686811a7147468e88cbca69f051c2ce8d3aa69b1ce4364534b8e724d2623386c8a68f03f4995534588b60342961c26304ca359a960c0611b163614960818925854cb6227844b26594c3e074930e99ab4d149a38cd502c233629a3c16902c633da9a2ccf91a4e059c66d53438e721b1299ed33d06054c8e9918d0902fe342a9a0c17d1a8605fc0c08d2d24e2344299fc2d1250d4cf616782fe8edb1cec39c8d87241a36123b2c06304ce02f43ce876d0fb61e643b287f524e60a9c99e82fca567024439c822f046608d40d492b2a67b0c1413d533ba64a4ce601e8098a66f02f499ad2d924e54cce45187da8577064415d8302a6631f2c990c8a30f0d4a7e0318209264133ee6d68267162a4cbc99992eb2662064493882bb1a560bf46a0830502fe04a46608cfb00be058494f5331962a4bac9998d0f266206046a052eb8e72020c04380891a56359c0c692eaa667038c6a05331962a343c0308dad265e099c05e87990f3a1d943b687c70f66350494780610e76046408d82a709920bf418281a70b7616bc2ca8d78a65f1cec39c844d08a24cb66b9920d1ae14cae03080bd25b6047a947c0f701fa4a3a994c0e701794c9e4638804a51f4a3c69553258e761ce49068ced0832371265fc0e301be32fa991c181030a349a990c03f00e54c7e6b986291b854c7645a8790a4db49b413c531b8e761ce46958d390c52483469b51bf8eb21d148df88c48f031e044628758a63337149778dd4a62f015c0554cc381164c5c031819125de362c0c38cc3017a49bc3ce83050eda0bf43ed82a703ed4c5e0718d42998706449778d8b0a92061c045806324e208d43b480bd01a6037c06c8cc319c64c2c98747698116018c3cd879d0ed21db441b87db03e6005e00b83faa5b34b643ed531580c64bda977c46325dd48166b98ccf25ee037c902531382fe058c05e809926231e64459878ea61f023402880aaa61b1cec6498bd10286297a985c74b02e94c263a5805102f14b5622684511b851f5e4188779817a1de43d147758fae1f7c3b287750f0620bc96a53078eda4c163ce80bca59f4b3c133873b25a234b46c28cc308a2324c5e88147260702f43cc879d0eca1db43c1882b25ab4b5403b5301914620aa97fc06300ca35c297ec08904ce1cec39c92fd088e32bc6498bd1043e09e43fa87650f321f5c05e92f7028e34aa97ec73b1aea371497b84510fbe1dd4417837d06fe0c942648dcd25f7117c2dc52f9835208ca97bc1b303e54bd63a386e90dba0b2418e82fca5e70c94978c4d307014bbe39d92e4a5db)) (q (ReplayFast.packedGroup 6 0x68c94882690f9a02f444984450896113c3ca933b1b4907d635c817d274a1f746978d31062207d23eec17d274a037402f808701fa4e0490b87af0f6a057c0b188b3112607d43c1879f0fba4d9c9b7831119cd4d9e02f8205008201ca673cce717f2357a01dcc9701ba1ae40be805f007635b49d28d331b2203f49c092170f5e057c0b188b3276633a43c1807517f201046b0403b992e00ec6b64cf981fa021c9c8814a80771ae406e817d019e032c02f874b0e8e34cc9b2808701fa00ec0af817726ce068c18d87cb0f9a4e3445188931b021dac3c387b30f3e09a408d80bd099233e403a801907320dd418f838f1b6133e606180411ac2094c141403b8d7234cc043936501ba05f406180c700be4ecc9d88db7277200ec01e8041008633a46b08daf01562fe411a841f1b2236d41048265088249ba64bc0dd0d7205f402f8305192e0a9c17e8cf91a66021c9b393b326ca4ec46db93b9007a01040218ce91ac236bc5fc841f1b2236d4104826508824b1403c53b98d7234cc07e8087022a065c06e817d019e032c063805f0e961cec3a3873900ea1e0c45987630f5e006408d831f099210442d78db50bc60c8c1928daf1b620f241c753b1a7661ae469980fd010e04540cb80dd02fa033c063805f0e761ce49d880750f0622cc3b187af0032046c18f84c9082216bc6da85bb27714ec601e8043276233a29dcc6b91a66021c06e817d00be01d43c187871166228c3b187cb0032069419193b91b5d4d960638739035206cc9b253b3822a1ae40cb873b07324eec6db93b31b5e0e841db8db11b72137c2e885aea7770e9c1de93bd1b62137c6dc53b38d7234cc07e8087022a065c06e817d00be4ecc08d87af11661e3c9dc8429267233a29dcc163085233a29d9c0cf01961cec26485af0ba236e426893b91b614d9e35c82a705fa34cc07e8115032e03740be80cf0196017c39d815f276606943e588a30f0e1ecc9b3811b073213242d793bd1b6e17446dc84d1076e4eea9dec399019e032c1d383b3277736c46d793b9864e0e3a9d9c74b0d7205dc15382fd1a6603f408a819702fa017c39d85bb0b5e132408d87af11661e0c9b393b31b72137c6d883a1074e36bc2148db6a76717146db83b7276310a46d753678e961ae40bb82a705fa04540cb858b01ba017c03a8079008208249b38d90a7231cec3df87bd114622d43d987c9023649a60d284c90b7616ba67cc305192e0a9c17e8d6c992f0c1406e86b902fa030c02f926903ea34ac04393810f5e1ed445988930f1e1e0c3cf8cf9017a4ec46ac804100e6083c6b48d6b04fe4e4411a8c9719c14ec606e80c3018e017c9d88073007600f46708bf9015635a412792c2a7631ae46958087060a037406182731ad22fe413f8ce1046a4e9e01e8c9699f34cb467c41f58d7205f406193a503ea0a1c69741f582fa4e940fa80dd00be021c9c087af0f6a22cc44987830f3e1f749cf8ce526de00f41028072a74b037410482652519325e0b1809683eb03740be80c300be325c04393810f5e1ed445988930f061e7c3ee81f504120814143936f82fa033c39c8d5d036609a405e81f9257218843668d9ea6cf0a246b281951ac107d606e817d019e017c39c928d00e60994134826d000e01046ae81f5271a18843668d8c992f037435c817d192e4a3413282691a5e4e346964c978d7208241028c971a5d49a63a586b902e933e66bc81951ad91ae60c686b91ada4dbc0c7818d24e2033c39c938727664d9c67c8453089e49a49d286cca6cf1d2c39d86dd0e8e1ce43738089010a022c6a18ce31b0e1db4906841909a613f42ef8d890b8625da67cd387031a36049d893b326ce4dbc0c6817d019e032c063805f0e761ce467c815b006600d407b841102321ed4449879f105a02f413581fd1b6a4e9c6df53b181aa4ec29dbc2631b2133e60af93b3031a05f4067805f0e724edc9d88cf9017a09ac3648dbe99f34d9c9b7817d00be1e643ce88b311461f1c3d98119023a03e467c859503494ec609d9317019e1ce406e80e11aa2336c20c93b11a9d4ede3a593b5812a05ea9d9c18f031a36ea9b3c18f031a4d9c6dd53a9819e1ce4224844d1b9237649cbc63f0d994d9e35c818d26ce35b2996c73b0e724cb29b3c0cf0e724d9c22986c924d14d9e9c3936f031a017c9b38827105620b445988a311261e0c3ce87b5275201046a48d81272e037413580731b7e084c97c8dbca7631a049d7c6c91aad4ea6153818d275635829b3d3a9054e063406780cb018e1cec39c81fb006e4d9a9d4d38702764c5c0c693a9275b1a046c053ab819649729d4d36f031a033c39c8dbf0d9a017c9d3c62125e64e9631f8db0a7470e841be53a18c4207f29cdc5c308e94e661828286a5f3033c39c86370d991ae60c692711a2e1ae40c6939b0412364295fc0c70e7249cc0f892f91a854a3602f92bf10d21f7c0f88013000e4a3235cc6b927354afe02f878b0f6e4afa96cc45324d107de96c81f68d731ae49cf52f19a9e48346a646b9840a0c1435c4d3f9a8608c469f46b9a5e204ec98b818f031a05f406780c700be1cec6a48d6101ba08c46c086b911261ed43e68119034603dc9cc52f182764c5c0c7818d02fa033c063805f0e761ce49b7939b1a9236ec104820503d607b406e8d911ac208c46c080890d9236fc2298681017a36d43ce920d0822) (q (ReplayFast.packedGroup 6 0x1af463852dfa5aa064431f803b256a36a435c938725a205f402f80bd0f3a228c3d98d15257e134c6d552d59a92058467f4d359b5209ec01d86b9019e032c063873b0e724a442089279065234d295fc05f02354a562698d1ca52300ec9c386b9262e4a3e9a88d3c88031a0420052798f3a228c415831f006e017c1d093a106f9496615381fa9b5309ec2288d9d9b5a36fa6bdc5c3271135563fb8d529a974ad46d54d3fa56a3452697d321108118fe01d86b902fa033c02f87390c7e34bc6c88191032a2c546898d9b0d9a4be469d80fd0c4236746ca83ad089e134c08d91fb06fd34ee39c93969a1708541d68ce780be4c0a31fcd3b0076033c39c86cd0c7e188497c8ce70d724e1c968817d00be1fdc6a18d491aaa35346a9826303220eb42278d0b017a134c9c94d3b99ce00ec58a8d489a630d5430e4d29a41a3742693c4d32655339e3a3803b019e1ce43648b1506364e1c6738d27172e305c10f8d809a4f4e1c39c827525be3602673c03b270e033c39c86c9162a336435c874b0e92339c699809502c605dc12e89e499cf36fc6738447089a11449b04ce78d7234cc01d938725a205f402f926d017a083c3ce8d6119ce228c9d58d170f660a9c9c04d23a5aa372c2248dd2968b2d146dd4d0d807634269c38d8099f71e6405e4ceb883236d2673cd611b420af49d54cd9a76e360266bd2950f3101c639d87390896113c6da920d1b6100ee06787390d9200ec0c88071192f36fc1368d6c80e300ec0c88dbf0076064464b80711b751fd692c8dd080e3335c01d819119b201c46738d6d0fea08241028d5c8feb114c0be805f010e02f43cc88b30fea064406387391b023644117823504f1339e01d81910d7234ca038c03b03221ae40388d3299b3114c66b86b902fa033c063805f0e761ce467393171a5633649688d2d26a202f4340920d08221e7498d8d37063e0ca44518d3510564e8a66cc6b902fa033c06580c700be1ce4119938d046200dc0d48cd91a52021401e8205017a33dc3cc86210c5222cc69b87dd8f061f72673c45319ae05f402f8087017a1e64459878300e2339c6a093671a7d339e2298cd702fa017c04380bd00e21e64459878f0076064404380c70e723604117938d046a4e9c674407188a6335c0be805f010e02f43ce88a30fb620ac3cd88b5106e1e64459878f0076064406780c70e761ce4673920d08220c7c67d832908d210646848ceb00e233b40b1933a99d7021c6b78ce10086058c04c4071810e017c31492f706fa01c41d0931319d5342602f8d411a9a352c31493a299f7031c067873b0e7200ec0c8845302fa017c04380bd0f3622d441b8ce708220c7c906879d114620ac67d8d411aa235341d392ec99f700ec39c873b0322114c0be805f010e02f43cd88b5106e339c9068799116620f46db8db10b860e9c2374ce7810e114c6da854907ff1a041ff4cd7807606443fcc0dd1a9100ee64b803b0d7205f4063805f0e7234246878d21010e1fe49ce8ce71a2208cc01b81bb1a1a081413d8d2504da33ec67b80df01aa335c6894cfb819e032c36e86e70c4218a43128d1b1a460e5c1c883d509ed33de93c81f299cf00ec067873919ce1b246924ce78076343c1348c971a424e7435c8d09010e05f402f8ce71a3a15243408d0b01ba02f43cd88b5106e0ffa673c6b91a12021c0be80cf018e017c39d8739241a104468d831f065218a468c83a106fa20ac451879d017a03746854c97807606545a2c1931a2d1fe60638739035206cc1198d1083eb1cec39c844d08a24bc201dc03b03ea352213dc0cf269907d601d87f71aa607d435c8d270ff209ec35c8d27010e05f406787391a8e0c446a280df275e351422992b30eca350a3fcc0c30412351c9c78d448fef06546a447dd87220e6403b47879176227436d427b83ea00ec067873905fa0a9c13d826d275d09ee02f817d257e1f7c43487b7270107d66a0803b992e00ec0fa827b0f0e0a9c5a28d6a8f0f09ec64b803b03ea06546bc932d251e4bac35c8d2b01ba05f4067805f0e724e0490b87b502c6224c670879f271a02f46b3826b0d9235ea13dc03b192e07d408a80cf0e7235a497a86c919f507d60ca80dd0d7205f406780c700be1cec39c81f50fba1fdc67387cb0f9a228c449876b0f0e1ecc3ed879f0ff209ec039820903d607a46978d9b010e03f405e801908960c7c9ca427b81ba05f402f8003000a00f408d827b041207ac6cd80bd09a6111422593251b2d09ee26480dd019e032c02f8079073209ec6ae8d9b04d24bdc2698621072a365213dc0dd04f5339e3ee81f5032a03740be805f034e339c3d787b51166224c3c187f50f3e33dc039803d008609ec6cd85c31a6109ee132827a9a6333946c984291b3133de0ca80dd0d7205f402f820903d634bc6cd80870b8602f46cc92b926aa367a673c17d01ba068c0d381950d72017c6738d3b0b2a046c07c8cf68fef1f7406e86b902fa031c02f8739040a4d9c3c187871166228c3d787cb0fee069c0d18ce71a5e099413b8235046e08bc6964ce7832a05f407e81610236165468247dd83ea0a9c0ca80dd0d7205f406780cb00be2d146988dab010e03f43ee8d5f008206ac9b387830f0e22cc45187630f5e1f2c00c811b034e0c7c26484d3099e170c6d18da91b4e0f3c1c747dd8d7234c404380dd02fa017c11893851afe) (ReplayFast.packedGroup 6 0x1b126b7c3111b5533e605e8cf90f311ed61538dd108820384043805f105620b445188930f3a1ed405e82691af2340e16193811a05051601d8303054e3754070808700be1ce495b82331af206a40dd8d65040a010403b878311661d8c00c81451b7d339606f80d519c9349602f882b0fb60df41d08d6f1b2606cc10481f28d731ae405e4cf9916620f42384cf5841233da5d7c73926a61ce43648cf90a921d2c36e87470dce11942308dc319ea13f468184d30b22177c5d74cf38e72024411980290e921ce4048822f046603440dd8cf29a4316442374cf9828605246928cf91a4200ec6dd830305fe0a9c18292171aa54a4601580d099f31ce467c85491a4a05240a1803b1a0636d418182ff054e0c1490b8d4e9a4b34946dd9279857636aa6dfcdd5010e11046df8d8b04d24cda6dfcdd508820fe4043874b0e924acc6cd938d0871349639c854919ea33e623086c899eb36d415d8da499e703b41304ceb81221ce411980370e76118420846b98f3a4c8403b463f8dce1b741b784fd0e761ce46dd8d171b7e36dc67484d3083233e4638422799e610646ea414b9b7636dc674854919d504fe6c58ce31b12152420c8d86807704fc06f80dd007635140a592b51a8d052e3fc813f80761ae4067873b0e7204fc0a58d37241a34ec948414b829604fc35c803b270e4b440be80cf00be1cec39c863f032a064c0fa8d2519ea089c90692790f7a22d43cd935f017949e60a680fd1a2d33d6692863f032a04fc39d873919ea499c934d20d26bd499e6e58d4d1a46111c0b1932499eb33d469280cf007604fc31f819503ea064c0a586b9270e4b440be805f0e761ce405e87990f3622cc45a8783106e36fc6d8920d1a2e35246da93b30802002403a4cf599ea18fa692c0cf007618fc69d82268c7f00ec9c38d2504f6033c09f81f51b5a09ac31f8d29a56a35fa692c27b007618fc09f8d2902961ae49c392d102fa017c05e8d25256a06446d686b900764e1c968817d00be02f43cd88b5106e052c39d873924ce49a49069279002a03f42008d1ca4f349a493387390e76483435c803b270e4b440be805f017a1e7445187b30f3622d441b879911661e0c0a58d15257e132493c84011b4949e606780cb00be0c7c004838f073201d2934c13f1b45499e01d8da9a70e35fa692c79b116a20dc968873b0e7234366c08d079b7e36c490683ff1b6934163d180bc9a0734842a48d1c829704fc01d80cf0e761ce4682819503ea052c113920d1a764d7a113c195027e36c20facd0904d636c469d8dbe829707d46828193032a04fc35c803b270e4b440be80cf00be1cec39c80bd0f3622d43de87e71b62483469d8cf51a06052c00980fd044e4b4c6924d039a0a07d43ce88a30f661e6445987c7032a162c0be873b029249a267ac1951a1907d667a827b1a0607d46ab4d03827e05840b18d07088e11349928d029a031db42268d8c99eb34140ca803b270e36a49788d05032a36a409f86b900764e1c968817d00be1cec39c80bd0f321e6c45988b50f061f9c6868d01241a1fdc0a18193032a058467a8dbf19f21ae401d938725a2017c1138007276601d2680cd4d02c234026d4c13f0076033c6c1cd3b1b61341609f86b900764e1c968817d00be34646948d83032e36a46d6826b017a1e643ce88b311461f1c3d98d0524ce348493c8d52a4cf341401d9387027e346435c8d83032e36a46d6826b1a524b440be873b0e721524933920d1a9e4a4c68e5267827e1ae401d938725a205f46a692931a35341668286b900764e1c968813f1a5205f402f8d191b06065c6d48dad04d602f43ce88a30f661cec39c854924ce48346a781611a05499e0a0817d1a36166495f4da98c7e00ec35c8197256a04fc0678d3b1b45360e09f81911a6934a6067873b0e724d3496c8dc9275234a2682cd5302c2341269fc73b0e72499a69ac73b0e7236c46dd920d0a9236d268cc76d0a92362a09fc6b900764e1c968817d00be09ec6d4813f1a7a34b469a826b017933e63408db4827f1cec09f8bbf027e4aac0be805f1a7e34640ca87f719f2345a68cd2ab1b5209ec35c803b270e4b440be805f032e36b468c80bd04d6360c07e8d109a33346469fd2ab1b5209ec0a092d5032a360c96f413f827e4aac6d4827b0d7200ec9c392d102fa017c9588d3f017a4be41b7873b0dba1ce437384fd032e4bac6d64d3fa55618fc35c803b270e4b440be879b116a1ef40a680fd1a7e345a958c13f255636a413d86b900764e1c968817d00be052495880bd1b064be60ca92f19b0209ac6df4d8380764e1c35c817d019e031c02f873b0e72065c6d6826b1a22362c2698549257e361c3da841111260c7c194882d06f60e846c152b182fa1cec3cc879d1166228c3e387b31a32162c0ca92698fee2d1493492be9a331e7445187b30f3222cc3e392ab0c7e00ec35c817d00be065c95a8d471a3249e60d192b1270134669558da90076033c06580c70e761ce469085491a3a104493c83291a314aae6d4827b0d7200ec9c392d102fa017c08a8191168a36046df826b017a1e6c45a883725e24aac6da52f18d7200ec9c392d11b5205f402f827b1b7e360413580bd019e032c063873b0e724bb62089279065236ba09fc143027e4b540ca827b25aa36b40c8836f00764e1c39d86dd0e721b9c27e92df25d709ac6888d8b09a6)))) (q (q (ReplayFast.packedGroup 6 0x36740a087390d022f4a0a4c145027e117c01d8143029207e46da830305fe0a9c16183051a9e485c68e41f9887e021c09f84671b3a0504135805f028e02f43ce88a310561e64459883d074e052e39d832519c9051609f814108be00ec0a2814b1b6a0bfc1888da4829704fc23386dd08c61b943258d9d00761ce43408bcf0c5236320a2c13f08ce36740a0826b08be10fc043803b00be051c05e879d114620ac3ed8dbf036618a43da81f91a4236d20a0c13f08ce05040a29387162a36020a2c13f08ce11640a083a71b3a117c231843f019204ec37286dd0e72192c0a2822f046a052c0a38d6f17a1052e3c8808700be052c6cb8d73041249b23c8c26704da35a20a2c05f00de35f46b382090c524b3a0a0c141270e34a46c04141827e119c6ce845f08c6116421f808700be1b9436e864b0f2233846768141271a359c136814526821f5a0a0c14102fe336a676c74b0e92025421c4ce1a63e2f423c8c13f087e021c01d8147028633b43c88141271a360417f83111afd050609f84671b3a117c21f8ce302823382676c13f08ce367422f843f1b0e35cc0a0c26d02811e4601e832501321e4c3c888a3116a20ac41f8cec9aaf0dbc37286dd0e724d343258d4f1aae35043408d64a557350c9c68cda9bb30ecc2374dcf81261cec39c8411065200ac3a48d0301a203ac8f04d77a662069a6b1d3191a3d354e1d583a71b9e17446e64cf591921d52676c05f0e760e9c672c37b099216bc2dd84748297021c02f80bd02961f446b44cdd9aee17446ba47d181221e6445987d10e7208bc1198235035206ec6ac8041041e07420a5c3250122017c05e879d114620ac01d873b0e7218a43da8381099216e422c82331b3206a467a41418122021c02f80bd027e00ec39c8231271a08bc1198235005206a40a0814b044f1d2c39d874708c616e42da80d109be03cc2f1414b8f3222cc3c7808719ce33b20a0c08700be02f43cd88b50ece1e64459878f029601041138d7319c20c940a0422780be18a41028cf682971e6c45a87670f3222cc3c7808700be358c66e8325007a05060a08096828b00ec02f873b064a18a41c087b50992362422c85b8827f1cec39c8145029633949068dc9027e089c6dd87dd1a9737646a5826b08a2021c02f81b3176618a46a98cf6844f035407082269adf1ce435b8bd2827f05140a58dd90e721cec672920d1b9211446c5813f175e36ea09fc13f19c9354e1048d9a99cb052c67280dd1aa535963148bce99cb05140a58dd91ba211346dd8baf1b161a046728d4b9af2352c58a4ce5828a052c6ec8baf1b16021c09d87391766366c1048765269e2a025d9c03b1ade0bfa5d7c0870076017c39c8091256e35e4119830304da06a40dd82a71aca08140f887df10d21e8405e87dd82fe354a0a0c1410031052e0a2803b0fba33945d780dd01aa03840a58d9316292ebe5d7814519ca367413592d9030e021c02f80bd0f3222cc3c7883d25562c546c88d35176649e40a552ab828a4b640438187175e1f746728d9d04d6017c05e8799116620f401d8d03255636dc95a8da6a4f308e46734d19818a0a1a672c7dd0076346406e80df01c233946c9cd031aa134665d781451b3a09ac39c873b0fba483496c8187010e017c05e87990f3a22cc451883d24f234646c94d25a6f635aa68cc7db04d6024c01d873b0e7216445d98d1908261154208802b063e034469284810d6e32826c9cd9d1b6235c46c98d94a4f3051496c8087030e2ebc6ce826b00be02f43ce88a30fb61e64459883d0e721cec3ee920d0076340c93c92ab8e721cec906803b17664a466d882ff0622368a93ccd191b8936fe01d8d8d9ada363417f4d21854e0c0a681c0930e761ce46814d1984d600ec02f8d751b6e06cc3148303054e07e2681c45501e64a442084bb3874e34825d7c7390e761f74906814525b2061c043803b0dba1b9c6ce8baf270e34646c0830305fe04fc15382c3060a344427e8d4301fa134c90b932b02861af45d94baf9a0605146ce87dd007604fc5d78c9704ce09b417f8d691b1b0c446b54baf8e761ce40498233006e104422a81bb045e08d436e920d0dca192c96c8187010e017c05e879911661e3c41e8ce7175e02a42c8930d08e635d43148dc49a071ce439d87dd241a051496c8187010e017c6c68d671b0209b409f930719e31ecc01d8303054e4b0468882bb1afd339667284191b3104fe049803b0e72034c06f80d501c204fc119802901a211546cc938d19e1339e01e809a975f33c46708ced19ba0e9c314820519cd1f760a285491ba61f746c3826b25b2061c043805f175e02f406e8d4e975f05142a48dd30fba361c13581870076017c3ce88a30f661f6c6da830305fe0a9c66b8d031ae51f760a285491ba64b640c380871b7e2ebc3ee4dbf81be03546cb938d19dd364e10487648fbb017c39c8091256e08cc6b98029006e06a40dd826d1ac602f410280410f3233dc45986210fba4c7a66bc05f24e608246d283111b2d2ebe06481450a92374c96c8187010e017c39c92b7046635cc0dd826d1ac602f4102804119ad05160a28461269905169aa8739028a1b223dac44100be0c941d3837c828b2ebc6e88dd5019211946e48325074e36ec0a28d8b0f6a49e496b4775a4e61b143ba47b580760c0c1d38baf1ba20c94220805f0e721ed41be86c58c42) (ReplayFast.packedGroup 6 0x36c4036920d1aaf36d4068873b0e7202449d6899299f336746b6873b0dca1b741b786290c96324a672c0091b6e35b409e873b0dca1b7422b845b1b62192c6ce86291925336e39d843f007616d409e813b0e96348c6e284190826174423e81771b82499c6e383b71449002600487bd887e110c2238441269a34fa004cd6d0012021c01d805f0e76336c2dc85b5269a13242dd8c9719ca0e9c8eb87bc99b704f4043846308ce117c6d88d9d1b6a18a419287650f6929fe45a88368f7b017c1d38cda801311a409e808700be1cec39c8a7f001233b46dd8d6d1b62061c036920d1b6a4d3464b80bd0f321e6c3ce88b3116a228c3c187bd106e1ecc1fd831f002a33e41cc83bd071e36e426484e70236345a676c73b0e72111422087f4800f017c05e879911661e0c03b800719ed002653f813d010e017c39d8739019210fc6dd8db1030e48342328db5192e367405e87990f3622cc45a878f106e0fec0048ced07fe3602676c739271a08bc6768ce899f31ce439d920d027a021c02f874b0e92002400a8077029a08140af8d6117f210e2676c235013529fe043805f08860e9c53f934d192e36ec0c380bd0f321e7445988a3107a20ac23a859519b70dbc1bd837f063e0c946c6931f1ba529fe1d38443010e017c6dd8d6d030e29fc6ce8c970c5202f43cc879d1166228c41e882b08ea16541bf4a7f888604f4043873908c236d419287650faf1b143da476590520aee45a883707f50506674938d1b0104fe02f8a7e827b00ec09f813d01a6037406f80d501c235246a28cdb05fe02346a8831108b233e209ec13f05761d9409e934b162904f63b282bb270e04f40a0873b0e7236c49068d3b19b24d7c67647658576475409e873b027e00ec0a085b50b7201bc3b292b506060b0c3eb85d1026d1f5e3a587471ade37123b2c141027a0aec9a6803b0e7604fc2da8dcf26be476215dd1d5027a1cec09f803b028216d42dc858b0fae355c93487650ba20aec97792f500764cf215dc6dd0dce13e415d8da28ecb021c01d873b0e7235d46cc8dc51ac6082490681851b9a11343b292b31b1149a66ab873b027e00ec0a085b90dd21b7417f8303062249326abc7d70d6a04f439d87391b6249a46ab47d78fae3672948c03b05fe1d1c99e831ca3ab050409f873b007616e42da813d23aa4d346ce8447270e11a426480870e961d1c9488303054e0b0c6df85e309be361468d826b268d4a460a0813d23aa4d346ce844723b307d467651d588d204f439d813f007605042da85b90e961d1c3eb8d9d088e355c694814b1adf137c2f1414b8dca1b7439c8d71029636526abcc9719d934a639d85b50b721d2c37486dd0e8e0bfc18185e30622138c1644ced827a04fc39d803b028216e4264808700be33966d892ef1a2e03f40c281f9817a4b6c08d4147811a10e209ec13f0e7600ec0a085b9099216d4043805f027a07e40a3934d1b3a2c542288d9119ca352413383ab02fe337605e87990f3a22cc4518783105629fe03a800906f5051e0fc813d06de050409f808700be1b9436e87d71b3a192c2288cdd0f2220ac451879d017a05fc0a38d451a8218a41048a7e99cb36dc2e88db88faf05049a641f9827a1cec09f803b028216d42dd85b90992021c02f8443074e33b49c3934d1b3a2c546c0826b03f2051c3eb80bc83f335bc672413d86de1cec09f803b028216d42dc808700be1b74373813d1b9e07e49a68d9d1a46354c1358dbf017a355c6da8d291b99355e3408d569b7f04ec0bf93231a92364e16183029aaf0c943cd88b5106e0ff26a9d3870e7616d42dc86dd0dce36246c08d298ba20c0c16184f883f304f401d873b027e05042da8dcf270e16e4264808708864d346ce81f91b6a361c181826b1a9e0a9c161817f268e3472670c62119c104f60a0813f010e00ec02f934d1b3a11446768d2919ba20ac451879d017a05fc09e8d931a9d04f60a0934d1b3a1144043803b19da34a402f813f19ba20ac451879d017a04f40a3817f104e22cc3c783f91aae4ce49554cdd88a20dbc39d803b0b7213242da805f19ba0c7c1928d8d263e354c1bf4d8d8e761ce46b2c093082134a6135826d192e0bfc6b38d75062202440798cf9a52e034266ec4510e7600ec2dc84c90b6a017c1bd8381075618a466e4ced82824d346ce84510e7604fc01d85b50b76021c02f83a703f21f5c67c862919da09ac05e817f1a8133e602f8141027e1cec01d85b9099216d42dd934d1b3a0e9c6724ced86de1cec39c931f0c52024c2088d67006e08ca672c45119c3475c1bf47d788a247520fcc3a702824d346ce84510e7604fc01d85b50b7616e4264805f064a47620a2c83d08e9050609f86e50dba1ce423184671b3a05046d881451b2a2c546b8814b8c9608240a4cabf0d6e2b020a2c03b027e118c9488141827e119c6ce846308b21b9436e81411b6e05146cc8b151aea192c3148209157d051601d813f08b205046db82ff0622369a0a0c13f08ce367422f843f010e017c39c83a7028209ac0a28149162a36d43408bd3028e33e20a4c13f08ce11640a28d9d028209ac1d3845f08c610fc043813b00be1b9436e87390c96052c3408149017a051c5e9414b8076017c6cb8d73263e082497e41498f3a228c4158799116620f41d3805f0295051609f845f028a05246da92b51b4905260a4813f08ce)) (q (ReplayFast.packedGroup 6 0x2f43ce88a310561f6c15e934324de188410487b51ae50af601d8303054e03246b48d5d040a4b9a003c7391afa359c13282090d8a001a0fbc0c9074e0024043805f0e7207dc6c08233037635b46c88d6104ca082402086b883ef1184004808700be1ce40fad3b703ee02f2004c13d00761cec39c800900d607d421f82bd269a4b646ce844d11de03cc06886bb132523be39d8dd51b9a373c2da42bd887e1cec2218447088233b469f85b51a76373c6e141f5801200ec6df81f500124e1c035813d010e04ec01d805f0e961cec39c82bd1a960bfc1818305054e0b0c68a934d1b5a346c13580bd0f3a228c3d98d4d01e6340c068808d132605dc34088ef1a9e058c6774d1b807636246a18d1101e603f40689217011a058c6714d15810e017c68a8d1d04d602f43ce88a30f66353422b8d1a9a9b017c9c08d1e9a970af40fa800900d604f401d8d41269a36dc6ce80f31a06355a6a0cdb708ae36c268ec7dd1bae115c6e54d159b12115c6c247dd88b611946e242bd83ea00249c3813d010e00ec39d836f057a0c0c15382c30fba4d346d68d1d01fa34546a585b91aa61324135932a8fbb0af4004803b06060b0c15381f5270e04f4043805f0fba36b468e8d151a96116422f8d891b9a09ac6a04d1586de1b74373858b09fa345268ec2bd001200ec18182c303ea4e1c09e808700be347c6888d0304d634746a0c0bd080229fc3cd4d15810e1cec39c80fd09a631c435e932a8fbb0dbc043874b0e761b743a387390dce119c22d8d0d0bbe13f46c48d1f1a8203f42698c7104424caa15ec1f500124e1c09e80870076017c15e934d0fb93436233845b1ba90af60fa8009270e04f4043803b00be0af43eed2f1017a1e6c45a88371b0236dc6ce8d03080236d215ec45b1b6d0aee05e82bb0f3507d6004803b1b7e07d4004803b06060b0c15392b5057a4e1c39c8d151a9907d6043805f057a00243ee81f5017a1e6c45a8837270e04f439d87391a1a0af46c180088fbb0af4004938700d604f4043805f0e761ce43ee92f1017a1e6c45a88371b0236742008db501264bb23eed34d057b00249c3803b057a0c0c95a8dbf054e0b0c3ee8c6d1a2a36b268dd3811a353456043805f1afe09ac05e879d11461ecc9c08d1498db11946d147dd857a002401d830305860a9c17f83051b7e4ad49c3813d010e017c39d83a718da36b43ee8d4b08be357c13580bd0f321e6c3ce88b3116a228c3e3883710561ecc08f84c90b5e16ec20081a71a9d10061928400823f0dec00a8325023e34726afc009256a36a26a5cd4b1b151f761d3836f027a021c02f86dd0dce162c3ee84fd04d602f43ce88a310564b741bfc73b0e720dfa636c2bd00124ad42338dab0dce0af4004803b06060b0c36e836f08ce13f423487470e96177c6df9387027a021c02f873b0e721f7463680bd1a820884643859518e1350639d8bb90b2a2eb2636c461057a002401d8303058636fc02f879d11461ecc6368d1d01fa34a6269811a98db1e6c45a8837027a021c6a047dd8dce1b741b784fd08d21d1c3a585df0e76350c68885c309a631b215ec2bd0fba2ecc2318db08fbb0af400493870fba4bc409e808700be1cec39c80bd0f3622d441b8d0c857b002409e80870076017c1d38d29030a2ecc68b845f1b6a0c941fd8839114620ac15e4d2980124e1c3ee92f1027a021c02f80bd1a521e6c45a88371b76117c6da8d41864a0fea694c3a70fba002409e80870076017c05e879d114620ac6ce8d29057b0af46d04d298b160dbc39d86dd0e721b9c27e8d1709a60dfe63886b706fd0af603582bd03f608040198621024e13241bf47dd88ce11945d987dd1b612ece0c38dba931b11a43a587470b86177c4c647dd88c2119c6a4846900124e1c09e808700be1d2c3a385df0fba02f44c685c31b75263639d87391772321c1108d808fbb1ce40fbc6c50f3a228c41587b51b69002601d86e90dba002417f830306220b240fb843f0fba4d346d692d908a2113498c8d031a464bbc6e847dd887e11a42218d2919d907de004803b05fe0c4494b813d0e761ce40fb87dd131a35d40798d03269a03446b98dad0122264c3408d66931b002409e81f70fba4d346d6803b05fe0c4494b873b0e7226346d18da7241a03cc6d280d10122264c3408d7e931b1f740fb800900760bfc1889297027a1cec37286dd06de4d346d6864b0c52369c4c680f301a11f760fb8009007604f43a5873b0e8e11a469485df0fba35046bc85c319111f763ee8739176635363648d9c99cb1bcc8d641f799ca07dc0bf87dd08b235420fbcce5001200ec17f831103ee368c22b8da699cb0324004803b05fe0c4494b8d5f19ca05fc3ee82271a9933966af800919ca36b4064803b05fe0c446b5803b05fe0c4494b8bb3044e368a5d9cd4700760bfc1828d6317652ebe5d78d8a9a8f00ec17f83111a8d358e043805f04da4a726afc00900760bfc18881f702fe351a0fbcce5001236b401d82ff062235ac01d800906060a9c17f8311060a021c02f826d0c5202f40fb8799040a22cc6a38d5f0f8e4e140d14ce58076002417f831108b633946d341f783ee02f2672c00908ca00ec17f831119ca368a3eec1870fb93396004846100760bfc1888ce51b4a0c943da813d010e1d92672c7390d8900260048db701e604f401d873b0e7233949a68d9d19f2) (q (ReplayFast.packedGroup 6 0x11246c1422180be1e7445187b324b204620fbc00726e207dc0c08d4883ef04f46c8800726e234cc39d808f0076057467f814b253e1e0c45987af0f32099404580f700be02f408d843f089613242dc8dba83eb017c3cc879d1166228c41e87b30d72347c6948dd48297037406f8d44827b001c98b803b00be1cec39c813d1a664dc46ce808f02ba4d6401a8017011209ac3408db5241a10446d8843f08aa117c0fa8db71b760e9c0c48b94827b001c01d874b0e764d540fa8d331b6e023c94d815d004e052c003937126b2017c21f846108ce11946da8dbb1b620c9409e414b829603420fac0dd01c235420a5c0eb02f504f61d384d300ea0dec08fd2a70f05005e003803b0e761ce46998d81011e4ba40ae4007800e037406f8d45002e001c06e8d46802f1fe400340099ada367439d86e50dba1ce43258db10c523242003c13d0076002400b843f0176001c0fa8dad162a047c0a58451265e33cc6808209057907d600b843f2699001e00b80070e761ce411092d91b3a114422681f703ea336a0fbc73b0e721fd20a5c01725b2001c39d87391bae3754228844d19b648346e6411fa572367a00bc009027a047c00b82c31b5a2c543ba81f702960af602f806f0e761b9436e873914f22abc35b821f0d022ab4902920d0c9507de004801705862c543ba8dad023e001c09e8087027600ec02f873b0dca1b7439c82bd03ee33cc6b38209155e1adc556864b06de1db466192cb0ed202f20fbc007023e005c15e800905862c543ba8dad010e017c22c81f7017a061c5d741f78076005c18182a705fe0c14003811f057a115c22c800905862c543ba879d114633c43e8805f041207da161c739002e001c01d8303023e0ffc131863726a60a9c0438d7505864d3468f87dd1a1a03f40c28d268c6f047c1ff82630076005c18182a7000e021c02f8739041249cc3ef88690f4202f40c38d0d0d910ffe08f8007002e4d5415ec03b06060a9c17f830500be1ce46c48091256e49fc1198d75046a06a410482652405005e004813d010e017c39d8739057a005c9c38cd9017a1e6c45a883707fe18dc683863707fe001c15e808700be047c0048017270e336405e879b116a20dc3cc88b30f1e04f46db8d9d080236d420c927919d118de684801687ff001c15e8087023e002400b938719b21ce46db845b0d9a34ec31086371b62342c6de401787fe001c15e808700be088464b80bd0f3622d441b811f027a1cec39c8db71b6235b490682091b6a005c2d98daf06460fea00bc0bd0f3622d441b8621002e33da1ffc2bd010e017c1108c97017a1e7445187db023e0ffc6b68d9d041218a497b43ff8442325c15e811f010e017c39c8d6d1b02367410480910c5223ba15ec17f1a9108869aa80071b6d047e004811f267e363a003c7bd000d07d69068db4800f002409e873b044207d458a80071562052e1048d24800f001c004822103ea2c546d6814b0eea021c09d803b00be35a415e80bd030e4b349778d9a857b00ec02f87390f361e7445a88a3106e1f6c15e8d7d012208cc1818d5d03520a9c10281f0857b1ce439d920d1b2e04f404383fe83eb0884003813d104e1ed41108007027a00ec39d81f5057a06143628bb2857b088464b811f000e04f4043805f0e7236746b682bd0f220824048862111df49b467b823526b51ed61108007027a1ed4413d387057b1cec39c8d9d1b62360490682bc8f6b0884003813d03ea118c5d987390e7604f40038221023e07d49068c970192021c02f8d9d1ada36d41048c9524da1a0411a822f1b0107d637286dd03ea372a110c0070076088418187b5269a0ae463647b580121ed49a6803b06060a9c043805f08ce11946b88dc9041209940c392b3017a4cd46c247b59b2a11949a646c5a5ca345a110c007269a11946d84007801204f437286dd06de08840038b151b5a07d63258790800f088400383a7027a00ec02f873b03ea2ecc6ce85b90b6a1e4426485bb19c107d611086c5270e07d2362c22106de04f437286dd0f690886003934c823f00246c84007801204f439d8739000e4e1c08f8b1504422ecc6ce8d8108be0af66da8681192908860048007270e047c58a81f5a5e21b1208fc0070076119c08f8bb31b264b5a08fc46108ce001c9c383a706de002409e803b00be1cec36e87390dce07d418182a705720b0c27e8827023e098c4778c7104422eb208fc3a7010e017c05e879d114620ac3d9811f1b560af494a48ef9b36134c689482786de362c6c38d11064a4b0426987b90faf20c41bd41f588c20024043805f0e7207d4684800786de04f437286dd000e1ed63258d9d0f231cec39c8c950d6e324a3bacc970f2236b2362c08700be02f43cc88b3107a1ae61d38470800f0e9c004803b00be1ce42338007016e061c5d98d791b360bfc1818209060a0a9c0fb87751b1507de0648739046608bc0d482352405001e0048007043a07dc96182691ad107de003803b03ee0c0c15382ff08c2021c02f80bd0f3a228c3ed82bd19ae35ca15ec08700be02f43ce88a310561ce43eb400783ee118406483a70012021c02f8739000e08cc0d481bb057a1ae41328d731ab2010410780770f0622cc41387d68d730024043805f1ad2365c6ae83250082081403b878311661d8c00c80fb19f90af639c80c9074e00ec17f8305000e08bc11a846100be) (ReplayFast.packedGroup 6 0x9ec92a422f85aa0a1a0aec007198d00ee0048db5011e1d2c39d873900764e341198033141100ee0038cc903ee019c07780810732022c6a4813b26e20604938814b0dd21b741668159007636043408d9d26aa36dc0ae8441017a1e64459883d1b4211040038cc9025e36e4113c5c508dd07de047874b0e762b920a5c06100c6343a004cd331b6a00249c38d8125a2052c0fb8d9d0d021d2c39d873917a632540a1817514c107de15e8d4902fe3644071938719b207dc6d88065017a1e6c45a8837064a4d342338dbb0a920fea110c1b903c9052e0048007045e33240a58009000e33241618220829703bc9c387470e920a1c14183190296089c12f42c381de4e1c035874b0e761b743a387490dce0a1c14183190296097c028808105aa04a409782010bc616bc118c38b09f108be9a5822180124e1c968806b000e1cec36e87390dce2ecc6648db51b0235246dd80ef089615241178d9d25e21a044c78637044211a46d88401107220dc45188b510561e6c05e80d719d218fc028808102560e646dc84f3099a0dfa117cdbb0896001c6648d49270e4d540fb8db702ba36c44c685c300ca02f43cf889310ce167c26984cd1a2e04ac6dc422781de01ac37286dd00a2020416a83eb07a6190410041f788ca34ea0a5c06b05aa4972004cd33001236d40438d4902fe052c9af8d911a92038c6b6806304ca36743a3831b0e7207dc048822f046608d40dd880524d907de071806304ca02f43cd88b50fce1ce46c081b30d0208949bc8ac0829736846b6934b0295065e03380530101052e6a4817f000e33240438dbb089615240a5845b03ee33cc094819683ef3644071806304ca02f43ce88a30fb636040038cc901e2116c6c8826500c61cec3a487390d862efc64a8621043e4bdc58b825b04164aec6de414b9a9205fc0438d9101c6018c1328dbb089602f43cf889310ce1e6445988630a921ad43a3831b196a1d2c39d8db70bbe18dc2e18bfd1772167c18387030eae231446488c7117622dc403889d0296462c1688b6e829719fc34182e30e8a1b6c0b284890ae905063cf80bc802f110499440099a66005c0be80c7000e1b9436e8739010e00246648d6d00c64d941138c971b3a4d7c0a58d81028208c41198d61006e1d943218dbd239618941038db701b633da0a5c22726be367464b80171ada4d946da8007199200240be80c301961a0416181970fee07dc1e9814b00c6001c664808719d2035c05e879b116a1f9c040822500a608f46b041f7802e002411386dd000e332406780c301961d2c372874903ee014436284330c860c9c1e683908587030c0c98220844f09ec00b41f581ae4c4a0d4c53b0bc50026043801702fa033c97f934d1a46325c6da8d6d1b3a36c49b283250c5206a468b80fd00121a046c081410462358402380190ece22d43cd8829017a4bcc06b8d5480131b746b680cf269a36746d886290dca192c3a5873907fe00220d4cd6d019e4d346ce8db10c521b74372864b0e961cec08a8b451a92152400486811b0205049c6816302ee291a00bcd330586005c39c8091046600a401080071992367407780d103520dbc11383891a6a1e420d4c017043a05041188d61008e35b403182c326be36d40438c970e72024411981a91b620c940fa8d1701fa061400c8767116a1e6c05e80d71a9107d60038cc9002e1ce4048823300524e343a5874908f607d23b2c0ef00520084362c3d901010e26077838901011ae6079845701a111ee21c841181e6116406842c3802e4e343a5874926aa10e20fbc7490e9610e20fac03300521ba436e86e702520b1c0fa8126828f4c4404d4017800e1d2c39d87470e921ce40a382c31b02005c0368cc91b6a3674077868103ee08842da85b909be178c1e9808100a601449848cd504be3584674823d13c508860038cc906de01b439d87391a6a18dc1e9808100a24c2466a8a4883ef118c11040179b02051c16186dd002e001c37287390dce192c6648db51ada36c46ce806701de18a43408009179e15240a18dbb1b4229749848081025e13e423d414b80a202020a3cd33002e052c036846526aa1d2c3a481f701de051a0a5c6e90dba0b34968873b0dce4bfc9a6934b087e13f46da8d6d1b6236ec68b832509a615245b28a9f03da1d941c04147828e034200bcd81002e0b0c20892ef06de07dc39d87391b6a352469a8d9d0d0218dc1e9930b029629240b18ce88c6f36ec6a4874b0e761d1c39c85df1b6e170c64344118dba1b94325874b0e7236d46b68db11b3a33e4314868107ff2f3c0a1817514b90b0e9478c18844308841b784571b6a1d1c3a585df1b761cec39c85491a8235246ce85c30d02321a110cdb51b76152400486811b3907de0038cc8802f005c9a641f5825613ca0aecdb701ca35220a5c05101de01a4040403b9b0209a46b640179a321d1c18c800702523322003c017000e00ec18182b9190104f644987aa800f001c9488016800f005c003803b0dd21b7417f830306224db41644017800e00ec02f873b0e7204f46999371011e49c40ae814b006600d407b81f71b6a48342088db1087e118422a845f002e08cc9788dbb011206240fa80bc83ef001c9b88d330e76023c01d815d01ee009c019813d02964c5c04581f71ada4e1c6c08cd90d02367415e822103124d2c6dd422180be088405e42bd887e))))) (q (q (q (ReplayFast.packedGroup 6 0x33c25eacbd506151a36346875299ff2ef438d4cfd8116022467b4cfb810e021417b819f02dd33e6454871e99ef17a43444cf38ebe1d4a176c28d05d933c6245855099db4c1400781f299d315ec2b14ce7864e0f241c74a098346282404b4ce1a57a1e3a66dc169012d336602180df042a0ee403b4cd78bea1a5266ac58302f5334e02183a106fa334608f8074999f0c446484ccd831604040aa4cc98d6610ea2f0c53b0bb717843a785da998f04140aa4cc5893e15dc2d0855c9987079414a82a091830c9c27788c0931b1aa44c64cc182aa4a64083855c802f005c0f94cbd8bb21d4a65dc1950b6d0c6e2fe831a8c7b18ec31e86f086670ccc19886f09973115c1c84cb7862a1d4a65ac48b0a9507c60d59367251207c264bc293053d3246079828699030f2c1c84c71888a2042636c069032203425cac03d07662e52626c16301313066355869a979f48d41844bb3a57a4a825d7c5ef0c2d2e5645d8074968b16143a94411832a104258ac19523d92b9636586c9155b17d434d4a9f8a36125c4014a7986420dea3f0c7d10fc129760c880692689291e0d2809914134c743e449e388ce1b2a4c7c2650c4a1afa4c6c5ef0d3523be3d48792918f17d432348c59a5e11ba461d33103492306231838e917f13ac44e48bd8f26026244dc89b021d22ee3c2931d013122e615382fa916f03c48ef48b5807a01ca459c457071d22ae2e281a491470a7437848a1823647e43b7489f81860bfa12bc2570ea522760de81e491374af43d2489990224a8244bc4b10221225694281a49127046c954814c91230c9c117488b854e4caa443d32100ed221623283270721220e190837c91031ab412d487b864e0f2c1b648798d561d4a439c61506d921c607e817f0f261e5497087a30232068c153830505f521ae3a2832d900e0c2a195c32d06561bc2434c23501550b2e2238470858b0b1437182ca90cf061c9494147810a051a431c06319ed217e03691f490b3060496444f589ea13da42bc32f23ed214e0708dd8909b11149cd484588964bca41dc64d241105660c081588d7301b435c483783024afa41ac181274920ce0428ce69057001c8e84827877a47fa03bc05f00ed01ce02f807280eb017c03a407980be01e2303c6f50c0d182637a860883e3018c0f8409b810a026a112c08904490536043814c86fb01941be4097810a025a1fec08b07f90dee032837a870301941c041f380c607ca08dc06102350476030811c8233018408c43fb81160fea04cc085013112e637b84b8896f1bdc25b471d8de61c72390c6f30e4112d637b84b4904b46548c946038dea180a302c6f50c092086455889e900322ac40047e391561f8a40fc8ab10f11e6e45d879a8fdb22ec3f6476b91461daa40ec8a310ad1f5645187d48f53228c3d44811916633ea3b1c8b30ec5203e4598834900f207c40e4805903e203a3f9c81f0fe51fe643988708fef21cc42f47f590e6214a3f7c87310991f1643987c48fcf226444547df9132220a3eec89910651f6e44c887a8eeb231c3ba47d7918e221a3e9c8c711011f4640888968f9b204443547bd902221123ddc81110491ed643488948f6721a444247af9126219a3d5c89310b11e8e44987cc8d4f22d43534767916a1d9a3d0c8b510411e7e45a87d28e8b230c3a2479d91821d123cdc8b90e891e6645b87448f2322fc3a24777917a1d1236dc8a10db51dd644d86da8d4f224435340198eee00623b7c76f00311dae3b580188ecf1d9c00c47638ec600623b9c06d239107ee03581fa8d2f1ce434b41ff80d607fa0fec06b03f90806035820084670244119422b812208aa116c09104591db604891bc8abf1cec2af469b8e721a6a2b0c73b0ac1158e39d85628abb1cec2ae439180da0e42093c069024d02ae04680aa8d331ce434c469d8e721a7234ac7390d29020603380808ed3023c8d04157811e055a0aac08f02a9056e047815a8acb1cec2b2439380da0e4a1cac06d07290e3e036838e8ecb0cbc8f846c580a6476a361c0f125751a0e0038cd28cff001c668463f800e333a31bc007199915d60038cc488f7001c6604401800e32ea1ffc00719710e5e0038cb68713001c65e437f8d5e1d4a18dc5fb00710c1e3b0875285c700fc06f87a7253d0b5644c87ee859b037c94f42c38d66096a15ec75f236909ee3598432845f01b41cb41f78b6a16dc24f856282971ab412e40bd902220ea038c15d00120c449cf82fe807722cc3dd40098012368200bc0190ee61f7a004c03b001204ec0038071270e33649b88cc91b6a35246c880610302022c0718cff01f204bc6dc8017031e36ec117827a802f002409d93711a9200ec6c880e31b6a022c0038cc903ee0604030938719b201ac047874b2536057c0bd801701d236dc04091cd07a60e640a58daf1b6202f419184d10fae1e8a117c44b2751052e035843f01a101c601d800924e204ec003814b26e233246da8d6d1a9236440c081f70116038c1328cff01f204bc6dc822f2536063c6dd807104f7133c0fc422f8e961b9c2608db91a9233fc6b68265000e3324033818102961b9436e815f02f603a404080171b6e47341f583d31b5e36f46d8864709f212c431384d11899005e071808b002e1714951879882b303e408c403b807600246da8da10276001c664806b01de4e1c6c0822f02b207ec34080331b3a) (ReplayFast.packedGroup 6 0x443473e52f3a23e14fc4b352f180da019c70583a51c014bbe2db8e42a5db01b403480671c3e0e9470c52eb80da019c72283a51c750b16974911f019a032c16f82c5060214ac2db9106a5d30b74973c06900ce04c2972c0cd019616da932c181102145fe036917f074e0ecc7c0517f80da019c700839b1bfd45be2b491bea21b0e9c1d9910c8c2300ac00d861106d90b5e38782d725093afe03680671d7e45bc1df8ea69d7f0e9c1d28ebea2d71ac43a94ebb80da019c75d83a722d545c624484b4a23f01a403382df026d334e1908cd2a0d701b403580671cb641ac1079090a0db01ac0338e5f20da083c8494fcf85be49948b8913300da447c0348fcf09a213ec4bf5171819a032c03680690b6e16d4386849f09f1431e8b890c52176188c8635171a2fe45bc3129170a2ff189c314917ea5c7447c314913aa4cb499439680cd019614fc29585b7019a0304242912ca4cb0b7c16280cb019a14ac2db92650602441a932c2c524ca1d7418c42c5819601ac03482c50e1e4a1417f52dfa4724b7618492db900e233a96cc4250ea54b5e0608286a5ab15f43a94e5180d6019c96a92d720da083472852d780d6019c10382131cbd4b5603580671d6e430c102908aa5a739241018e6ca0e3082410290709aa7354c14f52cf8bda191a966c06d00ce39f410490dea59703340608484827f1e2441683a7027d4b262be817aa5870c841ce837aa58311bc443c88710814afe22083fb068e208c41c51f3a3e60e4295dc4650721155e2ab9252a57349440fd52b780c206249b952b5830a03f40b08892a56703a40404225844a1fac3e886bea5632f5439052ab867e180e2f48602a553160c2ef52a385a2491a256c6d5095a1822950c40d087519962f68664a53f1d3c3a6840708714a7614b82a2a53715a42c8854aa52f0d441b18038a52b1a9417a81cf049309d412452938a62352a556c09301222ab2948c595220d4a3e72a90990742426a315c6b70c554a26846909d0d02429a942c75d0e6149fe357836c8d3b032404980910dbe1c2c34e52798b021d7c43c46658cca185a939c6190dda0a7a937c5271e8549a601781faa4cf1bbc15045238a463d0a92ed1a70ead48560498091131a0234018801d0d56485292cc6ed03ca0a7a90ec7ef0969485e2c484389e97050c9ab469d8d961a727a0c79b114e1c82763cf4b1e82058c7635215887610e423e836c9dd7023404886b11dd54826046808f0b0e05e26dac57f1b6948163798dd89e1f33e43bb423d847a08dc78751cb8192031c049808f239616dc2b04efb9df608e483952038bd218128ffc48b096d47de08a82b0a3eb162c91c51f18f221f6c30151b584ba02fc1434eeb83be097a47cd1b51dd623e28edc2b10efe1c726ecc2f11bb13bae0638eeaa3af1bb41514edf8cb6245a764cec91dbd3bae1818eea9e9b1bfc8eb4eeb811a476c764cec91e9a059c77551dfa4c61ffa8edc08d011e3b7a7f9d21d11953b7e76f8ff2a3b30c946cc51d785621c7c3bfc77f11614756362831ca3a3121421c51cd8b2215328e5c093011e472624f8562a37b00f403a9383106505de046808f0b0605da8dac08d011e05ca8d6c77d096d3d0e386873290432084465479d8f3a12d267fc6f319fd3b7e7a181691dbd3b260b081631d913bc60b38ef0a34307040fe51958d9e1b5426a51938d461adc3cd88c91b853766351821f0f324c9c1724dd7838e0724378476380c606ac3b14c81864e32026eac44d064a18a41c04dd381fa07e26e8cd650af6358a6e7c08b089620426e6c2152149372e06c80e31bbd37262e085c51d69371e0c681549b8b19dc1164dc38e021d5a6e0c465072936fe0dd822a9b7719646214db98caa193c61f4db7a3721c7215ac069056936d628c8d289b5f17a43044dad8de6466c17a8bbc99a333441bd4dab9946153215ac06d09f50ab615686d3056936a62a483fa9b4f1a041fe4da58f821e5404c4da39a5e11c244bc04d112d368604880d09b3f1aac34b4d9d896214526cdc10524a536663b3878483f301840fc4d9780b600e26cac5f70e261bc26c9c263035a08dc1124d9188a2188c1be4d8f831604040934d8b88c60e526abc45d1aad362679e8f3f09be3ce26c2c18125c60472437c18d05f521b62b785c710da21bc42488a9097212dc1cf86d10e351e063c0919a9b071624054817a9afb35f418e4d81a34e1d526bfc53d241535f620885e29af327fc17b8b8a9aeb179c3024d73a34e4d8a6b8c5c91adf1fe44664d6d85be0c626b4c75d0ea5359e2bf84be9ac7127c2af4d618dc648c26afc4bf0dd6185a6aec4991005356617782e89aaf0cbc1c84d558f3a12e26a9c6ed0c391e763f7879c9aa31d6c3a94d4f85be1cca6a6c8cd0eb1352e2bc8499098135262068cc499fb1a8467e4d47909221dc30186d50969154e2cc85529a8b1ad43ab4d43893213126a0c1df054534fe16d82a49a6b15ec37c85ef081a157469a86949a770d7c2634d358d6a162c3aa4d338f221f9c3444d29892e1302693c365098d34961b2861c9a47162c2af484b9096202268fc5ef0d2934763af83189a3715ec206855c9a2f21242ca8d1590da171a689c35f242934462f980389a1f16442a74d0d915e1c7a685c6f90e3e342637c87818f022292683c6f90e3d340e2f985f1007133ee2b88cfa9a0312642ae4cf18ad6)) (q (ReplayFast.packedGroup 6 0x9bc104906a9ed3001c3a941f186020a9c0f84f5d9a12300a7a9cea9073a3a7a1bbc265035608fc0a3809b06ee1e4c99981f28aeb019c03885749e9306040d34f3f8ea601c60668067005636340384ed38ad647fa716c02b003649fa6c2d051074e414a6c0d141199e43b24cdc72d121f1d4c324c6af0ce90dfe015801b06fe0db2308d061074e416a270c71b1b022292249c493077a0efc8b64493a2ce0f048b442fb8c92184403680671c0236147c583bf1f223dd41de8f8d0e5a0bec4d188db076603848bf806b1eca017448784e106ca25d4249899a921f01b40338e01077e3e448bf806b1eca0e64439890f1eb10bee308806d00ce38046c28f8b077e3e441de8f8d01c245fc0358f65073200ac00d853110e60db417d8f5889271bf438d88a7114a21dc427919509aa181c2498495008206ac6cc93669b0b019c03686111f1e01a4690cd21114518461cc80cd018218441d383ad075636147cf8f9b1f4237f62e884849b0b18441d38649073236149658f9907320e841d583a71f063e5c06680cb1bfa3d6c71688729bfb01ac7b3890f840a243a6c2c3990c220e841d583a700d600ac00d8dfd1b0a3d9c7c18f971e9e0374298887306da3d6c17dc5ff05f537f603383ff00d601a402e8f9d1f323da479f8f850bae17647a980dd084e104c6fe8f951e92112419292cd0a8615741fd84bb107221cc99093671eb937f607e818101ba104c2148f951da61124305c1630c15361603380691a43174409946118c92019c3088fd511b613240348df31bf60e64065805d1bf24b2c70284431bea03946c28d211bf93f5603480670a4a04ca6fcc06700d637dc06082651bfa4e3c6fc41b5836e06d43ba4e098e361dd44524e079c0e0e8c702461180ce382403483ff073204cc7ea85cd0ba2174c2988e0522fe4bc430887529fab019c9728e088c930e6406680c100ce16ec0098649090a3812416c82d260247e4982800d02353ec61cf8e989ed717a435086049e5717b430c4ee18dd61b7c27c4ebf8cea19cc2f6861c9d77030433a86b1050521b604381f48c93004c1cc80cd018221b432483ad1d6312147cd464980260e6406680c100da3ac2322c6490dbe1912436c01307320334060806d10da3ac62428f8a9a531614694486d80260e6416283a125963e0c75883ab07320e849658f8300d63d9c16288731eb608144364d89a23626561d0911085f7010417d48a387324b2a439c02b003621ca436c91910da2422009c01325cd11b626485408027265403680690026228c7f140138026265406680cb00da11b42db8f8e8c17021401e80990f261e3c99092e1102201cc0f5811888db004c1cc82c508da2654979860b0a8212a41d980cb00da009c01f80f91146416c8ae8181097612f44778f2b1b12057c0b09011083e15740ab4d8980d601b485d803f02221ea409e87cb0f12068c9b382cd060a421c14490f291df05a447748a380264b92307c60f1fea059c776460f82d20584770460b877a033406585b71d75004e26492f307662654235846d073201b403580690056006c01484e100260db48bf8fd5215e03e482888370f6247e498e878926ce0b3484090e90c160792270c06900ce147c0994013a23e004c26483b3077e0ef4036806b00d2456c8ae917f1faa457c85784e109b603e4828883723f21e249b390810c1a228a305c23504a620cc791401389920efc1de911f00da01ac03480131d7e42f47f2916d1f22138426d80f920ba20dc8fc878926ce422430788a28027132488f806d00d601a497f80131f76408c7b2803f01f220dc3d8928100d201b40358fbb01f2032c013810f02be05840aa8ffa8027185430585ff00da01a40098d891f6200fc17dc1ab040a4d9c3c2879f03a9004e2ff84c900da4a1c7b5823500264d9c8438f5909c2136c16686f120ee41fc06582b706220bea009c06d00ba1e0c3c292bd0f3e046c08e800d000a004c07c88111eb207ac0e94f6b818201b47b5878326ce3d64166907704fe0c4483f4f6b80da017401492bd0236003407c881104d208ac7b5528780da02dc0c09043203208140f882a7250d4bfe034806702654bf637c8754a5ef103434a52f3932a019c0368ea725e611ac23680cd0196380471d92f725f313242db52f780ce01b40348e19030203e40358e5b019607e41328e8b1ce60c4417f52f380ce01b406680cb0116021c7508e290ab216d27e7c6b3015210f24cac2c507460e941cd89bf0e42229c4528849234e26544b6856f096a1b443ac4e9d8c4219ca4cac585132a0b141d1839b074e0e647e7851f1d62033406580671d3a131424c85b09f9f0e640338e9b1d630d9433a4995858a26fc1d283a30e42229c4248ebf132a019c1d283a707463f3c75e4e2d8a3e16da4cac067074a0e8c1d38ebd073611ac1cc82c50a8225b4264856f096a38b424589949c5b0e941d380671c164bb475f92eb0302150c07c92b5023638b43d8855914fe4b4c75842bb81160c9415d52e98b0e1312969c32507f5374e0c28dd2a59b032c01391c102ad447e06680cb00ce1cec2da86829bbb37746ef81671c4137760b481611bb93f3e28f92e491df02644778110858b3f3c88f92e9058a1cb49798537018201b403592d32136245414392cca5a70e64060806b00ce00ac00d83a70736395473d836d122a185414392d2a5eb) (q (ReplayFast.packedGroup 6 0xbee033806d00d20ddc71d82fb026523be02280d711dd0bee0ea806700da39f4033806d0ba23a9c2ec858100d238640c0806b1cb618dc7458ccf1ce6038c4cd87531bd2011417d437787320334060848506ed20ae37584c486ef019c0368ea31c760ddc2e1899e86ef01b403384c9019a032c2db8ea6856b133c283850b058a268a0eac0cd056a03041cc848503aa0ddc4154df780da019c71c8e3f073638ea6fac06d00ce37d474a8ea307623aa26fac9711d3e0e6c75b4df38736397a6edcded0736379a6c4ce71073639da15ac37700da019c15a8e0093371764216875285f70304036806700ba00a435986ab082e08b47508e69089609a40a38239050639ca15ac2b503aa0ddc4cd82fb0732019c6ff839f1c1614f4324490f80ce01744878d051b96035c6f2490f84ca243a335c44f019a019c41883810c4218a433586cb1d81266e2eb882a930f01a40338e170736386a4b8c3a51f610bee0ea8377056a0bec27e87530bb220ae033917f1c0913f62c580cd019601b403480670056009c37386dd0e7610046c6925509fa134c4158970921f09a4732466b8d5e19aa305c39900d2019c2008e1707360e7c70d8e1f0bae17644cd43c580ce01ac23d890e86ef01b403583771eca0ad430583c5130e17642eb8f68930f03341e280c1073212121e2c3c507660ddc0368f8a9187230c039460b878a0ee41bb82b50732182c0368f910fab1cb4324460b878a010c1d9837703aa0bec060806d00d201740148d891f96105c0c4911920761acc355842d089603741168f1b219a09a40a382390506437a1ffc23f01350f161bb81d500da3e020fac26503e90dde1d383a105f6075415a8399019a03040368377078a362424284d30a4a25fa1e2c2fb07320ad40ea83a1074e0eb41bb806b1ec63e1c1e2872d0b0214947658fa11ed90f169658f8286ef01a479b431580d6019c72f80e51c61075617d81d5056a019c1ff87d5062a16046f98377078a0eb46fd8f9a878b062422780cd00d6019c02e8e051bee261c70584130852189c7018ddb1bea211419280d710524c0453f930507fa09b433b86c91c190dde15a860b0faa0ce427f864d0e5a0ddc1e287dd115a1c844df4377856a182c39682fb03aa1f5418a8df309a606242c0844f073201ac76583771d8610a420f8f671ee63ac47c94ec380d601747678ec31d8a104c766808b1fa90dde1cc844f0b0237cc0c4872d1d960ddc20980d5010a134c0c4844f073219d433986150c423ce4035805d1faa3d54107852512193ce6035805d1ebe3dc47ab8845023e4d9a1bbc3771ee53b2e03383ff1bf33aec73f4df38b02019c1ff80691bf63cea18ac7d503aa0e6417d8069062a134c9658f3a862b1f5403383ff05f60754227860b07320ad403580691be60eb46fc92cb1e763d9c0c483151d9e10bc20f84311f2639fc7b98eb1811601747ea431580ce0ffc1cc92cb0e5a0ddc7b98ebb062a39fe65b92d6862b01ac7b380691e76032c02e80270b1215ec0ab8f4f062a3d121bbc0d5007a01ac7b3805d003600a4104826506ee051c7ad82350c2a07926fcc0cd01823ac26f9c067259638123eac2fb03aa113c3058067074e1f5403389871bf201a46f9818900ba1de40728df48ef31de42394987810a022c6ed841f1c051f562e18df483ab182c15a82fb00da261c7c5806d00ce38041df8f911d961cb40348f3903121114070806b1eca0e6402e8e7f260a1f5433a85ff0c2a3d64020820503560752765c06b00da3d941328f6f1ef20c4496b4e7f80da02140458ecb083e3e2270ec21f2315261e15a88a30bae01b403386371bf50c5606e83148c17261c1cc860b00ce057415a92cb1bf7109c65e498780da019c6fd8f75074e3dda305c06702ba0bec03687510e9e1604212857b08364b3470e860b223644648018549130e170c81d4e1d80ce05743a8874f0af64b3420d84250b023a0473f8e250a92261c2e18e348c17019c0ae875107320ad425e874f0af64b3420d842505f6162c0368069074e0eb47e69125200a44bc269854910e60a7c4b886ef0dc613f215ac2b50b02182a6e4c6fd0e3d1df63be84b48c170e649658dc8862b03f430542b59b9201a470e82b507563cf417d82b509a6162c7ce42b585f6162c15a806d00d601a418a90b91f2e3eea18ac06d00d23ce417d83150b160ad40368f8d1f2e43c27c6c2651c3a082406f82fb0312228c2c582b5251a0a9c7c6806d228e17747fac0cb0ebe0c027eac0df0412099440881f90f0600140394fa189a608244864f8d899e243270ec2fb0b1601b403480671f1a3a9470e84d31f3b0ad44bf4f8d9f1a0bea1d4c3a9076a3a527c6c58b056a01b403480671f1a38647cbc4cf12fd3e362c582b5099a25fa703c4d312fd37260368dc91c0e3e341de8f8a9c0f0eac1d38f969b9301b40338e071c010c560348067026e0bec6e4831525ad3e667cc915b0782457a7ccc3b7077245b27cac3a1075a0eac8b24dc980e2162c3a985dd1b924b5a720c3ab1f2937261cc92cb00ce0c446e48f9d1c820e8c1708ebb1f3139062c582b500d2019c7208eb31c3a170c26989749f3b0e9c1d5914c9b930e64965806d1b92124c1708eba9b93162c15a806d00d2019c71d8ea51b92386426789749f330ea41d58eb69f2b0e9c1d6917690c706cc4314f8f847e20cc9c180729f0b) (ReplayFast.packedGroup 6 0x458c8bd88359c5a23a2308c0df007e01cc3c292810f06149429883a7074203e41cc806b00ba18440f888d5121a42c4829837504ca4992308c0df007e01cc3c192af257a03e40358611074e0e8485890532106099441a461181f2037c01f80730f064af412a83a7000e0e640358e2d0c2223a4860461184aa0e9c003861111d3174c3a94835906e06ac1bc81f28c2301b42ef8611229e20d41538ff491a705a40b08ee2917309547ae48958eb6178a3fdc58b1eb91f7618587b7902e183e4548c0286230b147ae89a28233011404280f903020ddc06b87930f1e4b843b5881103de046213cc427019a03046488485084a33ca13bc5d90bae1d4a12ac18909a6046a0f8c8730952044a0dbc1b707660ee48b441b7a2b20efc8af41b5836e075403681b5207607c4819827705c6095403680670c6e39fc215842f04f10b8e060828284ef01b401f8eed01aa09dc1718793012e08d40608cca85c709dc0368eed01aa01a47d680f900d6408c01f839926421ea403993670222083480c84a9208641744398ccf04f341441d9905884ef01b40af8d0d0c1d07c60ea806d036a06dc065802704f2057c0f881550c1d07c60ea81b7036a01b481d827902be01ac81182cd0f06410c3c587fb255e099410480df0732030400d80ab046a09dc18281f120ba0efc1dc9059085241420f8c06b00da408c033806903e24064127902902664c543968e9c83e3032c0f8427980da01a47d680f900d60b8c81141b583aa06dc036806b00d203740da88b9062209e405c81811f763f7c7e2846b059a1e3415ac7bd08e509e60db81d501ba00fc1cc806d00d601a413c90b71fbe43bc07c82cd041209943c188c3257a16ec41b82b522ce23544cd4279836e075406e803f073201b4035806907660efc23581a50f964c843d4807304f21f741668fbb215e1edc85e47dd80da01a487490f51f8a1ede43980f909520442188d2e7062211ac0db83bf077a1edc45c81d501ba00fc1cc87dd01f2060444a446b8b7611aa3eec06d00ce18dc0348fe11fca1cb42c48df886231edc0da806d22360c440608d8304fd1ede45c81b5036e0754036806900ce04c40998d0d0fba403c3db8311862245123dbc06900da3f7c01f80cb00ba234c3c192bd0f6e0562469c06900da3f7c03590b701ba032c0609367210a09fc12982351e4e025c43891448fbb13fc46981b703aa037401f839900ba0ecc1df87d50b7614c4292853d0fba239c47488fb0306111424486fd034a1c6c3e587c7114e229499092e1102221244278073096a13642b5815911d607ac03680670c6e01ac85e857b1a431cb46fc4d0d804e032c0aa4ccb85b609fa4cdc18101f2037401f805d0f061e143c492bd10224a043d188370222069426484a90b76164c1628540917306d40ea80cb00da009c0af81611172055480748b9804e057c06581d5036e0ecc0aa88b891e315ec21c48b982c2037403680670c6e01ac034805d0c1e3fec8018fa520120604217841f0862403473f808b08823ff416682652589216613488588fbb13fc29885250a7a239c47488fb09121bf426a87f51a191f5623588f08f6f22e48a241b5836a0604034806d03063f8c0338d20836b0e6406680c1036a12121e1d38305990cee0b4927706ed09e67c2806d20d6081483b41b58f6e09e40da42fb8bae266a0dac1b703aa037401f87cb264201cc3e4931d08d201b4035806900ce017466a82fb11a604cc27f85310a4a14f447388e911f61bdc24486fd0cbe1c6c45688a50fba213c1e184d9067603e41bb8767036a3c0a3e6c0c1196e09fa3dbc5bb036e03740d282fb8196057c013806d03aa06dc13c860f02ae15dc0b48f1b07320bec2138f23076e0ee479487d51e590bee034806d00ce18dc3a985d9026509e603680670c6e16040348067133604ca0dbc06d00ce18dc0ea80691c3203e40db82fb1d4a38ec0c0811b25c21f2c13c87b71d46175c66580d70f99332e2eb85bb00ce01b40348e19030218dc0d281690f9b266c6f447b78b76019c03680691c32060407c811b25c21f2c3dc87cd0c6e032c0608027003603940d2815f02d205846f48e290156055c2c086b30a861d4c2e98ea7088a167a13cc06700da01a470c81d5036e38ec0c080f902364b843e5839925963a8c072846b034a057c0b482791bd111ae2e1801284f3019c03680691c32060407c811b0f6e1fec23582791cd111ae072806700da01a470c818101f2046c97087cb00d6396c0658027011209a40fc846b034a05540b08e2884f3030400d80ab046a01ac03680671cb6332c1268e4d1ce6080c13280e304f10dde0b483769997030400d88df849e02aa428c08903661d9a3dfc04506ef035c04c42fb80ce01a427f8132836f06dc97f42ab8f521efa0dbc4ff06ee14c429e82ab0b0206da155c06700da0ddc17d8ea31c76174c753844506ee1d7c033806d00d238640c082fb1d4616ec0358e5b01820aac1438e7285570394132805d11ba1de20dbc1d500ce01b41bb8e3b05f618dc1cc80c10036177c3a9858b1bf638b43268e95036e057c0b48de90d6602aa0dbc1d5009a019c03682fb1d4603940348e1903020ddc2dd80f900d6396c665805d034a1f2c3d492e102220564244833b05520aac26a88510fea1e1c45781b70e42237c3b54dff82d2291a6fdc06d00ce3aa44df865f1229)))) (q (q (ReplayFast.packedGroup 6 0x46a0d8c00725fe4b9c0da81d50732019c05b8df71bea06043968ebb05c64b5c75f8235060a094c6ed804502d2035c50441af80d6019c6f98e58816f0e6406680c1090a0b8c2eb85d90d663cfa038c071019a03042a24007a5fe4b9c0da81d507320334060800707420b140d780b70852095c818842d036239fa12bc06b0852408407c80cd01820b343c192bd04aa37f482a40b7835e0b140da83ad0742075401f800701f20e6403580b7204e4084772846d01aa404c13c901d041e3e3a05bc1af058a06d41d683a1000e4bfc9738399019a030405b825720ae15163968c911d7612142eb8cb684af001c21384251cfd02de0d782c525fe06d40ea8257016e035406f8ee6816f0e6407c80cd018202dc1668783257a09542a28dfd1de515161668785263a00fc2a2809a816f0eb401f80f9073201747739037016e11b480a4545846a03e4166878525024c741d6803f073201740138029016e026411c815f02ce15140f8822b2059151680b8dc71fdd095e0d781b5075a0e840ea92ff25ce03e482b90310e5a0b341048783257a22e448c41af858a4bfc1cc80cd018206bc0d8c5d7090906be16281b5075a0e840ea92ff25ce0e6406680c100ba06bc46184850302037401f80f90b7617442ec853104ae06c46ff854504aa3c7c6678f148a8b037406092e123f21f2c3c481a726ce0c141438f1710e63be20d8c18101f206c497087cb034a069c0b4830519223c4212bc5bb0302037400380c1003610a40d892e123f21f2c3c481a5034e4d9c0af830501560a1c12b9074836309546c041af8302037416281b5075a0e840ea803f25fe03e41cc806b259617442ec85310a4a14f40d781b104aa10a485941b18b76037400380c100d6006c97087cb034a057c055842d085242d412b8ebe835f4bfc2e885bb0302075407c81b500d606bc78090b302d22ecc12a41afa5fe17442dd818109fe075407c81b5073201ac02e84130c221df44398dff19be3c147848ef708920c94269825513061ec43dc872114fe1d9c41888a707f606c40d788450a8a1bec3c3477d81f23c2c862837719c20952308c08501163c121b9c8e702210b160da83ad074e0e840ea803f000e4bfc97380f907320334065806b0c220b141b980dd0efa1e9c86190b10e5a1f340398df9212641b447581f10a3e1e9495e82550b6e43023e6c3a7074201ac85880f9019a032c3c192bd101e095441b90c109920dc41ba841f0b6242fc2a183fa8f4f03741cc83a1074e001c02e88c30f9a21a439687a711f637e487547a7800e4d9c3d348fb80ba230c1d3803f000e03e43c192bd106e0dc4218841f1cfe43dc83c808b0ec521a606e83ad074e0e8401f80f900ba458c728908b00e606ac3c18785257a107c41b917506e2022c3b347cd80ba230c1d083a7075a001c4349163086243e412987cc9187060406e80f9059a0824132878326424af4957883706f20dd46764869830203741cc83a1074e001c07c805d0e5a21a46fc90eb059a082413287832642235498292bd06ea20da434c0dd07320e9c01f800701f201740f884310f4a04f473f92bd0f12107c03982cd21ee022c461477d87320e841d383ad007e001c07c806b10d21df47928f071e6207c4396813d0f1237e41668f128efb0eb41d383a101f20e64035877d218611b4858477d82d2021406e803f01f201743be80731136230e0c080dd007e03e40ac883703d607a41b88375254921a606e83ad074e00fc07c806b00ba230c43490c3016e422a461c0dd074e0334065806b1e0e3bf49b38783257a095441b92f91e5d21a639680dd07320e9c01f800701f205a443488c300e61e0c3c292bd250220dc08884c911cf12a42a048c39bf241b2434c72d01ba0e641d3803f000e03e402e80b70efa0b343d3cdf920f11df60b4803f01f21e9a05bc085016d0dce1cc83a1074e0eb401f80f900da01ac02e8d85204a418c1b98eef010a0354236901b016f06ac05b936706e23662236c0d5007e006c014861503e207943d482350f2620ca1b9c06b204a00fc0038373203607c4218813d1cfe1e24166903486e701ac812803f000e01740d58431083e39fc82f903501160c946cc82cc816f06ac102808501aa4d9c3c192bd255e1d8c08d8373016e07ca162c1d5036a4b9c97f8611075a0e9c1d0803f01f20e64036806b00ba0b146c2902520c612f421788731dde406c20d808501aa4d9c0d591d920bd0b160da83ad074e4bfc0ea80f907321df425e842f10d2095441b82c508d921a606e803f00d61ec48fc931d0f120ddc0398f071e6208144398efc8efb159c0da83ad074e0e8497f84ff25ce07541cc80cb004e458c39685890af616140ab85412016132495a816111f6239c390848b0ef9216642484b48c23160429e85310b760e641d083a7075a001c30882db10d221644cd916290b30e9c1d68007018201ac00d899b2186418c461815f02d23cc420f80ab051245d41268e512116022c224885921b5230e0c080dd007e230c0d28e510f920a2498e83771e61266e1cc8df890d300fc060806b0056006c81a90f921d6424c06e818106da21cc2ff9079040a4d9c0d588c30f0a057c0b4879f1e2621a40e946118a620eb41d383a107321844475c26f00d60824861906d10e642c2308c0df0a620eb41d383a1007e001c07c839900e61e0c95e82550c22) (q (ReplayFast.packedGroup 6 0x4b9c0ea806b0056006c014803f074e0eb47f58fbd0e5a3ebc06e853106da21cc2ff8fb3040a06ac9b387830f0a203c98e879f06ee074c76c82351bf2107c7e38fe7046e112419283fd1b8a3f0208cc069130e0e841d38fd88177161426240b78ad6122c25a40198ad6122c42c40178eaa46a438f4013808a37fa003d2ff03aa03e497381b5073201ac0338007035e04641b980b70026021404a804501b6005c00c87510e9e160425e857b10e64b342c48ddd0faa02647188e3d1c5e012e3c783250ec500660ea81b525fe4b9c0038119035e02dc009801701b60254042844308d20dcc1cc80671a42012c0d88e33003206240a3404b9c5a10e200cc1d5036a4b9c97f8007035e046405b85310a3e4bcc12b4017874a01ac033805d25d602ec7314013836a075497392ff000e06bc08c80b708d20dcc035806700260c547188de308d6019c0358e31030203e4013801702364b843e58e57034a057c0b08dc71c45005e1cc842f00ce01ac06680cb0992134c73082790b6d004e0ea81b525ce4bfc00381af023202dc1b9839901f2019c02e80130a62160471680191c7a4bac188808b064a21cc73f83791c5e38cc02581ab0406099400b4019873206bc97f80130a6207540da92e7000e046405b8e2d0b0214f429285bb074a110c1b984ff01f2019c1ba84d30032056404588e91d5d05660728181088601743bc4019836a075407c92ff09fe4b9c00381af023202dc22183a50026149429e853106ea0dc407281810b760174058837f0f721f3c0ac81a503d607bc00c810d12110dfe0da80e50b76110c15a437581ca06042dd88d913060dd408d4013836a075497392ff000e06bc08c80b7074a110c27f80f90026132428f852b06220604072846b0236236c4d18375a5c207e43e58265034e069417b877b0e410c461cc844301f20334033805d1c7a4bac045832510e638bc02581ab003220c405e8dd507020ff4723862103e319dc3664013836a075497392ff000e06bc08c80b703e2095c703801284af001c0da8067019a032c4ba84d325dd07c60ea81b525ce4bfc00381af023202dc235897509a606d40ea92e725fe001c0d78119016e0e942358310816f01ac033805d03e202dc72f80bb1c7d02de0f880b7008a03e4035806704ae0cec7184257812a0e64033805d017638cc6e5826504ae062472185d12595095e02e80bb008a025404280f900ce009c12b931d1c6e02640af8dc71bb902ee022808501f2060406b80bb06ed07c607c80cd019601ac033805d03e210a46f58ddf1bc6022c2248325030202dc6f280e304ca0b8c12b84c909a629fc6f783fb0ba2150c2d841f186e60e6407c806b00ce3ab472f8e3f1bda11241928181085e07c473b837502361ee441883810c4e348475b437580ce0dcc26484d31d6a4b9421782798a6220d20f8c399085e06040338ead0892022c0358e5f01f20174071826505c61dc426484d3054e3ad474792e50a623fd41bf4119835e00ac0668d8d25ce106c20e8e7f03e102ee3c9931d25c2095c08d80bb06e204620f8c1af083e0e6497f8413000e06d4035806703e202146f68ddf1bc637941d2846b1be2236c29888731bc2080c46a41f1835e107c20d8413000e06d40ea80cb00ce009c13c8e3f1c66377c22192eb01ce051c0c481851c8638842ac817b02ad051e022806700d638c413280f90732017412b8147250208fc0f88e2e84f306bc20f8413000e075407c81b5019601ac033805d004e06040d88ded1bc6379422180e508d60994171827909a606946f7815f1bba0ade2ac81568363060400381d501f206d4035806700ba01140b480d70f7e37fc98e846b04ae397c1328e76835f4bfc0d781b10732105c01580cd1b1a030413b8484845b17442db41b1836a4bfc00381af056e06c40ea80f900d6019c02e8029045a38f472e8e971cea0604190804d01c6099412b931d0ece21440d58e6b1c9e08ac11a824f19b637aa171c18101c607e2116c1b525ce0dcc97f8007035e06c40ea8399019a0304171848506e60adc03385d70ba2176429e822d03020624721422d8ea60c94224839900ce00a466486ab045a0dd41cf83970c9239121cbc06b00ce0e5c1e28e62872f0c94224806700ba04644878def09a619aa1bac06b00ce017472c8e390232379a1b9c0cb267a002215bc0cd00ce00ac04582b71b1a18fa15bc2b705c70e6406680c1058b0bec24242b7811602141cc80cd0182019c1cb8deb082a105c65e848484af1ec412b938a835f06d400381af00ce06c46c4826525ce37dc071818103aa03e402e82b7058a11ac0d3827905b6235a162c1af04ca37dc07180671bee3a3c16d818101f2017446b827905c6068a15bc067000e06d46fa92ff25ce033418282c508a2110c22784491d7219fc7478eb51d5a0adc2e985cd0d1a1b22162c067000e06c40da8d8925fe4b9c6fb8305035e0994071818103aa032c01382c5073611ac7448373034a057c0b081551c4d0dce0c080f900ce01743e5827925c2021c0ac8e27054e21ba162cdf7035e09940718df50e5a060407c839900ce017474c8e8f009a237413c82e3034a16ec16242e380ce009c0af81611b8e38aa162c0f903f2204426487a506e50ade033867f019a032c228844f1d723ad44f183010c6618bc15b85b709b61bc213cc7cb0f8e4b84408825786ea) (ReplayFast.packedGroup 6 0x141c6134dd58de63c3a141c0eb0505372e06285b09b8b37148a785c5209537162e085bf208d370e824914d0b8645426ddc17b01d204ca6dcc0c5050504460889283034923662c688d9230d36de35b8dc29b5f32543518b169b3332cc3518b2a9b13198c39a4d858d462b526c0c5870a6a131a6bcd2dd0ead11ae2cc846a9aeb1a8c58d4d3d88ca0e3a332c6af0cc9074e2ca850903a534e609d8550921312444844d378a7e479269ad30f07e534ce65486a5164d29262b88569149123a62c888e89a5b164491c4d2b8b32164463c4d21942a15a450b4d1f8b3231d268ac9490e3d344619c8cdc9a1f46e438d4d0d8e221bc267cc6a10d46278265ec6a1197933de3e2923e99db0c2c96d923899d7466c3b388a50b7a1e9a670c05b0989337e2c888cb2495314e13a91c4972b1adc5ca927b1b8528c651885690ada28ca518cc530ae228c246ac8d509e533763508db70c0521f6352879a8aeb0cfc2ba921d10f9290e2b98a42905f1ed44174cdb83f6192a521c56b0ade290a40fc81f102d1d5635b87010ea9333e245879c9997073c8dd4cbf8a1e2dd265ec6a315e932de40f8d748feb15bc4fa47d38fa622923f7c61f0c320da468847bf8ff21fd43f787030f7d32762ca91be8f7f12242ca87be8f3b1bdc3ce4c7d8a22466a620c711071613ca61ec6590ae9268e37d89a2983b14142878c74972b17ac35b8684947b067c4354a2784de096a504d1b90e41268e327871c933732742808c7c930f1c4432049838a0a28f24bac5e90d4225c60df8604921f1c2c325490d8286289a484c5990a9523ee3818599237d23ae067830091d3165463748e78b0a0d9c26248dd8df233e246dc0330465222e067888a91b3217468a48d78066494a23fc47f01a12356375864091a71a8467b48c38e0a1d5a45cc71109e521362f586fb0f0e2132451d22319e1222e11980371ac921ce30788ca90df128c01c48698a1e144461c48598dd61b7c279466586b61992428c18b0202055a426c8a70e39211633185ed10771c2c3204835a1c240bc2e190e490671adc64f48278d6e319a3eac5090a2630723e6c48b25351e06245929b0df21e023dfc4b509aa0e6c2e3427989461bc212bc25704f11e9e8d392388f4b1a846034781a4421c72345c5eb0d6e1a2a3bec33f24211dc633386428ecf2f548cd41e186d2078430e47638f36229c60146498dea1922396c19f18351b96286850f0a0230ba36ec6a114b51a363508c9a8d074d5c33fd26b0ead19ae3508c628c931a842f48d328c7f1be4787463381c24b02317c7050f0118463558d3482270134089401381ae004a09fc0e1027d182e19192be847b08f477d43758dfa0dd2188c469062108de046823687ff011c1ff45d7875a25c22e6cf951f3115d635092aa8ab715ec95045578c9e36ea2a9c0db013115160228cda8a4712442a944fd8ad2343a270c0db1729124e072884c836311040d842b7831e0ada1bbc04506ed11ee2c48fce8803160490a43898d4236ba066c0d5106500ae04387390e76022c69c920d1a6e022469693871a5633ac69e86e50dba124a014c73b02b600d439c9299019e35940c68008804f00a439c8233004e032c92a92d100d2019c200838901fa01b431b802b0e7603346b2863f089215d4035847b04ca13f434185b9099206140048cbf11160c0a26dc6a91a3d041e0c7810689b31d6c29144bd80a24aca249c6290c9626ca236c46309be339a235c7030ea910ae32981cf0d4a35d2089c4b10225107666e80030022334220dc1b903fd105e3768646882b17bc3548618878b03e401f8837251601d21e1c467032a16d21cbcd7905de0bcc508438185de0bcc509437fa25244f434090ce86eb141424484d886e7234c7788ff686e315fc260431581e6176a188c3a7036d0bee38985ed0c81095e12b883a859b03bc143427984ae3adc4138ebc84af39042494251988236e461e4107820e155a11bc06701d247b20fac1bb03c907be24c855e83ab17e401c41d38df213820dac327116506c619183fa835f18d495d41478c2a016c0f2867504a21c9c96c4119820e156c92940718d5617ec205869480970644180401b80b202aa003d2ff00d2019c00381b50036012c7078399019a030424283a700d23eba025c01b00d2019c003840125ce06d40ea839900d6051c01f83a1074e0eb40d7804b25963ef47f58ed90e5a37e41bb83c31f8d012e1cc806900ce1004035805d0ea21d3c2bd92cd0096109420a8fb91fba3b5c7d18fd700e2021422481f51f85012e2c2839900d601a408c8fbd1fd63b647d3841b10e602141bb80fb1fce012c7d941af835e10bc2158118835f0e6406680c1090a03741d3806900ce100406680cb00d6017408c8fbd0862107c73f8fe71f8e022c224832504ca0b343c1880f10220fec0c185430b6a3fa20acc58902f5051e033800700d2006c4518e1b08d6267a00dc007036a075400d8147074200fc2eb85d10bb216ec034806708021d4c17d84271f563f6c76b80dd030637fa0a3c01b00d2019c003840125ce06d413b84270c15006e0da92e7000e046400d806900ce386c976872d073216042dd806900ce100429885251c1e21cc7088147133638520a3c06700d201ac70981ab08860994101814701ca20f42394147a55e07cc1bc890c80370e640da80070232160403480670802))) (q (ReplayFast.packedGroup 6 0x1c147f992389203039c238476f8646013c3b742598122023412c89009f1700fc07d816101ba05345a880749f1306242678f2e9f0f113c9614f8588920c941bd4f83878e23027c0c0fb02fe05320e4d27d0456072434a4f7982020ada7bbc321073a3dd6258834689af17bc34b41ef8af207ba24ac0f9092a135a7b9d10b0c5243fa7b8c3f90d29172e07085ca89ab122426a4f6fa66201d27b6c3a122c534562b7850f1a293da614587749ecf0a341574f65914e3d8e42491709c1f1ad46724d6d8eba35b2664c0a919911a1635086849c1b161c7074a438d423832518ca431461078635981e08c071a843014d258d5e349211bc195046d0ffe06c83fe8ab71aac2ad454581ae151279bc5771e6d3ad62be8eb483b31ac40ec43dd8e1e46920a3c3dd028d219e3799376905b021c433443780c220b221ac4370ea210d27adc1811e5d33461d9804300e904fe09f83a723f220dc00a800519a1374e0438dd290fb1bd443e4f598a620dc25eacbd50e3917260cf85710b913d5e06786c89eab1a5c3b6864a9e9f0234049843a9e8b023c04985629d4b173474d8ea51d7932e66ab8cb90865345e2b78d169e83112c2a492d29e070a647814ccf8ad6333a5b1c1731b1e04c25a8d2ad0f0917ce5a88b6283b317cc0ec861885370a6c9294f3fa12e081473c4f3d89420cda79dc121021137be38a8dee9e73078c78a4243843e090a73fce7f0a0a14445ed4f378b42358a786c081026523662b488d886af0d5c24d84c48da71b4c3ac42798e2209e246bc8d7045508f611e90c91e1a08fc8374b9d81262e72322c6451cee1d9275ac1511d69314673b8c508aa701242a94f31831a494a5cec32900712e6e5cd8b9d0a222e9a5cdc50f17353cbe07c811a987736340044b519876144c5a84f0985ea3c22796c2f518c13a0e74190e304124282794c10f250220fa726c0c31c99151e93187870a8e0b9a793c6f31e813c96177830a9e470bbc9ab4f1b85e24d5a78bc40908653a961cf8ea496a32d2c5a8850f16a93c5677d82a09e271c4c14c86f097932f242ca8bb69e2300fc03a4f0f81f206040fc4f0b864e3bea736ce6d1c9241c48344f0984ea09025cdc51317353c1e0f6865726f93c161d283bf1cf93c0e38a82789e03475c30c4efb852a0a5c01c463f8de618fa14cc2991df53bf677e81310246494a77ec12102612136379884c9ddb127c7624e6d9dda39b277dc29b00713be684884d31f693bde73984d31c2937d637c8df4802f1be400b4ef380c63f52482d1030b8a40e210dc06300be086c4824ef185de1d6493582e89ddf4a74151829500713bb610782031ca93b9e17787669dcb3a1c63cd0e704124292624c58b10e52fc638a924c97c702a490b467f85de19fc1744b6398f22d8a5eecbdd17c62fc42868c0c97bb3124288850f17b939b684790711cd91076032841c975b12d405b848917593b8e40088ca9db3160c6a84e518df2394276bc58702f53b3e758908f041a39b2664c58919913b365488c430cae311a765c74f02e93b162be855c9d870a34760c1ed24253aee0f690aa9d73040c27c4eb5894e157a758c20b042a3952439c87325f93abe2c18cf29d5b1be474ec6f519ba12bc3b14e9788fa1782747c65b14cd39fe5ec850b17c9200e6ae88029bcf122c2b58de69cef1c443214e759b1e05d2401c58306b211f4401849b1cea1d3421991ef0bb539d62c185e28d1308741fc86889ce3030c1804393864e0e4a342c5e90d0939ae3288cb09ccb196432d8a909cc7196c5454e61891612245f94e5fa39e11ca72ec48b0ad604ec2a68e598b16176a6f3cde70f313946381870516d9393e385875b0a72493a726c0c50b7106a623e81a89c8f120423c80d098a70bd46294e458bd61a1a721c509189517de38886f103ab17dc0ea4e418cb62ae271fc5991a1138f637f8cca9c770d4c2624e39806e079271bd36b09ad38ce36c854c999717a43508cca941328243024a978ade2a5a46ed36311ba232a718c5090a1e2c126f2c2f51bc9388e3508e229997196c6654e2f8fda2052594c6a50d422ca2716d1cf08dd38ae407878e9c4f46b43904e21839e38843904e238e3638868dc92029c3f21dc5e592029b570bd456547af82821ebc2cf44918e0612442cc8dab0eb1386e2cc9238814b02940ac4e19827605d270bc83907f535c66b887589c0f15a47034e138a4e1cd2699cd330d461a845904e118b2216546394e0f8a6e1302706c5e90d0d382e35b8b249c0f1c0c64e41bf837e180a702c56f0ad2315a701c56f0ad23152700c275152137fe1ac8d8088ff11dc23f4dfb95e2073c5434df9866608ba4bac6f512e937de06285b69beb46ac38f4df388ce16c26f8d1a71a8937be25086f09bdb34243904deba50220a26f4c2d3248d379e42d854c9a2f143468b921085c314fc17091e69bcb09d496f4de38372191a67ac79b19e91fa6234858b0b8d088e0d6876b0fd2088a30dc5ed0c35378690c871e9bbf122c8d84ddd891647326edcc690d462c2263ccb7d0a1a2d52624cc4917d1318613a83089893144c5ec4c3b96b614445a84c218ade15ac5fe47d588b2101421946e5811a024c05f80c923a1141e61086e50faa141a614d17720ca170c8be4c21984230a461d4c21989231842858c20985314142888c2898a30e3c3224c3b9876140c63c450798a2) (q (ReplayFast.packedGroup 6 0x268c3e9891082cf059c763491389ca137437849118bce3eb2483c5890865221e07088871f4d0c861908d90844f110c113420d88ea34bc03a420783f210dc00ac01506f50816103907d214a08147434207920e08341038e48920f41a41098e5491fb3b3c77248458b6a472c068483b85ee0bbc4fe473785ea0bdc4eb470f874e0e6c74f46cd80aa020215cc021006e0db212ec5811aa1007612e801d0cca1b3200ec2b900391b3600e89170cae26d234ec2d1192d194e2448505096d0b5e35782d686e7466c90f918a85f70dcc76842d78b0a0d947a742b992d2197c48b425d935a3b7c00e414b811a02440a540c98a3e34a2012c0930122306200ec9c3004a0324018802d003a00bc326825d23e608bc13fc2df1c25097601280c900621934385827f071e14ac12e427f8a7e1c2c326825d85be1cd212cc5770ea508f63568aac83fb1acc8e041f7a44615420dbc64d075a06da012c1f70c9a270c16b802503fa1c3c05f808d01220b4c14382b90e6107f611e80250e1e0b5c06480bf01260074048802f0c9a09fc14982d3053e1cc434e81e50e9a07f457282fa847b0b5c32882d7004a1c3c06480bf0126023400e8091005e193416987310e9a194c1438ae503fa08f412e88450441009616f8024847b08f412c4025804a031c06480bf1f7a0b5c329469d8c9a31e2329c64d017e0a1c63c891685af193416b88f88ca3031c17f42e181aa46f20fbc8f903ee19344e1870f05c21d6c92d42e18c9a1c3c170874f24b50b8635786e506b63d3a11ec08d012208f20fbc1f705c2270a20bc6e3082d0b8605f801d010214fc16f82e087bf16dc2bb856285c3024c046864d24161cdc3a6874f08723d3c1ef86e483ef0b844da865105c207dc32686270c461a74329891b05ae031c17f80c90d963a4a34ec0c7005e26bc16b82ff03fa395a328c2e103ee1b34313883b0d3a26c406383030ca11a7604980910d3920ee06486ca8d9b00bc0ff80c70606395a34ec6ab0d31194606480910cee1b343288e670d023a4a328c0931d1918de0b181a487eb11f41fa42e1938623e438580c9017e024c046801d012200bc32682d705a61cc43a68ae5050e20ec12e925885731d3412e41f78c9a0b840fb8e7d05721d44556863713790ae615c8f451332023c714865112f50ae606386e10dd6191c74582b9060519464a7814302ee23f231bc0911cd2024c75086811d56032457241f7811e38a40488e6901263a8431b80c9018e193438582df0e621d343a7875b155a2b940fb8eab1f8215844b242e18c9a244c4c2869d1222194c32880c7120e0b6474582e10601244634e802f122207f472d81ed05a624f24c2c9af0ca6246a4bdc6370192031c049808f134a25ec0fb857b0b6925ee0478e2901263a9c7e085951332261424f85648d3b023c71480911cd2024c75086370192031c326869d0e621d343a7875b15ca07dc2b08eab0d323f044b2c68113251a76064802f0d3a1c3c36681ff1d56189472d49138192031c32689b712260b7c39a920b0e1a26742db897b0b2a3a9a489c913134e197429f89648fdf1abc3f750138dc60a7a692c6af0c2d20ae2c2836510563492808c6590dfa343a4ffd011140a15bc4ff50118ae215cc5d3500f806a12940aacce902aa1572806cbe90ae22842687cd0f0c05402e32c87d8a01315c42b78a34a00b40145dc8571140540162b685691409348669085710ada2ff2801c4050b461572643c09101262632524ca4914a615b46434ffd85f215c43cd4ffb849a4c3a066d38301993fde2c58d1a823703e40c4811a9feb4a9c42a411f823e3e127f9c26503e533460708cd0837f1a840df4ff18dfe2f527f7c4bd02653dde0268f769fd71ab47f4c5f50d2d096e924825a944f0bbc8c58309043a289a0e1c1fb03860a7a325c4df0ec90cd619a85551ac9090e1788242857f1bc43259251057e07ea7f3c295053d3f9635881df1e5512fe2c28365097d3c0e78180388eff1bfc32b8fe50efe300a7f2c1ed1ecd3f862c892fc9c6f122438193630b2a140471b4edd8a62131a088c0f903020442480cc3b065200223eccc3d0a22343a172c28d05c9059e7f081671db91e7e223890083a31f643cf81d09fc71abc30f4fe182d23b7276dc16902c23b6a7efc45707293f7691e918a9ea316142634f478dee15cc3cd48c78d92231c3654ee99166008c0404ed19da23d1c0b18f509dbb3ba40b08edc82cf059c7f84fd99fb63f645614fdb9fb62af43278abe9fb7195c32d8ca69fb332b43298cb09faf19746564fbda4d20342020c0411f793f5610a80789f9f010403a4fcd81fa046a7e3c65b13a13f166eb822a9f8706346604fc19d4e15247504fbd841e01ca7ddc3c703693ee601e80749f671bfc37e8b4c82ab063c0aa4dc58d5a3b62455c0e51155370e6e28dc294a327d44e581ed14a118662f686630c3107060e081fa9f631174197822e9f5f346436542278746089a417c82f0d7d171e22984470b8d135e35484d68567018403182b29f5b193c3164fab881a33a27d3c44108e1384e3868e1291bb142446e4e27891214147134fa58a6a130a410c8210eb13e8e17b830a9f431bbc37184f69f3b103c2ae4f9b859e491a7ccc2f30f353e5e1678c969f2b1cec9144f9380b62e727c8d2230a993d962828f651a0d31e60378ecf18f13e3e2a48ff89f1b) (ReplayFast.packedGroup 6 0x21aa731cc131cc6306a872c4670b71422e334908aa1c7326c2ca8c7a96a33e045a890be8bfb1ab42fe82290d2d20ce4198ca0978b1bcc5e250e1894e042273bd1e91ced437e04891eca1b711040728dcf0289433e0c68cc6a19b16647c850c98186033c24247e9a4361fa468d50c5a33646a44615063a18a418c2df8c28a18b170461448bd97f20a9219dc0f9008a0cea3d4c10f0f5222f285ed0bd02e5430e0b9817b0afa3cc20add24705f9032e663815b019615ec8078efaa1830d3478b50bf807e037403950bda59241c285dc08904c64c1285cc0f3090929d65368a750a1e29a2655c7510e9a178a594c18f08be495401a8d8c803710e400d843296472ca459186a3195542de2068e5aa16b14d476f50b38a6a3572858c41506b619ca3acc5910eb1411e823830a979f2f3c76150afa6ae477c76141bf8dea06fa28ec51d097d0b9e931885d05ce1b648d85093a44613f2845c35b175d42262878ed29e9b1bec32b871c8b1f0a348cd87671e9a229c458818301f23d6c931880725c2462c9ab83090f9602241318161256a038c171858f03491b4e43087f7100a233436950878d421d8a7c8c5730286122c7c893569c67050c2b68e3290f7016c30a887aa10b021c2a4844b0f5d22d606a88b4a0df18c46404a3d8ae228f2369c6d320dd1f4e37d87d2a107498c1755081833e3e8a27ac49f09e9403680685730ade285a6b7cc5b0d423172604cd6f24711e963d28c0889eb13d42ae507f97021a845c2507d98261a8460b472d994a1cb453144f5893e358c66684f4935b1b8c37486ef13593e2e08189a282b704140ad463782fe18da315c7010c551efe28187be84631c44118470f82fe3e2a116c195045900460728010823b060408e422781ca089a1d2c3a50e1d403e204900e84871a8c1214fd581be3f52401c52d100537361048dcc83a303cc0e850558ebe4152241c4830bc126d622189b4a0f31acc7ca5077849a0a0a83ac24f247538ee2c28e3aa00715dc8014dc58e7237127dcc0d51f713e1e2668f869f0305847c04d018af234025d7c6a9175d41c60c592749b6336c439d80090e724832756c6a11d59051e0dd814699d71d0c675506f85de0b9a78bc57b1e2d06a62c081a88fab15ec3ea4ddd8ad637720dac765036a10e2836c5bf22053f3634a846501a118de06b8636830b06147e6425384a60a0a835c5810bc61d34219431386261d4a830c691241d0c861cf8320a0bf4bd488d447b8b021abc23e835b08650fae1f583e508f534ee29a8d3aa0bb20041574d6f9ade17224a4c9491b911efe2b787bea0a7067c82946418bda4d24320505b85161e1a6bec75f0b0635f468e50598a6248b282bc48b1c32153246ac711071623523b1c6f30ec541562c185dca0a748e496d8fa29a6f199c69b41d188b61212023c203035608fc02381d095ef1a843528af68c5717ac3155051830637b2825c6f50dee308a686c6cb0d2924164829104992f17b468642d385a6325a14fc29f0dc61cca823d235055d39263548e48a0870a343c3503783964dd2819c49f1a3540c636b82ae9a8b110c23846cf8bca1b3c6a28696a05f3a343758faa9e4b18fc6838d0b116216f44038f249c8b1adc7224f438a563d0a816c1930b6d0f0e1e1817a827f110c09f4707830206921e1c57d0b060f0a36dc5e70e0e1b6a814c35b1fc538ce92588c924c6217471982e6a04f0be417b8af29e1701b47854d558dee35522abc44d0aad408e199838e9feb113c2e084cd06f63fd428a459f889617042cf502191564a0c44b4da9889636a280dc05702f1169e2d385db08ae13ea80ccd0303be3b42735c4a7094a470a61dcefb18761bc2118c529046109461288e6b0cb219546534e6b9cd632b280bc6ab25ed405601b822a9b4b143c67f40498092035c0b18da5029900ce019801f03c93f763a7843c97e30a4c1688bf09f830e2c9674fbd85ee0bbc5014fad88fa47827a7ce1119113d160c792528fc30214131823924d909a613487e0897f125c25f4ee5852e350276fc3591ea13b46358861c9d971ad426b4ec78cea1912755c2b1099e48e2691cf1b0276348c6854ea79e5a2a62750cecb06393a4e17a887c9d1b103460c4e7d83ba0a8a6f3c6f71bcd2f8e3598be2840f038c1034da78e9e05ea638c0e518e1155e1918da684a309442ab8c469cd301645ce4e67880e396e3558cd6813b371c11592530afa027272bc5090a1e2f92443c327071d01de02183b300ed10de02183b3110d081e13393048023110c0c083a309a210dc0088206886f0e8c0c084d1086d220e221839b110539262f7861c929f0c9c4a74e298b0212126e7c1831b9d375e08a81329b2f03cc9a24d7b8ab216e2119c691046516c622c85d10b6134a618292329327060c4c94c7987a222ca572c44108dd26f606e8074886f10dc1bd49b78f1a1ef424949b5873629e24d8c7b90f7a11ba4d7c2ef1fb926b66eb82328c8717d434886428083037c02049a78afe13124d2d2a324bd268e0c88126933b110419183fc933317d46cf4993888a35ea1efc1950d220f7c2dc422d88b608b23b9c32f0ee50cae1958d96930b4e640d3497b818a1b2a03bc0e100ed25960738474844b09ac112433588be0cd2431c3cd0d991f86044886283e71f840f9494f879606ba04ec09d02f5246e603850f17d524462878aca8fa7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18bc61985478e36229c42480b70ad6151c300876282f3229c42e8849184630c42b5848b016e3c9c19c8179127d1fee27f82a5027204d436290711d41141e0bb8d7d20a906866238c03114a1ff41e2890d14461bfc0d0828d056204543fd84ff20aa141c7d0922a834313fc0d08b9a944713fc2f981a183423d72486c3c5180630fc453890d173e30cc612904b1806229c37f82f10e861d046a3848b0672410c2f488a5234e229c42e858902f22c0469687390d56288a0bcc58902f1288e6798afe921b21743a1874116962cbc5a78d4705e2122c2c4833902f22b221e2cfd7078920ee4868c30878b0f14623883b1806229c9318b53173e30cc7a58a2a878b0bf41e28a2309fe3f5c77c8bdd188e3d743ee85c11871288e27f8fd70cea3be460f43c585fa3f5c33a8a230992454c1e29108983f1d846de81fd0ef50f16096812f209a3f4c7488f7f01ba0f125d0c58302ea2d568388134944719d47eb8c271076288c7398c1f17422d5260fc4ff10760bf473f86f90e3a22c4403830b144b3dfc0b481611e42401c25e8ccd0265288e33a8fd7184e20ec17e8dbd2096288c5129153183e150470d893f0b0247742e99155186616646164c2785fa3bdc8a98ef90a0d2e866138ba1186a4334617493f927e30fa739ce731441307e2b9856d183d386e3cc879b234e229c7658c351c3630ba512cb55169e3c0c5a64a23945a28945118f038b3237b277dc6c101a13be62c18cd502ea12f483881329def057c17e85410b76160c66a8175097a41c47488f7f1fa6413406e803f03023dba5c4c6f523e1290e199885e8faf21d43eb8a4282130424473803893db27b42b68b4e92331314033849d093607740eb8038907720ec48c8b8885c339e41708f189ddf0a9415081dd0dde38ec6a14ecb9f661c6a56cc21f135d1dee3bd8b8905ea2b62754c29d1d5139ce51685051445001e0038f029cd7001c86f4e69800e43c26f7c0071bdd21be003886e9abf001c6af4e53800e3f326bec0071af9391e0038e6a9c2b001c80c41d5800e07522fbc0070bed30ee0038c3a9ab7001c6ad4dc9800e39a2195c007065536860038f929b2f001c6cb4d73800e3c4a681c0071a05211600388449a87001c78a4b9d800e2e7269cc0071e7134760038efa9983001c7234b15800e3bba14cc007053111fe003847e8fdf001c3f74aeb800e4a5a4dfc0071b41267e0038b148823001c208497f800e470a4b6c007238d034600380d08073001c01c4967800e46424adc007233d25263508c448e6f1cdc50782f915d524fe3528b02848709d4121492b85e2375248cc2ef05e6283a48accc10ac123fe8178487188a17a482148f58f3a1b446ea4179815233240bc83f91a7121fe2fa8f548fe71fcc7b5425f8d6602a412f47f38fe621fa3bdc2f105de2baa389c0eb0509172e00390f11f3a00e218dc0070635164e10e8eca89a31aac7ca449589e21c4c117437b83be1ac4939432d85b63472186d11d214218a489b42d18ebe0c720d0c58b20a9066e6b988a480cf019c151413d85461bbc974411785461bbc260410f85e63e42003c00705b64b9a060c6ad0d2d01b615186ef06e101ae2bc8d4280d3110c1bd40678dde131202ed157215a189c8a54007a5ce0b440038966804f14244a4400d8dfe2f12003c00712da14d497f4007937e256c38c8007065a009c8ad891504ea24ac3b081fc800f0cb4973895b11ea001c16f89190a0a003417a8d8311fd00364ad877b1b91001e47a832d127e0304143815f000e256c036806b00d2019c00681ed1f6a42447298f5f022e134401f810f212a04f429d8789133e40740d08074801b030414384890e12057c003895b00ba26fc28292ff233614ec45388a5115e22c44cf8849109e1fe4403856f0ca612d4026897f03d612540cd800d0342172a006c00d00e9066e0cd830c892b0134384806d00d2019c7398e151dee045c6f0810f1bd6220a006c7830f0a4a04087800d092a164c408497f80da01ac03480672122394c77c901d01ba334c2218de091eb4bfc294897e865b26fc49f806900ce23d4099895b05ee0cb24dfd15d137d457e40a8308865b13fc29d919b133e22c40cf832c9edb15cc7b6515d85be4b9a8adc53b25fd415e2b590569edf3dbc0d25151a4ce4ba27b2c5731ec9259e00389669c1312247044e1f8d42387a8a7d0170dd6346a7b6c50522e1357e8a7915124560a5c3778d5f1a7e0b6c2c284c500b600e41ab8cc286230c4475b8f6d22d1453e8a8922b052e1bbc6af8d3f03ba453a8acc6ed0dc61ba437792b90c8d454616d924711f13aa602d8cc2874b3f1434d431186220e94754514f9c7600e26afc29524551cbe1ad8d248a6719a41af85330e5e1d343a78d5e9c63161c2634d138dbe1b842998d12961738c45858505160d451e29285daa28b4c3c2c0827a824b049409a51418dde0a8a3f9c7f304853f5e7eb913d9cca30fc894c65f15793f5e6238fd71585419e83385c522f54496652886918bd3b8e7719238a23f111c229844d22e544663578f2aa1b7170c86d51118286124287cc50518fd43de13a8b2a8137110423791cf01353c0e8c884c49bdf37bc7814ff589623fd2879d2a308353f2e2668fcaa1e3129c878486f8462128443750f1894a00e2877c50f153943b63598faca1d714142878aa0a1d30b6c18b50e785ee) (ReplayFast.packedGroup 6 0x2b0275cceb90de13f4e2c585e08bc71d7c2f14c41893e16846204fc796f6143c5b04fc19f8e296a7cacb750ae227da7afc9e51e772be48408b1a9e0b274432b8a5e9a3f4a8c68f8a729d474a8c5c0865b14e51906320865b1a693a5674a8a390ae2317a74ac56f0ae6295270cc6410cae43e46334d3598c6141463d46fd8dfa1bfc5b54d1f8cae2e0a474c8e91a3d30768ac895b1697075c1514a959fa638621fbcc1d15290fce37686df1a060fbe15083f307ee0fbc0948b4b24190fce294812f07e524ae70d892b143132f67d88d3496ef04ec79d4b5f96ee143c5af436185e22e421a7d15105420d841a78d1c982319942eb45f98bf2191a5adcb5b05ea0bbc5624b5b965a0bc456347f58fea2d6c2b889ee96ff0bdc17a89df11ba276a569cb7f15a21a845694b7f8d461a945bf4af795ee32f46084de39bc6256a6aec7111f812b268048ac918b514b62968d5c8baf175c32a4a59806a350a3bdc56f1ba9175e2eb877b25461c643268a5902f10d5e0ed8966822f161c1ab8117098233e624e897e968b1acc5a24ceb8ada323a32ccca917022c845e68fcd1825175e32685d714b21dea2ebc659225106de0db85d71d2a0ec47514af59e0a3a041d6911a94b317b47af4269980e09a45e149e193c2296450c8a4f19f233ac6d6492b85f22bd247ac6f90ead1dee326913d1fca1dec612877b0cbe2a723bdd13d0bda0074326892b200e40647ca88f50ef613fc7d08aaf8b0625fc0bd8175097a0404099477b8b062abc00e864d1a4a3e8419c897f02ea05443bd8ccf186523d632688690ef62abc6928c39067215bc47a50199256401c557873717c22c0c5158a911e8e09d48af5007a27a34fc0f182db0bda00743268fa11a8524ae951865f0a2224ac5458a6714e62b047e68a829f2b193488c913c99d333a417782f515cd33a657c82f1172d24ae32f913d12561d7c5338a8305e233a42b58ab10d5e3e52674d2a30cbe44f453986ff0c9a33a42888dd49257197c77b864d227a197c67485112546299c5398a830dfe24aa59ccad505e22ce2795cf57060533a634f918d1e5531162148cd4956f32846058b7b16363f345e34aaf988a1a8c5814a818ae615bc4e547f58ae61fd20a9ce6902a633a24e7cab71502273c1738aae9fa70bbc17a8ae29f9b087c1b94fb585de09a27d9d159071a34727d0c3551a493e7605084389f272a7432b8c669d973a8432b8eca9f23015c0bd4f6f9516195c60a4f5f86ca34926fccec519990fce1f98fb11bf2241c21a80c501553d564b38f589e970d6c23e847b175e48341f74e5782921d5a320ca9d0a0a2a9230dc61b0c820f6c79587510e9a186c20a85e31cae177a320cf2b0ea21d3430d84150bc617741e386409e73195c5924f159e2a3cde8778ab89e2b195c64f850f18cd3c4e3268fe29e073bdc32b8c670ade327a77bcab90ade2a72765d18f14cd3a8665786a31649195632a8a910cae310a32ac65f0caa2afa164d0eb0591395e23686409c87144c8924e33803a19345758d030c2d36061af8d809c530074326861707ee01f46814ba3974614245d34d179cae2fd42828be89307260c51945419abe1502551cd1715451f562ca85c88a3f1f542db44bf8a3e12fa70dc2f505ee278270ccaf505e22e4a68fcd1f190937de0e486989bdb030c6fb4a0185ee280254ace4318b50b2654a850915310b1e1638c6d059135f617a8ae09a8f0c9c69e4cf38b0a259c1b384c6986b16dc0c7856298631b340994c2f940216645014bb98ad615bc5dc4c27832a03425e8c2f117a1308e1798e32983f09d49b44bdd8ebe06a25cdc56d22212d3e17b8e32969b15cc2b58a44969705448704b2f8d6a37d2580c8dd17ed2bfe2ca8509002d2b268048573149d289617b8f46944712842fb490d9ed623fe19c81cb02790b9e1798d2d0b22050c17388c88a33162c2bf85190bb91fee17c887c82f305e4623432da34e4c9c91c858b065a4d5a2a3c59122dd0cb609d81ee82f33f5c0bc8d5f16a6151c19682fd0ff613fc5158be11fe219d451247fb96a61bfc2a38b9f065a05e438d88a724c64d5c09d8ded0b1607bc51581431865151e7eb81791abe2d4c0bc832d173e161c2a384ff1a9613047188ed70dce10c477c860f8ec247022a3c6ff0b0e1c6c45392631c324d5a196c179173e0bbc6af8be082f3311c7eb8c2502f20cb42a3860f09fe14144348c2d0aee13d679b85a1198a13d4666832f09f5183e5cf8c3f184a1c84453926316a64d5c172813b043a28ac7a3902f12910cb67eb832c84d30a3437c90c523361d9c45388a5116218bc0c192630ffa201c22982e5055e4da40718268865b30940bc87fb0a0a0cb42a38b9f0c1e4d5c09d857d02e9183e3078808865b13fc2f9832d16991fee5cf81790afa151c8258c3f16a61be439088a71bda498c2c5935705ca04ec10e88ff0abd151e2a387fa90771ad42c5914e8a8f2e7c17883c59b062c0a196c5a1198a335418ac4190bb505e66238fd7121a05e41e28547173e309427f8c33145621a4719875f05b60cb418e858b06060c542ee85db019e38a22a3d04b16a61bfc5cf828d0e42229c9319357107630942a38c32921b05e43fdcb9f05e628aa0bccfd702f2311a0d0c6b5043a367a0bcc1a1078a05e416d87fa8a8f151c6f6417996a61bfc38d8179173e309414686ff2096)) (q (ReplayFast.packedGroup 6 0xd845794aeb971e0bc4578490d9dd6077c7728d410dda0a545758ed0827b04f46ff9182827b04f403e86ff0e36229c43b8f05180e24343014f0580fa2c0437f88fe827b0d9409e48ff9c4623fc66e4aed8dfe2bb45f58ccb15093c0e1b28f509e03077c1af8c409dc32b047968b269d970d5478b4e218d4638824e2ca6d1c522712755c1df10553a464d08cfb11ed395e5338e1d1505390e37f8ab797de33a455b462b83da18aa720c6a3144938ee79689de9c6717ac0f683790c59082610490dc98b7316c7914e298ae23c9a6dbcdb718292ade03e8af9156e1a8c5274e19978a38563518af89bab2e2c10f8aec851f1bfc14742a989121bfc1544da58d623c0269cc1cb0672097a426cdad1e4e0bbc56e437585ee0bd44ec42a98bd621341bc862d05520dd268fc07d0de622944538bef10ce304a4f4c2f705de27a24eac2f705ea2752689cb0d1c3a2ec25facaef14262fd4664c6a31ff931c65878e1d1769316e0b08ee698834a745008ed10dda39f21bdc6ef06f5307638c8178982314c409c4bbd85de42ba09fc0dd027d1fbe5ac87ee827b482409e434fa4120d3a5d3c73924f116a62d49146974b19a46894b638af6403a5acc5f11f412d2e1608f8a965b126c71d4ac78e063aaa3f0c05f258d036606c87e0949f15bc6d2409d831a02721efc46707bd1b6e37a86da8b3f060c2cf4a37830631c250bc50b20211dbe045876e94033bac70a46899a720a9212fc25f0d1233224c1d11722420e6c89747d99306143c2848a2e87030e0450088e08aeb1d0c3ec86d10ae9281e4f582f9158d27be8138a1690cf17a44334987965a0bcc4f54939942e0bcc5c848e187022e32433c4891ed2387a3d3caed05f228423bdd1491d220e848a1477599fe00348c047518e32390a320d19d0c810a3e38d88b1100e229466e84ab068a0cf4146828f05222e5c4a5876b218a1d9c18486bb20a2081a255c6f30bd2337425587748dfb2dec2b78b608dbf304c6318a2514b5190655b856f17de2d846348b091f9a2eaa30fcc5d0ae228da2fccf0b0bed175e2eb85730ad627ca2ebcb590ada27ba29ac6ef1c760dea294ca190ae2301a28dc9f70ada2dc2262ca190ada2ffa261cb5d0ade2dd21fac9d50ae22b3a1bdc8e71a390d8e5d28569174d0a0e7018c5a84432f947a38a12822f23842b8893880fb0a0c08b807d0c9a0b6c1bd407d822e0a0c03e85d706c6146c17c82211e090d8e6088282822f0a0c2eb83f50d62007432681df0c3e0d8c08b43f5850601f42eb86651ede0bd428d43f39506196c5e642838e323f642eb92a307e60fd414183f30cb601f438c8e6305de2a0a1fac65b00fa3f041798a8287e701f42eb92a3179a0bbc1798c130506296a1abc357140e0bdc5c943ef97ee194c5f54385949e0bdc603435785de0bcc50c41d9940e15c45e141b98a42310208bc1d91dca2bac70a407d80fa3a8c03e85d70cca347a03ec117037201f42eb83571b0634ca1abc6ff1bfe390480c877b0c810a0e32682db245634fc8ac83850716014c02b8b62822f06e437f85d7003a261c08b866500fa0a0a08bc535022d0a0e7818f151ba9088632682db245634fc1bd8295052e078c719874d0ea20c74141817a837301f42eb81b9044242d429442219fb606e603e84c3183a1bcc4c38f0500fa13142b8879b114e1bfc78a871e80fb01f4751807d0bae4a8c68f81b906ad01f61f98db507e6175c951864d0e320fd42c183ef1fb21c441c5807d22b20a8c7c881e5044217e21f7c3f507e6160c95185d70a7619340dc86fd08fa0d6c692847b0d5e360c8e98e290dda1b7c1f743f58f4e0fcc26486f90e320fd47ec83f5130e3e4c7b78f050ae61bcc5a5879b114e1d1440387990ffa469c87383091186395c0ce8199041609cc35b86bb10ce0ab44d9829103f11e9e5ee85d687e7175c1f98dff0bae0d5c43786f90c82141423e871f0bc222942c587a687e70d5c2eb87191fb242d41fa43578df2175c32683570b061bf433285d70a760074326847d06b6349423d86af1b06474c1f943578de6261c26183f51c323c147c9871f0ae62ef209ec13d25d2078c1ab4d5d8d6e4312657c9bb19fa26aa37ec3631f223f8a28dcf3914cd131655c8657193d130e2eb835f1e26076c0f1801d12ce131495184c30a361bf427f89871ba913162b384c489870d7c2614b4b9582195c65749878bae19343328ecb03be40a2437caa50cb631ea30dc56d16e50fd62eb866507e906e632687111aba07ec0dc861a80fb01f443743f587ea3f042b9864198c6196c54e43f5983a19041fa886f8c9a4a8c2eb838b22b20a821fac5d7071614ec32683f502523b842d386c9130d0fd62eb864d07e901f632692a30bae0e2c8ac853b003a401c03e8129169621ba803c64d0bae0e2c1fa46418df2401c3208dd4a00f175c803847d1a6a3f4c685504b961238745d5501d93f229844f28a1d1c3a282a60ec5d70cca14a21c2c01d0c9a0e12294ce951d461bfc80c8dd5183a14a436e50199c823cdc287865b18c539067208c9a983b32a432d8ac08a533a8c2eb92a30c9a34cc8038c6319364064287919b071614a44578c1d22b21fe445c858b0b9248ac83e50199d46401c69985d725460074326919d233622c4403901920fa0b6c69f82a103ba0e168ac83851a39406664d9009833e0c2a803c65b0d42) (q (ReplayFast.packedGroup 6 0x77c1b942fb86ce01f417d87430e7e2b241f78a810ae615bc71e89de87df0fbc7148a991c7a2c1a1f7c9c71c7a276217dc6ff00fa1c7445291a707de386c17d8bc487df1bfc38e88a5114e1bcc3508e93001a0bdc1ba886713b50d9e03e86b306ce1bfc38e88b1100e229c9318ac913fe388c1c0c1cb144d0d9e37f807d0e3a22948d388a706ce0d5c5e2838107de2ec451f810918e90fbe24484c505af1bfc37982d687032ea46b7810914690d9e37f871d114a229c37986a1001a0e5c43383808447019c6c1864104450d5635782a30dda0a5c14a861d06aa0da401c422380fa009c0338d830dfe1c7445392630de6088c5e286a31bb62b9c1b38c7084471bfc03e871d114a469c3a082ef05ea088c42643858dfe1c744528e2303960a8c14584ab070a3f34584438595b638f453b42838506380c2b58c8486e70fbc8b8436789120b5e1b9867d2085088e9b18ae0844328cc9b18a2e827b33f434288d304d6088a033c02700fa019c09e90b50afe14c4263836500fa1bfc19c8cdd1a66076470d8221178907662bf8e7515dd04f62bf8531098e0d9c85a83651eb246dc036920703ae3d54328915280cf019c003c82b05ae16141b281db03c6001a084c19f1dcd019e03e8027027a0e1403381090dfe1c7445291a703b20bee3518b0d26c62c620ecc07d004e04f41c28067021201f437f871d1162201c4f08e291632318455941098b0a0e14596806702123d4426083670dde127415181d70072023c04682fb11e504261c2806702121b74346812d833e4ac2084c6b3216a2cb42c286ff0e3a229c931800d0dca24641bd8eef06ce12ec096806b021204ec79181d880cf1bfc3508d0f1c46003419c81cb0ace019a1c2c2f70dfe1c7445291a7141e28fc9b18384827b1bfc013807d0e3a229c93188ff1b062a5468986ff00fa1c744588807114a469c6ae813d26c63cb458c44c5a6c62f0a24dcc4f0a1630921f8c6af0a7619941ad847b08fa3eb47d8930f07e109a685a8c1d0a1628fc2b68c6e84434a4c6758a5a82d705ac63a8513185505ae2859363186d04f69b18268804f1bfc09e80270442126c03e871d114e05ac154c4c5143905ae26a86ff0e3a077c35882a902d617b430e833917de3d945fd416b82d62fea154c6b103be3bac37f871d114a213c45687df055217b430e81e106aa2c5226ac6ff0e3a229c50e890d098b38545f788251e8d126e298857f1a4d05ae0ef88ad0fbe229c42486ff02d63db41f7c3391881088660986ff0bd201f435091bb03961c7445383ef027a1bcc151828b0f0e126c4708220893712245f743ef804e04f4298857f0982131c94986ff0672126c03e8cdd12b213141b38cf300d62bdc4958bc480d7075c58a402787de460c09e86ff00fa1bcc38d88a7115e009c035900d09aa2fd470c87a713de1efc39b44d597f6009c0ef813d0dfe0fbc0358719143a2fbc7b2833915e505ae5ec8bed1c662a12035c06b09aa01f40b5877480d734841b2806a89ab3aac351892306ca20ac5968cf9017505ae7558824804f01f437f83ef230605ac38d88a710ee009c5ed8bf7187a2f92013c13d02d6403403e86ff07de460c38d88a5109e229c42480270eea1a843d28bdf17d648442ca84d507363782013c6ff230640342a6871b114e2124013871b114a469c45386f310ce4d8c5f4416b8dfe0fbc09e807d0a52460c508816a8a533484035833919ba14a20b5c07d02d61dd2508c357141f1d042f48cdd14120ce40e5858500cd0fbe1f7813d00fa283c80686ff121a38644868824941f0fbc09e86ff00fa42cc7808d211c2a1f4e4128bc487df2fec03e86ff216a347c38e416b8d422c043d24027980e0fbc0b58595004d15d60f687d28a9b1c7445288a70de6284c50c886714210aa65078a1314220aa450d413d827a160c37f807d0e321534575857502ee05ec0ba8d8f15e212f40998d83014a38545e2856b180a2e360a887ef195618545c64cab8d5e0a8c75f8c3186aa34723f7cb5912fe1fba5cec73b0b061ac40ef8d410ea6028c58a8da51d7e1bbc2e983291d892bc62c1817508f611f42f08559031e4bea575c6ff00fa2bac2548af11cfe1c6c4538877183a30f46094af1827a1534575858302ea04ec37f807d0a761c74453887708fa360c2f08cab15ee162c6f38c130c063dac6fd83390ab210ca575c54d027a160c37f807d02ea04ec6c78aeb1b062bbc73f871b17163754453828d21052bbe2c185311c6236ec6184aeb9b06200c576454d827a160c37f807d0e8605dc38e88a7114a21248d3854d06d615d45778e7f02f605d46c784bd02662bc45fd858302ea1c64453885d10921d0c8b8833915e62e34575859920ad2e36357873b02a209dc78b897e95e71abc75f8fe295e3160c7728d410146280437786e9052a0ce45ce916b096a174c7628e6095df19946db457597de0dae2c185311a7605d47188d8f06d636ec786454d8dfe01f438e88a710ba21dc09e87430a9a2bc45778e7f183a360c2ba8a9495df04f42c18af102ea11f46c185e115de14145fd4aef8b161bfc03e871d114e21749318877114a1bcc82b8c131ed6219c6fd8aef171a041c6914af180fa04f43a186ff0e3a229c43b885d17de15362c190590a624a4c243817b02ea38c409d83390c062ffc2a6858b0852176a09ec6ff027a345c6c18ab686c3) (ReplayFast.packedGroup 6 0x3c8c77c8bab08fa39745df40ff8012059425f8109004e132407f86ff00fa1c744539263209503fe0af86ff00fa1c7445287fd114e04b43518d7515ce143c07f41658dfe009c03e871d114e04246998269144a0594931901c84d300240848165019234cc03e86ff0e3a229c36f8b091c7a2a7212dce950fa5059608480090b120cac0048027021248bc699812d8dfe01f438e88a724c633a48258a4f178e387458d410983c2002437f802700fa1c7445291a7114e498c6c181090d42096c5e641098dfe1c7435980c90212466409682fd0a4a229c5e282d719ba09a42598f7c825b1bfc38e88b1100e229c93181650259042637f871d1162201c453926310ee0aa40969199001a1a8434686dd179a143c0844165975628e479181651f450b5e25486de81ff498c7918ee702fe498c37f828d1e460b5c15880ff0916224a161c4bd1ca9096e12d918a85532b244ff83811ed5096e33d88c284371a8412d4027804e086c00480c900fa1bfc38e82a9114d009e16180090b12009c2928cd502ea05ac8388ef90b4e11ec23e8d650b5200d492940278436385400480c90dfe01f45f78027149e302a013c0090192086c0138e4285871bfc004807d0e3a229c161821b01920aa2161c21b00121624161832b8a4a33540ba831582d63be423e85a91b36494c01982a285870b0c10d800901921bfc03e8ab71236009c13442c3843600240648aec8437086c0f0c1df0d660a8c0f086ed1a6107860ef8eeb05462c5437681e084bf331c150421b80120c5403e8c130dfe1c7445687e5114e222443b80c90d662fbc2c082350de617a412f900b19ba3dac60e8339068a0cf40e5847d08660fe4469821d058609bc195878720860a4410d813c865711f40e580a7011a1acc2458c0521822c5218ac07d001203245f78c130dfe1c643b09079180a122c164850f18150b26379871b0592229a17dcce50cf60b92164c5e920b6387a12dc71d114e222443b825a84bf402c66e8c1d067243b212dc5e919ba34e47b5416b8a4a33142d0831480db077c77586b10a4a3b946d282a319aa24343398ef90dde1ba40518ebf0bf2168445c40678bee19ca013d1970a1e0d841778d7c80131bfc03e8719004e1c7445388b124c6201c00484ff00ce16040368f0302d609241f8849b0a0a14447398e4115f9092666a81751b1e2bc47f7416b89fe3c0c35781df144e2eac2828bb480db009c00480670dfe01f438e88a700da05ac12f824904b614141348a3f1c822c32134c6a11d39096e013800900da126c03e86ff00ce1c7445291a704b5097e03e80270012019c2c084ff0dfe1c7445291a719aa05d46c78133097a096e23e8223a3ea17820b5c16b0d4234d20b5cd830dfe1c74453816b178a088c2828a25095e337451f42239a6a1acc27f86ff0e3a22c440388a7111217a466e91bb0672072c12d821d11a60fe4835847d093505ae17b83970a0a2902036c06709fe1bfc03e8edf1ea20ce466e806d03b2386c0b58d33001905ae27f8d4b04d101b627f8371093a1bbc37386e11ea23b7c0368c1d03ae0cac285897880cf13fc37f807d0e3a22c4403816b00ce3c0c5858f2d059105ae0b583f704461bfc0b583f70bd21a848dd81cb19ba0ce438e88b1100e229c44492630d66097c51387d9144a2e8a0b5c4ff0dfe1c7445291a71dbe3d44688816a84930bdc17a83750a0a276a111cb0b1c7a0b22033ceab23390026013807d0012088c12480670ae61bfc38e88b1100e0a3e4f28f2d13a1019e11180670dfe009c13bc07d0e3a22c44038b091e5a2a72124c2230012019c37f802700fa1c74453884924c609243518ddb161e27943298c5b15cd092637f87d28447002403386ff004e01f438e88b1100e229c931822303be1ac45138277049215cc50542498dfe1c7445392630d6222c440381df049109de37f807d0e3a229c93186b11162201c0ef8a2710920d9a111c00900ce1bfc013807d0e3a229c44482230e861cfc13b86df19fa0a3a13bc6b30dfe1c744588807114e498c36f8e23039609265138baa8447002403386ff004e01f438e88a724c604b411186a10dba31ec7138c5b1799088e37f871d114a229c3798a251482219c52d412d8dfe19ac1cb8bc4801304b403386ff004e01f438e88a71092498c38c858302ee33540ba813b1b1e3c8c6c180a504461abc57884bd02662e3412482fb06e60fe417e800904ee241c19c8bac84930e142b5873f0e861c64096822302ee160c0ba8d8f15e2029466a84bd02662e341aa81cb1b06025437f802700fa1c7445392630fda395c1248b16870b1cfc3a1812d02ee088c1aa81cb1b06335404a80670dfe009c03e871d114e498c3f68e5704922c221b9c6ff00fa1c74453885d05f633c46d78dad162d0bee37f807d1bb6465c5e242239b06009c03e80671a66088c1c2865884471bfc38e88a5114e1bcc4268bc5232e219c54a422183be3b946a080a3173a369458a8d030dc60a545008d9b0ce60c9c7ab8cda825b01f4013806704460bec1b9812d044215bc2b986ff0e3a22c44038e3b1501088617d807d06e61bfc38e88b1100e22948d388a70de612ec1108cc91d4d04b603e802700ce088c17d83730dfe0fbc5e286a313ca04b46ba44bb960e4d8c58243ef96fe009a1b9c6af0dfe1c744588807114e212493181df144e27fc1b3cbab176a)))) (q (q (ReplayFast.packedGroup 6 0x95e26583a8849723e413482db0ce634fc125805b03c607740bc81b705160dea125cd3f11f209a433982db05420a5c06587ef04960dec6af88f904d219cc69f841b05b60a8406582970fde347414a81e50d66092c47e81790dda06dc12b832909fe3f5c5b181cb062a30646869075253e0c72125c2db1fae0a8414a81e51a3a19cc5fc827d04960afc86481d10966356c1bf816714c10c565188ac307de1be41b58e2319fe27341798a7c857f0b6c18a428b9b7242e2134c2db05420b6c6af8d3f05a21bbc376829722b219d40f081e30c2a25fc0658f3d0816100c14590b904d10a2e168871105160afc18b428b9e560c5a134cb630dda456433a86151e7a102c518828b17f209a40b389d713fa28a49028a2c89970b6c16884c789ce04c21aac3551e1512fe318891287eb016c1c243a9897e0fd41e083b507763a621a2cea50b9a0ea41a244c58e7217d426142259226191a0d9c1b30449130e13c8a23007112fe1fa849d893a0edc1d78eb6893b3a7c1de916286d71a8455e4319983a2a4a168c31905b60dac16d8319093a0b4436282a4893b150416d83191f360a9415086c5052e0c5c4d18134863312740bb85410ebe0c621fac3f5097e0ec41d98ebc897f3acc1dc9176895f12bc72a4315862a05e225dc4bb0c4a189c89144bba136188c85344b383a201c2255c1f5095512be84d83a7213d12ae34b869901260c6a250c1b702f112763ae831887eb45948b083bf1d350d9e16e901325090c6616d836706310fc655a8aa315350cce7ef833318f10fbe4e78a7086f70dec18b43859c720db21c0c63920450dee864830286eb176c2bb8e4c86e7115c85c4371818603bc18190e8866718e419943299b420ca40ed836c86d71d748ea82a486cf0a845a5813086c3049c098431181ba069a0dbc1b706210d5602d82a4868b17347a9432b8dd61b846f1431595ea0c52134d05f04d2265474043159d0e44bc1d39120851f384414742d78ae615ac52642a9a1720c72147cc770b323d3a134d10d073639ea0acc2db02b24892124c7091939090e16d875d044314fc0ac873282ef0b6c09c416b83c236620acc6e3054104864348751184903fe62b856d1471019e5a68c550ada28d2004c00900ce2e12036c1cb0c0d019e00480ff051e0884292806d0ace05ac03384f50bad019e0b5806d0ace03fc110852504861c64052815902ea05dc25e8355027204cc557829d024249c4250806716b105ae12180ff0cca1be423e800900fa17842c5871d114a469c3aa8b8280db090c13480ff044214940ac816b1df2088407f8719048601b40ac816b0b0605d40048d850a4a0a3c03e847d0df22f1438e82d7114e217472e8315168d0886124828f00120aa411042498442159c12180ff00121c64124817502ee14ec195856b014a2e345b9432b851e00245b042218442090c134c00900fa07840b28d850ec5088612180ff001201f438c8583049205d40bd817709fe14ec1108268862b0bd456642d79b562cf2147c0070485096e917836a8487002407f825b051e090c15485250ace05d40bd8d830629090e00480ff04b60a3c12182a996c215cc4fc424380122e0412d80ff00120a3c03e8d830bd21cfc37986f90e3a46ec45388a50396469c151828b09561e1c5ab82430996492a147c5670a624a4c6da84c706720a3c28d90b513da285c5b2856d13e10a3e6da880303b1096e004807d051e41fc3b1411785ee0bd44fb8d8315a103fe08b80ff0012001c37e421b93ea15b45b7411781fe1d0c004807d022e086c12d84c31d5a002412d82d700fa1c645658b3114ea073c13a87f2843701f400480ff022e086c26182430ade2b3c7108a6c84872b2c7108a68843701f40048721114e03fc08b873f0e86086c7ca83f51c42271210dcb2d0fda21dc904837b0546072c7b58b4314de2b441218b34822f045c12d87f509861be410d425b819242d48c041178ace1c8412d88a71b0621dc7ca81170c060a4619c891884b71c84453888910ee1cfc3fa84c30bd2282469c860281ff002403e871901fe001c0f08b5b052217cc3328b5f0df62f14351825a8523002403e80ff03c209a65ad8d851e4d03fe004807d0e320a3c14880ff15a609a479340ff85220a3c004807d0552421c07f42d79682143c59e42a9851e002403e87211e4e22c4350880716862dd46c1900913ed0a46147800900fa032485a91810e423c9c45786a115a61fe45a18b7516d2360c3ea89f6851f00245ad8d8304ef27a44c3426981fe25d453a81cf04b72444567416593aa281a07fccbf16b9009e30f856f0ae6294a004c0ff00121bfc03e80270e3a22c44038ee081ff07840048d83004e298465482f70dfe01f438e88b1100e22943fe91a713762b044dc88c324723e8c1848453033a066413980fe825b024404691b4821314c47ac8b2d00d633ca07fc1411a0a47e43e886bf1d8215d40f6829104aa0ab2013cc1700130024013810902ca12fc07f812d04b616ec37f807d0e3a22c440388a5234e229c42e8849099220941478573144a1a8c496892906121f7446192390d7a038c0cc8e0b0d7619e433287af1606122c678851102c212da12dc6ff04ed04b607f800902ca042425f86ff00fa1c74458880704b61a8c7af40ff8012059425f86ff004e01f438e88a710ba498c2c480ff0a4a05d40bd813b02d6) (ReplayFast.packedGroup 6 0x156e5bc907f0ae21d8a296c06d0dea17fc699855b0a5a147c60188a70ed23e64573452d82ee156c2ff806d1a66300c45386f90dea0be43fd8ffd1e8e15b43028ccb153a2ac42968ab88c0b300c45385ff00da34cc2ad82f91e8e1bd47fe87fb02ee147c52490b318b9156e4f2806d14c21be466589d08a3f2f740bb406d8e9201b430282f30e822e9c0bb851f0ab61f4a3a4c06d0c0a0bcc5d38bc68c0b18140368741174e05dc28f855b180622948d386f90eb2292a302cba714a9156e60188a710ee15ec8e58b6306ba34742ad85e5179618122adce8d0e9208a4734435d814e0d742ad451f974e01b460188a90a3e1d5417c82f30faa337c56f47d5974e2b823aacc031152295466f8a4a8a3f2e9c03687411806229c43b875505f20bcc58d851f0e92405c24f86b515fe2b723aacba71806229c43b8a550a3e1d2480b849f0d6a2bfc520451f8bca1bb481b860486b33f8435d929a80db2e9c0bb806d06b21dd210dc21b0ae21d521acce95081a1aac24c8a9f06b234047d5818f0a3d01b60bb8ba700da1d443d287a70fa7300c453885d1092357c3ce47a7980622943fe91a70df20a340d08d2d055e17d455881ed19251e7637c8bbf14162eac2c88d151bbe0584844406d8f3a1e948598c03114e21f433b87a700da33943bd84531eb901b660188af0ff2229c43b8bab0a1e01b43a49017093e1ad457f8bb48f4f300c45787f9114e21dc54e8a830a1e01b40d047a595722f1c0d0877f0bea327a3cecc03115e1fe4453887716f61e7403684ff1a963f1a3cec749202e127c35a8aff16d501b637585e50dda1fa4151833900d91dee60188a50ffa229c93186f919ca0b94146877f03660aba3bac7750ad215b452a4775991215c45254769963615c44f2475f85ce2a0a3aac56913e51d4660188a5234e1be45b9875916f51d2e60188a710fa2b523a4d0171a361ad462441a19806229c9318ce503420b9239bc4991fed1c6e08882b089f7469c3fe8ac689071ad440288cf1185048e29284fb0906048c06847098bea35ca2fdc21d231101ae6af8a9c8043008403540c7803e031a125c5fb049514ce5d285328bbf1d7c2ef43a58e720e9237dc58302e91ba69ae8fc4830f061c842458f85de163a35ec2ef1e49054e0728992818f031c0a945cb8d7a172a065c08f01951b9e2c59062809305fc024468791121a1a282c6f30a0a382236fce8f16411b76568877f15c506de1338778825f06dc09789828d7b023c04985608137036c04d46bb8d6a3dc234bd22f18591a3620690170af6343423380cf1229033606688b48d0b41ec84b820321b919f620690171a1a25ec22d801a8cf3078434e86af0cf205dc1ad82db1aa519e647c800906f60da4151466b890e184232cc64d082a01f2329cf3f20f5194658d856f1611187e30f8ac286d70dac560414b817e0a1c0a54647990e25fc72446418186372a318c76910a213da313c2f71479187e87b8c1a8c3738bc79646158fae3daa285cf270a162f122fcc6ff051a476a2fbcbc705e62952154c1cf0551106e0ff841b1fcd17ce4cd8c648bcf42c472445d789aa34845e2435f86be3e92255c033095517363268baf00f9169e2d38a1f05e62e622e3ccb30d4232b21b4c6af0dda34741b4861c8b53212c8c545a785ee0bbc506449b893614142888c2c8b2f119c68645758d4a2c9207fc0ff0ae615ac525454d8a9646142458c4a8a83186c4fc4529979a1a94573451b9e460d548c5450b8df61bfc5af4507978e15bc5d544f5972215bc5c544c59c0a32242b58c5e895b12b40cf84c489ab2be43528c12802f171c2cb801686ab087409d902e862b0c5457d831506a9132e2be8d9a898f18f466b417982f22caa21ec58505a10eb624e843c873f1dec1cf8e89075a44fa1cfc3b9073e3a2a262c6a5163513062fa8dbf0d3512ce1b48c30895b1a944f244a18b42172a24ec2f105ea2e6221ecae905de2bea201c4030ade20ca201c82718d10fbe312862321510ea639d92d486ff1e446aa879d0fb612b21bdc5fb202a092a1b9c7050eae417446543718bce181a1aac2f713cd0b5e16b8c590ada28ea194c22b18310c7629b84c106331d3c39943178d56478218ac2f905ea287a168c73910f10afe68e901504ad0aa637a897085174aec6ab8df684af1bb468e824b881630620bcc6a5195905de16d82d102ee3e5c4d28bf082ef05dc1528371032d05de951824b05b60b440bb85250a0d05de0bb8d83049505de47c824b05b605dc344803502f20c5c18e837b0e9a1d3c0ba8ecb1e6105e612582db054a04c412990bc82ef48ac0bc88f904960b6c16882a502ee04c418e8da709c61d3c02b81751a3a3bf42048eec82f348ac69f82d104ae489c0bc425785163aa414a81e500ae1b8c14b82a905a2489c33a82568553092c16d82a90cea430c6b642a9a50a1282125c24b05b60b44292813884970b6c0ae824a84fb1d2c3a489010879092e1689227049509a655684c484973e6c1258d5f05b609a447c827d1aae0aa415282a103961bb41aa843500ae34745b186730836349447e8fd719860c6483a86b3093a1a6c18a42a99aae115c2d982a9090a1d343a780ed087509f613488f904960b6c168838d054a0a8414b835512fe19d40bc837b098e0ea2134c24b05b60dcc47c82a505422fe414b8355086a0cbc4bf867502f2)) (q (ReplayFast.packedGroup 6 0x4a8c5a942c98aea30e40cf857109f630fc37a90531f46439c2c8881312920b2461945978b2230ca2bac53d0eb613ec16f920b0e6615a6385866e8ab70bbc294c17717c113ee95184fa824b14ac09244fb85be2d4c5cf828d02ee0bf42948c2d0ab6204c8d384fb26c6441429e8c388ab72a440bb8be105fa2e7c16f9369183e09bc2ad4529952205dc17e8b5305be1c342958d890a52310a1d2c70b0749156e58181df0d62186420d86848a831c1477182ae8a5b077c33c452983da106c84b451b8dde48c2282c39f182513c658b8275156113b637881bd020a3682274c0dd00f1080e032808b08924c120d5c74d1fb9011e0d5804704063fca26ac62504162afa268ce850a923892256c6ab0d1911de36b85fb0d9d052e6df898c80af0d6c72485ef0cca1abc686898d09b6031423b814b086a015c46f448b8eca3f7c1c98432890713b427481bc89031c3439a447b8c6a370223cc1c118a110f62208852880f0e6c6a24015a57a4a9c269844f002a095210ac04300ea334406e902484272c2413a8bee84230844737821320e5084610882151c95100e35791b28803116c36543a58cc61cc21cfcabd04ea2c821cbc66508fa11ec357835b197a47821c2c7390d523aba0ecc49f03b10dfe2bd840d02a907662f781d886b31ad41ac840286db016c01c43598bde405a1a2c7bf11990d0e2c8801702861b4a18dcca50ade31aa168c2d1153215ac55442d18ad22a5a154cc0b0ade2fba145c6f506fd092e3528a6680371aac062840708f2006a111c6b719e906d63b281b50875076620683a4838b30840e241338e721c22097c229034104a62c2824b06a6102c127843a814b00346c180a4822348bc0ec40a5814a088c094800c814b088c0b680090802044427f86ab001a162438c85ff025e11f42408c1d0cea02940bd8c4502ea020420c8345026604040c5831b1ca504460068d83044600340888129a45e37fc0ec411182da04a4111800d050216ec00485890e72057c38c85ff080204bc23e8481183a19d4732913521f6419407180a502ea311404082bf022204cc1518d8f09e222fa097c00d02da002411181290802176c052828b0b1217fc15f81750546063c01992528253088c006816d00121aac39c81290bb24702094c2230a7639942ff87190cea30740b680090a621004292800d0d5604bc05282bf070a0a8a088c34522ca04a41a1833f1fda04447cf412f920e1d94097428b8d5610342d185a523d6027c06842778b2e1a52111c16d00121aac39c800d0e32183a10dc40b007107165f3856917d106862be8eb50b9505b600685ff02cb0b6c15280a51b06330a0a5c6ab080e116c483413d832a0c0a063c6a50551005e0a18ddc801b1c642ff801700120034327865b1cca3a8c73189d1018e2ac41f98fb5169e0b9c27f858b157211f42ed40c78e3217fc7ec85f51d4608c41f9400d802e002400685f50e321aac39c8c03114e229442e91a7029605943b080c7168a1d440b68483072e24e409e82f3171e122c1ac416d9806229c42e884903421e743d240c782ca052c00b8009001a17d42ff8825018e068480285290ec505960b280170e32002400685f50bfe33947ae86b50b16396c7f581c11d2e3b1a0b2c14b002e002400685f50bfe20940b281a10a521d8c07f8f5d1b6a30bc2b68bbe82cb052c2a081648297005c004800d0bea383c80b400d801a005c00487390e32052c3b08b4520f21be438e88a5234e229c42e88490ea205b424187a50f4e1e720b6c14b001a005c38c876120f2086c3a8414b802e46640e28017001a1c6417e85810b7600240a586f90e3a22948d385ff0cda1aac10d9239118605b47f8421b802e30545cb877f1515071600b800d0e320bf42c085bb0012052c2ff866d0d5609dc5a38ce51eba1f740b6c6b50b16060c03885fd1efe004c79080a71eaa3a5c38c866d183a12f41b68cb9073d003600b8825002e002438c800d0ec20b442b38165087a134437c85ff0bae142c2568ff082cb005c0b2874a818f086c3a5400d801a11f437c871d114a469c11180c6801b17fc26a85bb0e32005c37c871d1162201c45291a70cda0024355882505fa0dec14580c7061248e44618ff12292113c35a82670306038c03281c503fe15d44d9800d113205b47bf40c7802e209406385410e95135606380170df217fc26a8825178a28742b68c04818f160400b80090d56031c33e448384ee0bdc1778fbd1a5a28120ffd1490c5242aa0e2c1ff234207146cf433d914a0b268d3804e8463146c2419016827b285469689ea818f3d743758ff680db029c1b6404f918620ec91c40178e3217fc00b801d0cb601f40bb8ba70df23a8c4e88fd9157215c4027871f114e1fec36f802700d71d7c558404f9572143c03540278bea1aac2bd835d081a2d8c72d8e8d045200e40638efb08fe3e7200bcd5f0a5a009c11a813d02ee300c45388771ed61be466e804f111233f435088af0ff21bd45ee8e950f363e642fb894b15062eac3e9850f039a0cf42a1801700da0b2209ec02702ee300c45685e90fbe27444fc862b14be282c51c8c03114e1be437a828d208617e42828487022a08c4520406d891e1dac70b813c804f01b429686050a3e156c11a8d5f180622bc3fc8027194231a4287801717a60bcc3bd8ac08ab717fc28f855b05e62cda302c06d14c1) (q (ReplayFast.packedGroup 6 0x170c141cf6102d22ecc7ad422d818602fc14c830281b3030c05f80d91dfe016414c8303212d036601e909f214e099c13790a30312018422380d3018a35ac04292b70f6a1afc33b89ad211a4a2406c8dd109da39b20d7c03d213e111c06980ef01d2423c77f901f04ce02141aa414781ee428c01e909f088e034c1d98e5501d23bfc80f81bd0b86397a07bc03d213e111c079839901a611b43259099213a0ecc0458e5501de03a4095901f211e3bfc7db81bd04ce01840c0931081e700f402084ae81db04ac7db404181d23bfc80f812b1ec20cec7db403d81a635ac07980ed01e2423c77f901f1caa021401e805f01ee429c141804100ea22d4834822d05a2373474181af21364a3c0de8147263a42342098263213a11249c541af81ee429c079908f01e239540768eff050622d46e6803d01a601d41688e83203e08b41cc80c506c611ec31a81af214613242738d570d8e0c7c7db909d0cee112c1fe8f6110724b84797436385a242841cc846d09be426423d83b921490b461db83c107564264852894f213508b60c18181045a428c7db90a1076e0eac84c8f8321350a0e1418784845b060c0c090a3212e3edc271822c855308b484b40f781e239540768eff007a034c07b82d1251e01d4168909b08a20d8c85180f3211e099c0788e5500be03b477f8085203e034c3c182a9102205fc7fc42d185a242841b190a30ba2137c6f6436381e6423c13380f11caa017c0768eff007a021480f80d308a6060c9c58811263a1f1c3f08f6102d2151413a81a286b33ee472a42d181ee4264079908f04ce03c472a805f01da3bfc01e8085203e034c1db89bd0f060b44851845303062042168c0d301e203b477f901f01ee426472a803d076e26f43c2931d055231347fc42a98f0a4c743c180f3211e099c0788e5500be03b477f803d010a407c06982a91022425c0c08fb7020202640af8dc68553030c05f844d213a1564660920081ef03dc078813881ef03dc84d845101e6423c13380f11caa017c0768eff010a407c06982a905a20d569c582e3a63a06f2168d01f0306428c2e88dec8553407c15481830302428c2718fb6855303dc84d845101e6423c13380f11caa017c0768eff010a034c9c58283a63a03b4130ceff03a7407c0dec3771ec103de079908f04ce03c472a80ed1dfe00f4042901f01a6031405f8d6b078e0c9c7dd91fd0992074c23684e709ba428c7db845303061f841718e6d01ee06f41b641d39f760f1c062832723fa03cc847826701e239540768eff007a021480f8d6b03a623047db8261089a104c84e42618302132419380d3017e1f841718e6d01ee120c1b641d381e2395480f90a1099203cc847826700be03b477f808501a6030c85185c108a6060c44c87af02be058c2a186311ff1071672a909f095e0ecc640909882a305440e982a882a3141c0a881c5043e0d644d782751ded07160e28260839f0a0416f90dc838b0d641aa81cf06b2074c0a88743038a0d8c141870505a209d44d785931af1073e0e98359054e0bf421581c506c6129c791813b06b2074c0e287050bfe1aac0a882351d2a159c3a182d104ea073c1408d7920e61ad480d84aa894f074c0e2815124c6205479682d088570d641aac42b081a1aac3a183550d6a453c34c858b043a48e493582e488570d640e9815109ea129c79692db009d0d6695186fc83b3307c40f842a83a7074c0ec431b881a052a0e9c1d30cca05da0e9cef703a607660b28e9483a7141c18d81d3193e1dfc7cd86fc83a713141ac86af02a208d418d873f0ade3e4c63381d30efe313c37e871503b2300c13088a7043e17ac343431b86363a542b384c50e7635a43578164894f29ec2b78a7684c331a42b78ca082a33a546c18650825f05442538faa81471ab41308881014604ba1b1cbb906c50d5638287430eae232493182e506aa4d5a2bfc3bd0c6515d644592548ab719a40bb45298afe3b7227dc5910f9a1aec67a449ba20e43fc266910489034c847dc4415846e0f0a1e2c5430b5d0cb608a8134863b14ac24042c98a360c72134c75b2345096e3858d8882430b2462385292546307403e812112d2096c24d864d1d9a016e20a8baf00b61aa40ed8fb304d104861648c470a524a8c60e807d0d520f14515873902423abc5f08b530dfe1c7c45888070a5a13ec548425b8592311c9518c1d078a28ac12d8121878a28ac1648c47187204842ba8b9f0592311c68388a5024230e49518b530ab618bc1968596824330e4294864d0592311c9518c1d00fa2ebc19c8c25024215bc68388a7114a21248d380b7096a19ac61945758a121a5a294c5290592311c2ba82f5160614b42d145758592311c60185751162201c54882c9188e14b46308b028aeb0b242d18c46878b05dc5f083c51872067c1648c4705ee4a8c5a990530ece164427f81211a9630ca1e2c2c9188e0f142ba85a3a54630722bac2c9188e2a440bb8be1180622c4403852d09f73cb458143c58592311c37c8a9102ee2f8417b815f0c9a4a8c03e8fd71d9a17bc2968b0304ea35e42c08b5900361ad462881c109ad0b2629484fb185a0b245158969246214d41e28c2489f70b245158575187213ec61f86f5245e489c6128be10ade168c581893f05ea38048e245a38592360c51543c58aea30e49b188c909f630fc2b78e9307890b260bb8be10592) (ReplayFast.packedGroup 6 0x407c03b8e5501eb03a477f80f3000a000406980c3212e2d2c8678fb71ff221c40de40f38002030c0af8163198e3fe203fc0771caa03a477f901f01ea01dc72a807f007a427c80f8001000a02e445587c9263a01dc72a80e91dfe034c04c40b98302425c04ecb4b1f6d01fe0748eff008a3d8203bc06f00ee01fc09b409b8e1e3fe203fd01f00ee3edc0c0806f00be000401e909f01a611b484d8443013603ac847807f264242ec84681c7013a022c043909d1ff204146e4409d800201bc80f846d2136026c075908f00be01dc7db8181007a427c22180d300fe4c8485d908d038e00143779097040e429c4d683df020a027203fc0d901a601fa03bc001000a030c0818293024d01562a180b88083000437186ef046a08e402a4005807a427c2648041213201dc72a8cd10f064a9c95e89b52136137c27790a11f6e001484b40b98362427203bc4c9007a427c06980e900ee3bfc80f909b09be13bc8508fb70b8a060414140778082426401e909f099226d4414931d01e50106020909680ab1ba48464041807a427c0208443213613bc7db846d2142034c02a8e55000a407c97085c50f963d249518d28808300f484f80b92142010472a8077203d02e684b80b900ab13fc00086e30dde02fc02a80f709f20c9c14c926081ef03dc00040b9a12e000472a80b91f6e03de1609260817300f484f901f0b8a036406989b1000b407c0c084c901b200f484f80d3023a20dc153800505fa0c1405c407789be01dc84d40b98b8a35dc4de4001800204e40748eff203e02e407ac1691ec102e60748eff007a427c07a90990002428480f85c501b2034c2a987950f2e1e8c3de846f017222aa07ac0f5213603641e6812081eb00f484f901f01d23bfc00090a1044e0b8c41f40f381d20982000c0410002407c04dceff1caa026c3c981bc8003036406980e91caa000403fc075007e3d82000c03d213e000484d844301b2034c6d140778992138c09f8fb6800313fc000858b01b200f484f80c51ad611b426f909900ee429403f8eff01d203ac72a88fd211e33643c584370f6642747d886211a16198203fc0c5000211b426f80d9007a427c069807f211e03bc72a80f70596429c365803d213e025400080d901a635ac31e80f3213a110423785bb1bd903ce2aa8335062e190203fc03d012a0364137812107ae03d203bc4df07aa0e046c54001807a427c85180010b86407a005c3d509ca13745214001a146000484d800b1dfe407c0428065007a427c22280d901a601dc51b814480ef01dc01e909f088a03640798e5501de423c131908d00fe210441f930114fe4c740a3909d064a3e146d483fb09a63fe42a190711f6d051e1ff9069037608ca03bd0a700ee423c0778e55203e036401e909f092603de420809b81b2120203bc08500ca00f484f80d904ce054c80f400b8002426c03290a301b200f484f80eb211e407c005909d011601dc853826702a501de84e8325203e03ac84780e91caa019401e909f2146111406c80d30d6a01dc84c809f085e11bc41f8a7f212e3d047e18ff880ef1114021843d0c66210441f90db1d62083c4118a7f04c60d2430a899c801700f484f844501b2034c462803d213e111406c80d308de407c0748e55007a427c06c80d300c203ac8478263211a099c85380e91caa00f403b909e800300f484f90a3088a000404d909d01ee3bfc07480eb1caa423c13382630016429c8468841264201de050841f20c24264736807681ef428c01e909f088a03640e987930f2e4c843de800b211e03bc1ac40f3807a427c22280d901a6231406c8fb8813700f484f844501b201fc420883f2642208c53f931d0136423c07580ef06b23bfa04dc26704c6098406c80e91caa026c7ea90a48137429c06c803d213e19344a79099008601dc191899d0692083c30a407f81b200f484f80d308dd000601e909f214611140008eff01d203ac847800b1caa407c01e909f01b2034c030c05f108220f49908a37000601d2005c0d9007a259484f4001807a427c851844501b2034c04280011f6e01840c493888003407c042803d213e428c22280d901e6132407b880f146e017c000800b1caa03bc847807f213a026c1fe8235047e08e433b9069241e423203fc05f1caa01fc3b240f781b200f484f80d3028903ce8518183010a00f484f844501b2034c9c480d9007a017c72a807f12c2258c27385da81b300f484f80c51ad60e6406c90a1077a0ebc1d183bb1caa426484d90a501de03a4193894f211e3bfc80f838f214e171413380f7214603cc0c1885f028e13ac0308fb681ef00f484f80d921420ef472a80ef211e0e8c84d83bb214a0ebc84c894f214e099c2238399203e17140748eff010a034c4608fb700c206043bc40f3807a427c06c90a1075e42641de8e5500aa0e8c84d8327045a425a06cc399007a427c06280bf1ad603cc06c90a5077e0ec472a909901de03a402a832719ce11b48478eff203e0e4427384dd2146170c0c18fb700c2051c13390a70c7635cc07b4147807a427c222808501a61de207bd261212d03660798399007a427c06280d9129e18d484c81c51aae03a484e8eff203e06f43c7880f03e2267206cc0f3007a427c06980c51ad6429c07b90a3028e4264640832719ce41bc31084bf0c72132427384dd1f6e01840c481af01b2423c0758eff203e))))) (q (q (q (ReplayFast.packedGroup 6 0x12011c4df08c60e3c011805080c330d42d740518002020481681308093118c2e883cf090901167b08045203e018477f8169012a01241e780e10c96428a024c0611dfe407c7b08169012a014484c804d008a012406a8e5481c3407c0308eff1ec205a4070809480c3407c07590a30306106484f901f01d6428c2e180ef01ca108c21080451ad6051c0af81a7060a0184292852b060d018620c909f203e03ac85185c3088a046c84d80e5008a040c3b2846f07ae018472a40eb8236426c80f80451ec2192c26f80eb07320f5c7fc8e550e1e150c0a94147a03e039485180ef0b860692075c4df031e03aa0a2c05f1f6e04ac72a411b8236051c04980010289055e348927c8237106484f805121320e6c221901f01ca428c07781830b860694237815f10820184980811b1ca9051e20c909f00a242641cd8443203e03947b0845f080a428c07781830b860694237815f02c220f47fc801510a23eda08ed1fb1eb503be0289099008a1f2c3e3932101de334472a811d21360f5c3b2411d80a242643e5932119a2395498090a3023701cc4da410380a242641cc839b0eca426a077c4c900a2426402292a7257a26d484d84df0236428a06ad28f01a9038608e80448157095426987b9106229e2028cf61083e3bfc2098147012901167b080e11ff201140b0901e808b011477f80510152040a028cf612142011477f841f213212c40268419213e0ebc0708ff901f6000402880ab02be225c3d687bb069617fc66182a480a33d84850805101dd038607090a308be063c000809301a1053641180f79082089a070c0f7213e011477f90a101c2407c0a6841f2131053607285bf030606943e787bd075e124a081d0a11ec2107c84c8f51096228e2070c0451dfe0fe407b909f01c2014485085bf088a024c7b0800102be107c84c804d09620ebc081846f10824c049708823103a3e1c7c483470696145c84d8fb7063e003422e849505320b1a081c0f7213e011477f815f01ce22f484740e19caa03840a640f7808a106477f4045a03e01148518f6102d2025485080f70326040a022cf61008a428406b818302d21704523411d879e1d9408d87b1263a047480f415388c616e40ca9096829b428484e8f611caa00fc0a6909f077a16fc222820c81373d840c5809b203d05368508e551ec200fc20c84131dfe42641db80d5028f05a480f41379ec200fc22a8457213a426c1d584cd023f047c03a40db812a04dc06c40959ec2036c07c8fb701f63fe404a90bd1999036e84f80db1ec10516613909681b7036c02287a8826f3d8402280d482373d8426484e702363eda076cf6101f205a4022889b1eb501267b083f90826106408e90991dfe1e4c3ca92e10f4601247fc813702561dcc7db84c91eb501267b084ff08d203ec31b804911b2061407641379ec204dc0c785590b621324271813f9eb63eda09bd09b1ec20004851818300e63cbc7db818b1ab504767b0841902270ddc77f41038002356a07bc4ff026903d67c38deb112d01ce26684d301da4282002c001000a218c00283270b76427c7b08e55007e038407a838f087e01cc85283bf041901ce84f8005064e03d43b2909d071e118c72a80e11ec200fc2dd800110f6478c420932100e639b42c085df050d03d684f8e5501c23d8401f85bb00020e641e583c900ea42943c4878d003a1e8c3de80f508ea10fc06840f58b76176c7b08193031e3edc80f8ff902c21c1a002c005213216ec84f901f01ee03d472a40f787ae1d94076909f213a110407285bb1ec206040098eff228a057c38382b50f9d03d6079909d0a761d92079ccd11a5e10f2075c4631af500167b09099009a427c85084b1075e00147db80f9203e176c0c08463204205847fc818f01d503be72a8cd10f0a4a040894005a132427c85083af1ec212c402685db08c6064c002858302ea03ae2dc85430ab2182c84e40058bb6407c84c909f21420ebc7b084b10272001451083d9214a482c4e38a3b0cb601f45d78a34800b3d840b08ff90b023de4002407f808626f203cc399079a0f2c72a90a501c2027c420932100f201fc76740d9a4ae395204fc41f013d03567dc80d5117502e684d80dd19a60aa425d409f95ca4272030c18301ca2104421806126421e8c7dc80791f9e0c4477f827320d22fe4847409da14e02664cf9096812f39549908fb900f23bfc47e807f84a6081203bc3b70241015640783fa808310a477f403d8992133c1c784632145001621a827b261d00060208eff01d23954075908f000a428c80f803d213e036402a908d0002093c73689b709d1015602f808904c6054a000c001038e08aa020cf61007a427c00290a3203e170c22280d901a601140b48e2d0131001600080d9007a034c002901f0172010484c807f1caa08543c1878900761e8c02a8ff900ee06942dd86410a86053484b80fd013901de80f80551ff205847b040558082426406c803d00fe395410a8783101e01dc000909f018604140ab82b700a901fe03b80f5203d01de0af8041213200f484f80771caa138404f8efe80ef057c020909901b200f484f80ef01d2423c77f85530f2e1ef43cf90a7082a425a020c001000a407c05c803d213e034c03b8e5501de03a48478eff010a01fc850846d2136019422180f301ee3d840b980450082025c3c78811212e099c1e190a681ef) (ReplayFast.packedGroup 6 0x3952020c0011ad60102032c32306ee38ac1fd404188ae0b1201fc015008a4274002844b0306022c0328051271500ee947812b00e604fa018c045213a008c84c80051ec242840188ff90076150c5aa403b808a42740458023213200142258183002a428403f8e551ec212c42e0803f10aa01041cc803b0a2901068508f61008a42740028023213200c47fc844b064604d4020859f10ca015653f83fa8083062c2c580451ad613242668d8f2136115c4598395066236546fc829a807f011484e802321320014225832300a900c607d81610a92225c1558f80802b001400080310992005472a803b007a3ba484d403d80e6001201dc3d307d2426c26690a0802b00c40578f61004642640268045213a0014225803b00820e6403a87830122426c66984cd002a42847db83e7007e00f4852908f003a365c25d409187323d8400083cf08ae0f4485090a51f1200747db803d01a1010603780310992008c84c80451ad604841dc928f214a115c1ca86350c72429c72d902304d626b4846403d808a42740c58f8f013500c60578f61004642640268045213a00f47db80411caa024409c803121364a3c08f40318002115c27388b3006231b484b40919ec2008c84c804d008a4274002844b073201d43c18789254e1eac53c909b079e42842e08d9c8083011484e802321320c8c0028f6100820e641e983e921363fd48504041807a3edc01f908f00464264002858b008a3d8402080fb1ff2023c0c586b920e2333484d8eed185a0e740244041807a3edc01f908f0d8a41a405a80af004642640028183008a42747b080010082423413581ad212e429c3b78a5d03a21e8c047808d0b763b6c0d24041807a3edc01f908f004642640028f610122425c0c886b92136010407a804982564282020cf6102be05a47fd8efe807f00041318267212e4234853809114b900f601190991ec200147ad803b1caa03b477f84bd1ec203e4022909d08960e641e980ab213500ee8fc878925c21f2c0578f61004642640268005030600040378075217e4a3c1cc8457090a16ec01e81a68047008c92b81308047495c72a80231ff2023c0c5803f214200ec2a19070807f03740028001026e034201dc03b2136495c0118ff9007e011484e92571caa037402f80050896060c15d403f8202062c047800101a2116c853826704d6423c84b908d1b8e41dc85e403b89ce3eea011ce5501ba3d8402f8023008a4274002844b0306022c2a48b511f021f0401d81410f8e068c01ec30504e6324484740239ec205a40204005808a42747b090a3000a428402484490882113484d909f214e008c04a8e55007e26f43c192bd013242641e388c1064e3edc01e8f5a8133428c0028045213a0124224909b089a429c01190a11ec2025472a803f137a1e143d084b106460d1a04ad0a3000a011484e80490892426c220909f07a604d40c984ef116600d49518126804742841cc802321320ed4852847b09de04d2024c049212d01fe02f83b701ba4b1403f4049800a04e47b080052142025484c84b12146000402490a7046e267c77f808f11de03ec7fc40499ec2025484c804d21460654000804908b226fc846800504d60264208808f011a3fe40b981671dfe23444364099808a427484686812132423c04c86c320d2364c3f580bd0aad0266846826b008a427434090a1213242941da809921360f4c09040998642188c41740958092036485181950002012422c89bf211a00148508045213a022c7b080dd012a0eac168909b214e3eec7c1826b09923c3c7db40959ec201242148eff02d2036a024c0052142011484e8f61213e020407285c51dfe012472a803f01e60ef44de90990f1a1ef404f404981023bfc00290a1213e428c7b080992136012484c814d1eed012600290a1213e000485180811dfe02344cf90a70092026484d8045213a0c9404e90a507ca025204ec09d1b2102560408094813b4c0407b4099800202340ca846301a101268508399075e0e8c84c909b0047230409a4005a146001401180490132020404a84ae8133428c011800108b237f204ac4bd1dfd01268518f610092025472a803f01ba01d43c2931d013210a40894099a146427c002909b1ec2025472a803f01ba01d43c687bd008a42742248470812b012401180010d9902067b081690129014606b80dd05863bfa024c00100921164011808109090126022909d000a426c224832500920204028883f213e03947d34081a132011484e8005213611247b085bb0ba2427c07280f308de395441f8843263a1e8c1bb8eff228a057c09587071f6d014653f8045213a0f141fd4049800a426c022909d00a23d82011c0052136011484e8f610732012429d802300a313242718f85023a3eda024c399008a4274002909b064a11247b0800107b60f8c1f0909f1caa4294072803f00ea00743c192a706fa026425d4023808a4274002909b0892426401183e907ce395405c90a480474264022909d000a427c01183ed1caa33443c1880f078a06c2011d099008a427484f80e50732426c85280231ff2063c2038841107e4c0453f8883036212ec2a18df28047007484f80e51ec2000401182cb0139008e0b080fb009a3ca2002c045213a000423690990092427c072800507320f5c72a8cd10f1a1ef47d340058002012426f846d08c60e3c1988023134e)) (q (ReplayFast.packedGroup 6 0x30635a80c081b3140489940d7a5460022017c02f1dae41642148175020e176a04ec2ef10d502666bf856904d102563708d4e80332a0c00e8ac305be006455c809d151600f44e882f70ae201ac090809914e6245c152923103961bbc371829705922a7437b850d012a2af419f828b04960dac0ee837f04ae2ac410e85a9016d025604c8a73051a006455c803d13a215c448b81df03c6299c15f8dd9158100f600e8ac3007a0b7c15086ef1c1900f604e8099003a2b0c16f806b0242006455c8a9d0a1a0bf401e91050a562a92035c09d15160264539801d1586006455c853f05be025455280d7153a0d3c859806b13a1035e1968e36813b0074561809b8eba0b741108176813300746f48ac2803b0074552801911ba2ae200ec0191572245c00e8a8b02ee0b6c6af8f9b153a05b455e867912da078c6a185f107060d4419b85cd07f21e042048ab0803b00749518a72803b006455c82a7003a13fc79b8513246e125c090800d06be2af200ec71900320c143b08ab91a0e342c4588591100e2ac484089d107521a7c35e8a828033245c28f809925462a2c4e88a7305ee027456186ff001a026c55e8ab10cf214b40ed81e314ce3d5454e801906124b7c40b859911522a9438e85250c9a3d2c00e409d813a2a0a011c7050045035639d8574817b0b64092401b8b02006a05cc6b3025102d69518110815f15ac65a402f8b0e3b72010c02f004102ae3608e66813f0cbc22e8d8d10ad027604d8ab1013227440a1856d05be13642488aa481372a0c04e809b1585027628f8a8b254629cc04c800d00122af42f78230813702644e89293153a15cc37b851f151615dc39d82f70eb614f416f8d51053e1ccc6bf869f0c26072c385864d0eee2af465b8abe81334a8c04d853b0b06026404b8ac30a3e245c00482a5054205d47c8813517420a5c14a84a11b1d026e2c18099012e026c56140978eb6136404b409b8242026c54e851f151614449518a73001231f44538d0b109202745588ed30b32163c541409d81362a7419e8c7c8137026404d8c11097a3b5a04dc34f01334a8c53985830a3e0b7c0ba8ac30276026c47a924b01321ffc4538c031a0e02741468a82813b13fc326858b0d6a1c1490982b103ce04542678625154a39dc55f409982ea04ec53980991515026e5458a73119202669318f231505025e6bf853d07ba22542ee8139116e04d400f8193024d025616f8e1324de1d3c26c8ab900a22af438682a707320c1402a8151012a48e482988c913a23a4c53382fd07d602a417040958cce2afc028858b0b222ac424f855d07f2346c1b58b951581024641088c90c023d8a046c52b2209020616f829e80f34a8c052407585ee2f52039c14303ee3562034c28121e9016e10f8bc6803b193400e92a300fa195402d8fd6803329cc11a861f001201cc35285050bde01d432685cd0cb21cbc19c81210caa31f42888069114e00642784075846a187c039823b14e61bfc38e88a724c6462c541407394e608d430f82f5001201cc11a861f05ea193400480a50a0a17bc2e686590e5e0ce409086550a2201a466784f080e71bfc38e88a5234e1d8c027856b09e101a620686ab0981019616d8000806b106c01a405f8cc63f9202cc2df0549015616f82c880a319a413f404d841239e2024ccb1154e0de4549404587e22a3a020c29712fe0da201fc7030b2a1bdc8df403d868a4d8a01dc19b0e4100d60f680008063106c000402d8ab60d9a011c2f504ea35e200ac6e720ce30a2009c1df0501001616d8035005a350a000d01f0026020477f80150002017c1614001800a004c84f85c301ca011484e844b0306022c3bc801301023bfc011909900b20054046800100623edc01d803d0082429c133803f211d00f6009909f213600f425783a3009100f6022909d064a4c849808013213e03947b08069007a3c4472a4041864e22142328d3d0e2218ec63684eb187500ee0098005213e170c0728045213a21048f140318026001484f85c301ca060c000803b211e00fc853803125c21f2c4c240319ec203e40119099002a00c4002403f8026020477f8023213200046b5826b212e42341268431085e0c4c142403b9ec203e40119099002a0014009909f0b860394022909d0896060c04581b7214e11cc42092e100633d6c12a84c91a8e426a011c0150026020477f8005213e170c022909d01e60b0a00ac0050026427c2e180e5008a42742258f610732005484d80232132013419180f308de395442083d710463dd48504023802a426c00980811dfe001484f85c300f100561cc801301023bfc002909f0b860394022909d064a00c484c8023214213340349301002900c6022909d064a0014009909f0b86039422580f308de3954420803d260201a2011c3990026020477f8005213e170c07283e307c2025c00ac841013d004e0028183008a42747b080232132013400a803100260e641f483cf1caa426c06e80752642080a009c031002a00140c18045213a3d8401f803b1dfe035c1bb80130f261e3c2c692e11b9e3d6c0a2403b8062005401180050306011484e8f610082426c028820300aa4b8401d4041808200c202ac0151ec2008c84c804d000a060c022909d00a2080c980932100e500fe0188045213a008c84c83231ec2001422580651dfe010484d8055007d01ce03a8f85007a) (q (ReplayFast.packedGroup 6 0xcca008c7050d05003e3518e4480074a8c4a68941010e022401480030df219fc00888a70ffe01cc33b800f016602c47b389af020e300a008c01124c6000c041802b0a5a021400a89030cb6022c0eb81dd12ce072c931808510ee01cc00180830172029405d813306720dc44d9408b80060a8c14980a4805700ac06a40858052021c04480bc80571fb40148003010a022433c81cb002a247c7848902802b498c0158028802325bc00a885d010e022c67880ed01e600444c580790005004603986ad00520c1400187190106075c0ee90791cd23eac68d80f516c63334065876100e6346c20680b1011602246a490030ba6175407291eb20ea43647df90d521ae004481540f580e61034356873900520c14001871917c6173c30740f38116021c42e8cf124c600a4044810300e6360c8a0840d0af63eac0aa8105054503b600a852d0005005642e8073010e022c06a85ef002a072c0768cf101e6249c6df8e8c81e7072c3f68029010a022417a8101048103b63f68029010a022449282f5048209d448540d593561fb40148085125a4a5400c40bd9ab2251a039c00300520c1406b4029805201cc4ae4029800600a4056c0190df21c7432f85cd06b60482014c95d005201ce00180ed135500a64a68003114e00a442e92630fda021c0458085011214b47cb81cb125a0bc417582470db21cfc351855113760c6c4cb4029800614b4931894d00e600a448e4073810e022417882eb051a2502014c08701120bb200ac6790007000c079895c80070054496801901ea0bdc0438085011209d40018073048a1cfc0b787c510360c3a001c029039609d400180f5138202240cf80ad017a26bc5e340bd938200a40e58080815b24dc040c75b0a7a0202039c2d510320c3a014c0f504ea0bdc04280890c360902001c00303960b4c4e0400381ea0bdc4e08003010a022400c827504821fc43e283dd1d21005600a8029017a03d40568c5f131215b407989571382021c04580890a6e2f1c6ac80730922202424386d10db225dc4008ef10e1a4a8c2c584f723ee24da056c0f3095203e2014c0290d5a270400180ac805327043ad80f5017a021c045808901ee223c44688050fee03ec06a81110ada33c401482f70c9226aa014c9c10eb6000c01480f3168a2542088c0bd01e6021c0448955020735644a240fb810e022c4c8856d19e2148c2a7896b0a3225f207bccaf01ab27043ad80030052100a056c02904b9005605e8003010e022c00a88ed09fa218440280d4802b02f44e080f3015a0bdc4aa8de9002a24c2056c0bd138203cc05689551bd224c41738942817b03cc4ae8087011202f407a8cfb0f864c9c6ac894c81eb000c47b40bd81ea1ab44e08003005202f412c89a081eb26ec07980f5010e02244a68d5912b903d6045808910161f9c67e868b1366270402f89aa81ab000c07980870112238c6ac88e4817b1d6c4d040ad833e33dc67d400380062702015c08701123562001c0f30056000a00ac087011613f46518d2c800737a44a68d83002a02f417e8087011602246ac880521a236cc4678f7b208a000c91c89408007021c0448d59100a233c40687f70116162c001893709fa4d8c49a8eed1265000e04380891ab2201446788091002057c38288c30d6a0a3417780ad000603540a885bd09521c6a06ac7450d3e072205ec087011624844a1895712620bc49ab880d100a1fdc46784fd24724d8c4aa858b1dda254a00acd83010e00542c58de9017a24844a1893105e24d5c9359238817b37a400a858b1b06021c04480bd01ea3bc43828940817b021c04480f7123d005600a8de905be0bf404490ca802b00546c1927c802b040c9bf8d8302ae1db4349801501aa268405e8111022603ec4d990c71f62149c6e141138c8a26cc6ab90c682234d7434781710ea6055c34987270e52046a05ec015017a040a06ac0150206106405ec08526fe3c7a00acd830206005405e89a1029e035207dc70b0ee102f69ae8119017a1c2c7e240bd82321a4c9bf815726ba405c8388d9b0de21c347d880fa802b044c349868f1b06055c3b6810326ba05c420c875313421c4c05e8111022a16fc812903502361c8c39480150c86135208dc135202e41c2088c52b0221045606a814f05fe412205ec1110b82170c29580bd05fa4532089c68f1b06055c081935d1342044c0b884190ea604542e185c122f21cac898411581aa053c17f904e8227044c6c189a102ae021408a8f330b7e14ac79a41158206044c0428d831342055c77a869302ae02142e08f350a4e432480b88d682272684088c5951301040e04380890206268406a895d129a15f46b18ef10e062602083c98f0c4a082c0f94103934203542ca857d1ac62602080c275003103ee0428f1f1e3a3b5426989770b2225ca07cc087011602244ab8989178e317c4518d5881ab021c045808912ba25344cb90931ab100ae07c875b1b8a07f40458085011200ac0548ce301aa33ba07cc75b0116021404480f900564d746718d8708322ca495440f99db214f466a8423085a10c483540f7923a1c1477840f5928624bc6f2890281ab236c06a4029805200aa079c09b138103be35787390c1d028e2be80a31f22068201dc509007503b67cd816c81d74a8c00640e58e72131c11740938126086a070ca8d13a6189c55d40dd82d6171a06dc4a31d71) (ReplayFast.packedGroup 6 0x469c4538849005e19e447c8103053a05dc090803b001e00c45f78511016e0ce401781030d5217bc30b867903b6078c39c88f90a5a05dc38c867301622d1c5fd85990c5d00c60188018807719e47238610806300bc33c8103053a300c45291a7114e217433c81db03c614b407a8ad5161248e4461804f0d6a003c26d859907f2024c5878cf109462dda017c0a5005100b62c18531005d00ae670889c805300b40bb87191fae00c401d8d83001202e44fb8029127a067c6728b750d6a3d642fe86ef005500ee01881770e323f5c60188b1100e2a5402f403182ee1c647eb802d168602e405a922f180e00ec5fb402d82ee002438c81211fae00b45f78b431512144437f8c03114a1ff401886ad1bea2e4c35a828d1d860abc60781e70bea3b1c66b4031914a1ff445392630a222a245a180091bea1ad45c98a9505ca3b0c10e8999181d00b60bb81210e323f5c0188051005a1bfc38e88b1100e017e1cf830880a300b40bb8a94805b05dc38c81211fae360c0164031805a00245ae8a6f180614444588807022e24ec0af8d0b1bea0c2c1848f2d0b16060c35a845304de038c1338ad101da17f42c880a3001d00b60048677017227dc49d8b4316ba29bc2b982f71806144431f88b1100e00a40ce81991a1637d41848f2d08a6099c35380ba805302e437c89f700ea2d0a007c00f005a3012007c177001e00a4016852702b23012014c00f0062393c016853902b230043ad9243150e00a459f4031805a003c2d7803117e62ff42ca805505be14fc06c8bee8063090c007402d805a323c00782df060a4a8c17e8059012a077c01890dc805b4a8c02f8b332546017c028802d0dea29ac56686a5183e314c40a85670fda4ed494a405f860a0a9c00782fd00a200c40e740519b0600b2007cc9900a2003c06b405180a217bc0078c99180a006402f8b1705ea3cb440b88a901aa300c090864d0e5d01469518677001e32646028019191e2dcc32d86ff0e3a229c45288b124c6469c3fe8807118648e47968453177e1dfc8c581b31ecd003e5df8177193200b4028805f001e020460188a7190e19e42c480850cca43cc931802d0d120b3c0ba813b00ca4d5c5b9406585e22c4c0328acc810317341ad8176801f01445df8c9900fa300c453888900be2c5c64a821f02ee003c088405f8a5a3262028c165005900d619f8120805b020c16f8083005a34dc04182df00a20064649803516e501466f48082805b045464c812100a200b402f850d05be0264644405f80aa315a016c05518ae0064525812100be05dc0168081017a301438285730cba0cfc6768fa3102a205c43b884910021df425c84b50216043436a86d9091a181c15882b3039a03e2040c05f02ee30140cf8121067e0b7c040853d191102060bb92a3220a444c73886cd0271017e16f805502ee01440168a4517fe019c02f819f190a14f4040813880bf05dc5ff92a316e22aac37b90e71f46205440b881324c620048d388c317760b9476181131915014608a8c992546014402f8019192600a45b94083822a3262028c1151932020c01686690a6601448458665072e36bc0a88c5718e63254649828f0dee1c0c1114083822a006408c8083000e0b5a041c01902321dd404180fe823305dc60281150232046c0038c5882374a8c58b8b7318ae379428e8f030a5e0a3a08ccb1725461bdc0168c531e5a36bc40a8b7324c6008c35a84d7043a0b945df4115822a00645df92a3001a2dcc647877f0221045608a802d024205dc06a4115a54614b40068c8e8227087434f86b50cf63fa464641118cca324a075d0310c59035600c8c0509e2197c3db8308817b4a8c5b9402d817a00b464740bd817a03ac64c40bd9496026c17b8c04805b3ef405e852d03be03541798a15005a293206acb8f005a2f0205ec0bd13ba0bcc56f40bd85e20be4501406594ca07b403240b9854e003460980bd022a02e491c88cb1002006437f820b1ece0fca05cc2a70012003408880bd022a03540898fa301c60bdc33b86ff003226a41f9820b04e60a3405c41138dfe204c6f88112822b0a9c06a82f70dfe0c2496f8d790d6a044e40b88a923360a9c006858b09fe193438c8fd91fae235443790e31a6a16649498c8e81ab003452d40bd82220a9c00680090dfe1c746728f5d114a22c43fe8807017a0d5c18440bd94b6099c22986771f46060c07186bf0fa21ed405e80d500c60ab2088c2a7020f003400c877f179902e61b990470a82114c35f81830f6a02e2038c5f5015601c423c8d9e820b0fdc2f940a98afa1acc0548409069a10ea081c17701ad04060579185189d03ee326872f0ca903d63db8f2c80bb03d402e40f98312000a07bc1ed0a8103d61f781fe81e7227c13e40038006228203fc00300fd03b6001889881cb000c77940d580064ada065c00303f102f60018d048177000c9c540b980064dca059c7390526078c0ed860d190e37ba058c4c30bda079204bd25f038502560f0828081070d94041409181860a84265817a81172014172408991d632ea043c28d0dea1c14244859526c614040488248810b102c02b40838eb614bc04a8d66810335fc04086c30a7a13643ad829f032e0dd404b40559ac2015200fc5910b322d9a002c01f000901ce1d2874d0c3100c62788c04805739f44b3402983da0b7c0184015832e0a92005c4570016)))) (q (q (ReplayFast.packedGroup 6 0x242209fc73f01760ce4013835b006e45c442391a703c204f426d86b508d504f639f869f0216015c09e84db006e0ce438186b522e24974423413d821617bc34d8dbf0c39015e08580568273166463f4137815a325a099c7f71a9900d60028fd7006a2e22098c0f923260072083c1ed01f103fe6c1800c816f02dc08381108163037c07f884480e302c4038412f8062042c089412187420482094c3a7024104961d5812082470ecc090411f8cba048208ec3b90241046e1de812082330de409041178a8616d208ac54324a5003e2af800e8227158400741118ac6003a086c565001d042e206800e820f103c00741058b4a003a081c559001d03fe2d5800e81bf16b400740bd8b42003a05bc4a5001d02c62bc800e815b127c00740a98e76003a04ac2ef179d002e1e7800a80fb16dc8e485b4807f15bc01f407580be4a8c91c807480bf037c10f82e8805f4a8c033402980be00bc949802880bf003c2b680a4805f009c2b980a4805302942b88082800705dc090800300fa02c405482f701ae33b2001c50d0052000c04a82f70b92067c92040038a1a12a40a88705247230246b888c9119a02f4017817f02c221243df84b7016e1b64247848d068215047c681e9000500a6014805f015a48e46f288c90132212405b81e1067e001205bc50d0952054490880b7096a12e436886d91ae2058495a8f8d005100160028cac81f700145e440e1800a038206ec00501b90126002804881f3001465840f5800a43da079c0050b4d03be002831481db00140bc40eb800a2c8a074c0050759037e002849c81b3001430f40d7800a1cb206ac0051b3103460028d2a818300144e140bd800a257a05dc005190502e60028b6c816b00145db40b1800a3032057c005183502b600289d28153001452b40a5800a298a04cc00513cd02560028b488127001458e4085800a2bea041c005194901f60028b7c80f300145eb4075800a2cea037c00515ad019e0028b8680bf001450f403b800a2c4201cc005154d00be0028a8c805300144fd4027800a31aa00ec005196500360028b2a8013126400740058012360c002400980124a8c03c8b810012003403c8ca7004e0024002801d00f23d343bf88b1100e3cb40b28b92804f0024951800d003a01e436e8b1e80134a8c002800d001217bc01383850cf2052c1fc8589005e03ec18d8c03001e229c42e8175027633c427e8c5e804f00249518005004e01d4006867902960fe42f7801d01f60c6c601800f114e22c442e880700be02bc2c58e970075009e00480050e3203ba012c737001d0016951803b00120094013835b010a00143234027804a14b40068027164a00940068027182a00747968817115202b2013c0250cf2072c00680090bde1be401d8399003a195c7a688ad114a1f943ef87fd004e00a40f6821901be00e413884ad001e38fc684859b01d6167420e4039804a14b401d8679003a00a40f686571e9a072c45687e5043201bc45287fd13ca00e429d8dd7055900e600e8f4d1162201c79d4029804e0074012852d15aa09d45a34027803a009433c81cb0a5a3c1c56a80250cf2072c00e8f071e9a22c44038f2d168d00960068079194e01e40838b80801b020c03c92a30052002438c90b5007200340828d07114e21740128b2f1cb500960a883f9081a003c474854c801b020c951800d00f201f2006c009004a42dc01c80ab001a16e2012c08300f24a8c014847d001202ac35585f5004a009c00e86b500ce103474688f1098241dc049858b027a169406880e9042221ca049c08300f24a8c03ece970051019e0418079254600a423e85e100724394006c18f0012020c03c92a3005242d405585f5004a2e9c37d800c8073020c03c92a3005242d400480ab0bea009439c8711071600e423e81b90b02148406d85e3001a176c7a286fa8073020c03c92a3005242d401c80950a1e326a01cc0090d56009c388808300f24a8c014838b165e21fa013c08300f24a8c014803907161c4401380090e720af485a85f51936318c8d7850f038203046fa4039804e002439c82bd010601e49518029216a1c640828d07114a469c925808300f200240138739057a438a013c0272546020c03c8009047a00a405590b51b0600360078079005202e40068067166a27dc5ae8c23068644442c58b7516d20e2c0914027801208f40418079254600a42fa8e8d06ba00e4013400981ae357c03e8083001101f6052809302a201f405480991d42142c5e88b24815302940498009003a14b403e8c03115a22943ef87fd01522c9c0588ec315a902a603e80a917a61dfc5c240a9980622b43ef81510d4602a428540b18c562b12054c62b167102967cd80d68147031407940998a5a0022017d0b5005d025603c8c628013002403c8ca880130024049c03b00fa300c23e8fd31a1100260498009254601e403e8c03114e498c3798a5b170215c45e682f305f63e62049c0791935002695181650011020e332803a810340cc00740759b0200ba036c6b3087201b42194039815208a4097803880e31574007406583de003a02fd19704260c245f7400d801a02e45a140378a060482010c0370041014635a8070809f44548878549200100ee951802e806315ec007402f805e00ec00380308077048432f8018806300bc296810311f200c433c81e3057e0a82018cc03114a) (q (ReplayFast.packedGroup 6 0x3c400a4007800612f40038059032e02440b94007802a000c00384bd02ee02fc06180a300f600242958f430e9e097c007800d000614ac26c870d2546146c15092b909e634741c68010801f000c061825f09b21c3425e81770146031405f92a300fa045c05692b9001e0a843768d1d016e1b244878011254605dc17e890480234a8c0bb82fd1d922944000400f865e347404f400da54605dc17e8dc28013002403d80c3017e4a8c09a8a59024d002600184bd02ee028c06980c3000e1c9429e8ded00120a84001853d254604ac02a84bd02ee0bf43778cc725723b24006910721fe113c00789c9138e272c2698e36801f00047ff90391f9207ac416400da54605dc17e89f1252227d2004c4bd018a1d946738434800f000c25e92a302ee35fc18e80090dc61cc43a6874f054a26940cb80c3018a37b466381b500061b8c398874f0dde105c4638006801348c4001400785fa003c02e8139220d001616f80038006001c001801b0b0a003400b92a3000a0bf46d8876123b9001600180c92546002400d801101a2005c00280ef00421a9400e4021802e0264042809320a601ba00ec0030192394400d801101a2002401480050dea46fa008c0050dea0024014801701e6006c010801d0d421e443ed85e9000642d42c280c9254603847288031023e00d48df8603011e0a440084021800642d400d8585001a005c06486ab0046009c9228251091619c48a4401b804a006c3598017000642d42c280c9004204b40da80a70211009600b8036804300347eb86752291006e004801701de00a400190b5000a14a419c801b005e007200dc003165a42d400480c900363f5c1c7800d002e036433a80688013002401680028013000c2c280050192360c01280eb003a17a401080a90012239c974833906a648249518b15039600cc01586090e2e21d401e91a700764d8c04940218006032406883c5003a03ac00b80e9000a1bd4951927d1ca20bf486980210a8e016a01bd2a305f900963558739002e183a010c003019200ec7038092801b009400680170006008407492a3005a01bc00180c9002e021400880d925bd009600280170006032401b80f9004a2fec05a81d9007100de001800d046a48241b78037254614d41518033007a19d4195403d8396001411a8003005a161c00b80c911ce4ba476b81f503aa0ce420f8175183204ec00e838910ea469c993807500be03ea01bd0b50005009600190b5023100360148005002e000c85a802101de0034012801d0bd200c400c402581da001437a8003019202ec38188fb004a46fa018c11f018d00860108003216a3f5a010c021000642d433a402186de00c401080f8806b000c00485850dea0194088858b021646fc350801c8043005c001858525460bf46de91dd0042256c7ac87608063005c00190b50192188408c92a30092080417e8ebb017100be7eb81be804f02ac2c280c90012042c03080238216002403840179abe000a008c0930b2a00ea001c0030022029417980788023000c03c82f101fd000e017808302a2009c37b8011000601e401180a50e8a1e6c3cc88051192216c00b8031007e02ec01b813b26ae00d201bc011015a003c2c59239006b3e6c03340238046059400840238006009c37b802f02a207843cc885b005e054401386f70106000c357801102ee199407c80230e0217bc27d8056805f147c008402382620032008c003002200a401380af014a1bdc17b802300f2289404e88151192035c37b8745100a1acc0808035003a11dc0174035800a17a4017c03508fa17842c59239005d008e00180110052009c05280af05ee1bdc00c80f5238900469518079015e019c6c180d900320034011809515b226bc35a80f9003a08744cc4003807a05dc01b80ed004e00f400286a1003a1a7c05780791b06029400c92a30cea019c008813b028604bc2c58003021604bc39c8581016e173c03640118e822ef4008805101f100f601e8037000a009c076802f01761c0c24486a1003a1cfc34f8741008200c4085808108fa47ac03c80a1051a021c66b869901f2087404586da810f0a3439e869f0e821ad44618011119204ec3c381130bca0414735869a810302ec041808700f101066c180791736029201ec037000a1a8400e869f2546030401380ed00ce00f4020847d0a42360c03c80a51cb2043a020c037000a1a8400e87390d3e020c03c82e7014a0594307403d810202f406f803108fe042c0408f9d016100de01e8037008202cc0f0869f020e0352059c079014a050c00c80af00f207840068c1f102a498c78d802e808300f4052803703c205dc1ad86650d3e035403c8107174e179c5d7808301660b9c033403d806e1a7c0f080790082030406e837b070a041c041859102ee00f43448665059e03e4033828d01ed041e2f78739021602044c6832904ee071c09b4041806e078434f80dd06f6003406080af00f2162400c8041183e09d440b87e3020e0a8c0bd841f0295041e2f78739175e1874323864d039602cc13c8217020e019a01bc037003a1a8c0f0800c8203077c513869d00cd00de39f869f0bde078401380bb091204f401b861d0b32040435a846b119221742a583f9029504060f08027017604f42cc87030bde1cfc34f869507f204cc080403783c2009c05d813d0e7e0ce41ad803722e2211c42d813f07f2) (ReplayFast.packedGroup 5 0x43f4010c0770119007e001801b000a39e400a90ff002616cc00ed1030236023200ac0030402000400d80051cf205dc004800d024a0484094910522063244026852b00060154022401387263f7c00a90fc8013002400d800502ee18841008001003a442c7b986251aae442433784db0292194c009804c803b188400e84650d9500760028e790c4243fc09484012205002600186210402000400680090992489c9378e130e9e0074919801f13c6442c7b9826d070e0f6464083d109de045c4228e7921fa440c7e480d319a2111c6e987831ffe203c08181b12201007e31080cf02fa063c0c9939f0d963ffc7e4903921ba442c7b980fd01c609941e880cb088e440a00ec0030012489c0ad80030c42002400e85271c2649bc91382010002442c8828f73220e0e1c1ec8c8107a2114c73c90fd2206010c2df857f0ca6013414481aa803b000c93787470a4e489c38684c9040200040318faf0d96100406788eb070e118488191052202441c86e885909e616fc073826501b602b40c381151ffd002600186210042008c0ac80090d9623ac233846509350026001802302b2008431082010002003400e8fb10012022423185b722164414880889102fa40e41368625089a43f403f910907b239e2004c0030c420084011801d1f6205640048d8f00963ffc88091070a92043408986e1063100260108023003a18841008001004a189400491051f92133c883400980060804000826d1f62056400688eb060208bc448817d031a0cc4086804f001244cc89c9127207a0f64226807f09a10026004801e804b3f4489d84cf226d007600181590c420804000800d1ee6012c044801c8043000c31080210a7e000c00681590d9631dc20088eb08ce009a010c0030c420804000800d004a008c0ac8029009631dc010910b220e441431285bf22120f4488140258006009429f8029800618841008001001a05640448c7722163dcc312910907a22412012c6210402000400680211f62008c63b8025005218940159133227217141e8912c805717042e1913507a244aa014d1370b8244ea012d0410c4208040008625207e0f641e8911f004a009e883906d2209009600181591ce20c04143817d106a3ea40728e34804714fc0014021800618841008001001a4b8c63b853f00020c342e0903b0c52410200ec001061a4b8c2678fca803705dc17e4017825243fa00ac1232205002600481ed0271004617e800f8136000a006c0030a3e003426c853d04d21c2c008800505fa003a008c0030eb606a2007ce79220a049403b90ff072643f2006c3dd000500262cc85911541001e73c907b041e4372002c005000e))) (q (ReplayFast.packedGroup 3 0x149c70992270026013402988b71209004e6488904801701ac0024007800634dc002c097000e006c0028e7902ee000400590fd003201346488d192206221c00b400b800e006c0028e7902ba003403b81210246047488290ff2206442400590c9052e0d82003c0030036001473c801d0006004c064801b002a43f400f80010e1600140ae8177001200346488427084a10a437280070042008c331825b0bda12cc112402388523c6406480051cf20fd411a80cc80433c6486e804720f5007e001925f03f601cc15c400780360014026800724be000200ac003003600140108e788027000c00d80051cf2005487f8013003e) (q (ReplayFast.packedGroup 1 0x1ac34282cd0ca5000600180070012000463f80050016015429f91050a02319a005c0070012003464f40018016001c1008001000a00240068c9f0006) (ReplayFast.packedGroup 0 0x60b7c9518011000a001c1008001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36606 : (runProg 6 (evenMask 217) (s36606,get4 s36606 0) p36606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h56 h63 h64 h74 h76 h80 h84 h87 h90 h93 h94 h102 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z7354 u28 28),(R u1 Z3 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z4970 u93 93),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1897,Z5627,Z1897,Z1897⟩,⟨Z2566,(R Z6741 u74 74),Z2566,Z2566⟩⟩,⟨⟨(R Z190 u84 84),Z3784,Z7539,(R Z190 u84 84)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5111 u84 84) u93 93),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u102 Z2071 102),Z5812,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2735,(R Z6843 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z424 65),(R Z4124 u84 84),(R (R Z7735 u28 28) u31 31),(R u65 Z424 65)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5254,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2243,(R Z6144 u74 74),Z2243,Z2243⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6963,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4611 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,(R (R Z5496 u56 56) u120 120),Z1791,Z1791⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6460 u31 31),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3341,(R Z7145 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7415 u80 80),(R u65 Z22 65)⟩,⟨Z1038,Z4992,Z1038,Z1038⟩,⟨(R u102 Z1959 102),Z5665,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2613,(R Z6764 u80 80),Z2613,Z2613⟩⟩,⟨⟨(R u102 Z289 102),Z3841,(R Z7593 u28 28),(R u102 Z289 102)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5158 u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),(R (R Z5847 u56 56) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z2777 62),Z6863,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u76 Z523 76),Z4203,(R Z7752 u28 28),(R u76 Z523 76)⟩,⟨(R u1 Z1663 1),(R (R Z5300 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2273,Z6224,Z2273,Z2273⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7007 u31 31),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z778,(R (R Z4663 u56 56) u120 120),Z778,Z778⟩,⟨Z1822,(R Z5530 u93 93),Z1822,Z1822⟩,⟨Z2428,(R (R Z6536 u28 28) u31 31),Z2428,Z2428⟩,⟨Z3388,(R Z7170 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R (R Z7452 u28 28) u80 80),(R u1 Z38 1)⟩,⟨Z1097,(R (R Z5026 u56 56) u120 120),Z1097,Z1097⟩,⟨(R u7 Z1981 7),Z5696,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2660,(R Z6789 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z319 71),Z3878,Z7624,(R u71 Z319 71)⟩,⟨Z1379,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1379,Z1379⟩,⟨(R (R Z2185 u74 74) u122 122),Z5980,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨Z2863,Z6883,Z2863,Z2863⟩⟩,⟨⟨Z606,(R (R Z4359 u56 56) u120 120),(R Z7773 u31 31),Z606⟩,⟨Z1727,Z5436,Z1727,Z1727⟩,⟨Z2289,(R Z6300 u80 80),Z2289,Z2289⟩,⟨(R u62 Z3192 62),(R (R Z7058 u28 28) u74 74),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4723 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1838,(R Z5564 u93 93),Z1838,Z1838⟩,⟨Z2461,Z6604,Z2461,Z2461⟩,⟨Z3446,Z7233,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3741,(R Z7480 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5051 u56 56) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2691 u56 56),Z6815,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4064,(R Z7692 u28 28),(R u7 Z341 7)⟩,⟨(R u76 Z1439 76),(R Z5228 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2221,Z6052,Z2221,Z2221⟩,⟨(R u121 Z2956 121),Z6925,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z653,Z4477,Z7808,Z653⟩,⟨Z1753,(R (R Z5470 u56 56) u120 120),Z1753,Z1753⟩,⟨Z2345,(R Z6368 u31 31),Z2345,Z2345⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7097 u28 28) u74 74),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z909,Z4931,Z909,Z909⟩,⟨Z1858,(R (R Z5595 u56 56) u120 120),Z1858,Z1858⟩,⟨(R Z2505 u80 80),Z6717,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3506,Z7274,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3593,Z7370,(R u1 Z7 1)⟩,⟨Z976,(R Z4975 u93 93),Z976,Z976⟩,⟨(R u102 Z1902 102),Z5634,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2585,(R Z6745 u74 74),Z2585,Z2585⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,Z7550,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5121 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),(R (R Z5820 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2744 u61 61),(R Z6848 u31 31),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4150 u84 84),(R (R Z7739 u28 28) u31 31),(R Z436 u74 74)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5274 u56 56) u120 120),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2248,Z6172,Z2248,Z2248⟩,⟨(R u57 Z3034 57),Z6968,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4623,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1797,(R Z5509 u93 93),Z1797,Z1797⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6476,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3355,(R Z7152 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R Z7427 u80 80),(R u65 Z26 65)⟩,⟨Z1056,Z4998,Z1056,Z1056⟩,⟨(R u102 Z1963 102),Z5673,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2632,Z6772,Z2632,Z2632⟩⟩,⟨⟨(R u102 Z293 102),Z3860,(R Z7598 u31 31),(R u102 Z293 102)⟩,⟨Z1355,(R Z5165 u84 84),Z1355,Z1355⟩,⟨Z2136,(R (R Z5857 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u126 Z2803 126),Z6867,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4241 u56 56) u120 120),(R Z7757 u28 28),(R u76 Z580 76)⟩,⟨(R u65 Z1692 65),Z5308,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u76 Z2277 76),Z6240,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3115,Z7018,Z3115,Z3115⟩⟩,⟨⟨Z811,(R (R Z4681 u56 56) u120 120),Z811,Z811⟩,⟨Z1826,(R Z5545 u93 93),Z1826,Z1826⟩,⟨Z2434,(R Z6556 u28 28),Z2434,Z2434⟩,⟨Z3415,(R (R Z7192 u28 28) u80 80),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R (R Z7457 u31 31) u80 80),(R u1 Z42 1)⟩,⟨Z1102,Z5032,Z1102,Z1102⟩,⟨(R u7 Z1990 7),Z5754,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2664,(R Z6796 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z326 71),Z3882,(R Z7634 u31 31),(R u71 Z326 71)⟩,⟨Z1391,Z5210,Z1391,Z1391⟩,⟨Z2189,(R Z5996 u31 31),Z2189,Z2189⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R Z6892 u31 31) u74 74),(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z618,(R Z4408 u93 93),(R Z7780 u31 31),Z618⟩,⟨(R Z1735 u38 38),Z5441,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2310,(R (R Z6316 u31 31) u80 80),Z2310,Z2310⟩,⟨(R u126 Z3197 126),(R Z7065 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4912 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1846,(R Z5570 u93 93),Z1846,Z1846⟩,⟨(R Z2477 u64 64),Z6644,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3470,(R (R Z7248 u28 28) u31 31),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R Z7491 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5092 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R (R Z5783 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2706,Z6822,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z361 71),Z4086,Z7705,(R u71 Z361 71)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5233 u93 93),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2226,(R Z6068 u31 31),Z2226,Z2226⟩,⟨(R u121 Z2960 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z663,(R (R Z4504 u56 56) u120 120),Z7825,Z663⟩,⟨(R u102 Z1757 102),Z5475,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u62 Z2351 62),Z6408,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3320,(R Z7104 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z919,(R Z4952 u93 93),Z919,Z919⟩,⟨Z1862,Z5610,Z1862,Z1862⟩,⟨(R u57 Z2512 57),Z6724,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,Z7284,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,Z7380,(R u1 Z14 1)⟩,⟨Z983,Z4981,Z983,Z983⟩,⟨Z1923,Z5639,Z1923,Z1923⟩,⟨Z2598,Z6750,Z2598,Z2598⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3811,Z7581,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1251 57),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2095 57),Z5828,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2761,(R Z6854 u31 31),Z2761,Z2761⟩⟩,⟨⟨(R Z462 u12 12),(R Z4168 u84 84),(R Z7743 u28 28),(R Z462 u12 12)⟩,⟨Z1637,Z5283,Z1637,Z1637⟩,⟨Z2256,Z6188,Z2256,Z2256⟩,⟨(R u121 Z3058 121),Z6984,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4635,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,(R Z5514 u93 93),Z1814,Z1814⟩,⟨(R u63 Z2404 63),(R Z6500 u31 31),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3373,(R Z7156 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7436 u80 80),(R u65 Z30 65)⟩,⟨(R Z1074 u93 93),Z5013,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1969 102),Z5681,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2642,(R Z6780 u80 80),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z309 7),Z3864,Z7607,(R u7 Z309 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z5169 u56 56) u84 84) u120 120),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2151,(R (R Z5866 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u126 Z2816 126),Z6872,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R u76 (R Z593 u74 74) 76) u80 80),Z4319,(R Z7762 u28 28),(R (R u76 (R Z593 u74 74) 76) u80 80)⟩,⟨(R u65 Z1700 65),(R Z5421 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u76 Z2281 76),(R Z6256 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R Z3119 u122 122),Z7029,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z821 1),Z4696,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1830,(R Z5553 u93 93),Z1830,Z1830⟩,⟨Z2449,(R Z6576 u31 31),Z2449,Z2449⟩,⟨Z3424,Z7208,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R Z7461 u80 80),(R u65 Z62 65)⟩,⟨Z1109,Z5037,Z1109,Z1109⟩,⟨(R u7 Z1996 7),Z5759,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2669,Z6801,Z2669,Z2669⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z3898,(R Z7654 u31 31),(R (R u71 Z333 71) u87 87)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5216,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2198,Z6012,Z2198,Z2198⟩,⟨(R u57 Z2940 57),(R Z6897 u74 74),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z632,Z4431,(R Z7791 u31 31),Z632⟩,⟨Z1741,Z5447,Z1741,Z1741⟩,⟨(R Z2320 u61 61),(R Z6332 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3207 126),(R (R Z7078 u74 74) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1850,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1850,Z1850⟩,⟨Z2485,Z6664,Z2485,Z2485⟩,⟨Z3488,(R Z7256 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z157,Z3762,(R Z7512 u28 28),Z157⟩,⟨Z1183,(R Z5098 u84 84),Z1183,Z1183⟩,⟨(R (R Z2053 u38 38) u56 56),Z5792,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R Z2716 u84 84),Z6831,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z367 71),Z4094,Z7714,(R u71 Z367 71)⟩,⟨(R u62 Z1509 62),Z5239,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2235,Z6084,Z2235,Z2235⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6942 u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z687,Z4590,Z7831,Z687⟩,⟨Z1767,Z5482,Z1767,Z1767⟩,⟨(R u62 Z2364 62),Z6424,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3324,(R Z7122 u74 74),Z3324,Z3324⟩⟩,⟨⟨Z938,Z4957,Z938,Z938⟩,⟨Z1866,Z5615,Z1866,Z1866⟩,⟨(R u121 Z2541 121),Z6729,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3533,(R (R Z7297 u28 28) u80 80),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R Z7404 u80 80),(R u1 Z18 1)⟩,⟨(R Z994 u28 28),Z4985,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u102 Z1954 102),Z5648,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2608 u122 122),Z6757,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R Z269 u38 38),Z3830,(R Z7589 u28 28),(R Z269 u38 38)⟩,⟨(R u121 Z1276 121),(R Z5150 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2769,Z6858,Z2769,Z2769⟩⟩,⟨⟨(R Z514 u12 12),(R Z4182 u84 84),(R Z7748 u28 28),(R Z514 u12 12)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5292,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2269,Z6204,Z2269,Z2269⟩,⟨Z3071,(R (R Z6992 u28 28) u31 31),Z3071,Z3071⟩⟩,⟨⟨Z761,Z4644,Z761,Z761⟩,⟨Z1818,(R Z5519 u93 93),Z1818,Z1818⟩,⟨(R u63 Z2413 63),Z6516,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3382,(R Z7164 u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R (R (R Z7444 u28 28) u31 31) u80 80),(R u65 Z34 65)⟩,⟨Z1079,(R (R Z5018 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u102 Z1974 102),(R (R Z5690 u56 56) u120 120),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2647,(R Z6785 u80 80),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z315 7),Z3874,Z7614,(R u7 Z315 7)⟩,⟨Z1372,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1372,Z1372⟩,⟨Z2162,(R Z5960 u74 74),Z2162,Z2162⟩,⟨Z2837,Z6877,Z2837,Z2837⟩⟩,⟨⟨(R (R u76 (R Z598 u74 74) 76) u80 80),Z4344,(R Z7766 u28 28),(R (R u76 (R Z598 u74 74) 76) u80 80)⟩,⟨Z1712,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1712,Z1712⟩,⟨Z2285,Z6272,Z2285,Z2285⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7046 u74 74),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4709 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1834,(R Z5559 u93 93),Z1834,Z1834⟩,⟨(R Z2453 u127 127),(R Z6588 u31 31),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3430,Z7219,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R Z7469 u80 80),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),Z5043,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2012 71),Z5766,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2680,Z6810,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z337 7),Z3939,Z7674,(R u7 Z337 7)⟩,⟨(R u76 Z1430 76),(R Z5223 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2213,Z6040,Z2213,Z2213⟩,⟨(R u57 Z2947 57),Z6912,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4448,Z7798,(R Z649 u93 93)⟩,⟨(R u102 Z1749 102),Z5465,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2336,Z6352,Z2336,Z2336⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7088 u74 74),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z897,Z4927,Z897,Z897⟩,⟨Z1854,Z5588,Z1854,Z1854⟩,⟨Z2497,Z6708,Z2497,Z2497⟩,⟨Z3500,Z7267,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3778,Z7517,(R Z166 u12 12)⟩,⟨(R Z1205 u56 56),(R (R Z5107 u84 84) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u102 Z2058 102),Z5800,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2722,(R (R Z6839 u28 28) u31 31),Z2722,Z2722⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4112 u56 56) u120 120),Z7725,(R u1 Z389 1)⟩,⟨(R u62 Z1520 62),(R (R Z5244 u56 56) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2239,(R (R Z6112 u74 74) u80 80),Z2239,Z2239⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6948,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4600,Z7845,(R (R Z703 u74 74) u94 94)⟩,⟨Z1773,Z5490,Z1773,Z1773⟩,⟨(R u126 Z2380 126),Z6440,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3328,(R (R Z7138 u31 31) u74 74),Z3328,Z3328⟩⟩,⟨⟨Z943,(R (R Z4963 u56 56) u120 120),Z943,Z943⟩,⟨Z1871,Z5621,Z1871,Z1871⟩,⟨(R u121 Z2548 121),(R Z6737 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3548,(R Z7322 u28 28),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R Z7355 u28 28),(R u1 Z4 1)⟩,⟨Z971,(R Z4971 u93 93),Z971,Z971⟩,⟨(R u102 Z1898 102),Z5628,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2581,(R Z6742 u74 74),Z2581,Z2581⟩⟩,⟨⟨Z194,Z3789,Z7541,Z194⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2074,(R (R Z5814 u56 56) u120 120),Z2074,Z2074⟩,⟨Z2738,(R Z6844 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4135 u84 84) u93 93),(R (R Z7736 u28 28) u31 31),(R u65 Z427 65)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5255 u56 56) u120 120),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2244,(R Z6148 u74 74),Z2244,Z2244⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6964,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z714 7),Z4614,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1793,(R (R Z5500 u56 56) u120 120),Z1793,Z1793⟩,⟨(R u126 Z2390 126),Z6464,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,(R Z7147 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3635,(R Z7416 u80 80),(R u65 Z23 65)⟩,⟨Z1044,Z4993,Z1044,Z1044⟩,⟨(R u102 Z1960 102),Z5666,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2619,Z6766,Z2619,Z2619⟩⟩,⟨⟨Z290,Z3854,(R Z7594 u28 28),Z290⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5160 u84 84),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2125 121),Z5848,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2781 62),Z6864,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z526 76),Z4204,(R Z7753 u28 28),(R u76 Z526 76)⟩,⟨(R u1 Z1666 1),Z5301,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2274,Z6228,Z2274,Z2274⟩,⟨Z3104,Z7009,Z3104,Z3104⟩⟩,⟨⟨(R Z779 u12 12),Z4666,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1823,(R Z5542 u93 93),Z1823,Z1823⟩,⟨Z2429,(R Z6544 u28 28),Z2429,Z2429⟩,⟨Z3390,Z7180,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,(R (R Z7454 u31 31) u80 80),(R u1 Z39 1)⟩,⟨Z1098,Z5029,Z1098,Z1098⟩,⟨(R u7 Z1984 7),(R (R Z5699 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2661,(R Z6790 u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z320 71),Z3879,Z7625,(R u71 Z320 71)⟩,⟨Z1384,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1384,Z1384⟩,⟨(R (R Z2186 u74 74) u122 122),Z5984,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6888 u74 74),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z609,(R Z4371 u93 93),(R Z7774 u31 31),Z609⟩,⟨Z1728,Z5437,Z1728,Z1728⟩,⟨Z2295,(R Z6304 u80 80),Z2295,Z2295⟩,⟨(R u62 Z3193 62),(R (R Z7059 u31 31) u74 74),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4724 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1839,(R Z5566 u93 93),Z1839,Z1839⟩,⟨Z2463,Z6632,Z2463,Z2463⟩,⟨Z3451,Z7240,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3742,(R Z7481 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5054 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R (R Z5776 u56 56) u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2694,Z6816,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z342 7),(R Z4067 u93 93),(R Z7693 u28 28),(R u7 Z342 7)⟩,⟨Z1464,(R Z5229 u93 93),Z1464,Z1464⟩,⟨Z2222,Z6056,Z2222,Z2222⟩,⟨(R u121 Z2957 121),Z6928,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z654,Z4485,Z7810,Z654⟩,⟨Z1754,Z5471,Z1754,Z1754⟩,⟨Z2346,Z6380,Z2346,Z2346⟩,⟨Z3317,(R Z7099 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u90 Z910 90),Z4933,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1859,Z5596,Z1859,Z1859⟩,⟨(R Z2506 u80 80),Z6718,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3510,Z7275,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3594,Z7372,(R u1 Z11 1)⟩,⟨Z977,(R (R (R Z4976 u56 56) u93 93) u120 120),Z977,Z977⟩,⟨(R u102 Z1903 102),(R (R Z5635 u56 56) u120 120),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2589,(R Z6746 u74 74),Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,Z7559,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z5823,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2745 u61 61),(R Z6849 u31 31),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z447,(R Z4151 u84 84),(R (R Z7740 u28 28) u31 31),Z447⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5278,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2250,(R Z6176 u80 80),Z2250,Z2250⟩,⟨(R u121 Z3046 121),Z6969,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4627,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1799,(R Z5511 u93 93),Z1799,Z1799⟩,⟨Z2401,Z6484,Z2401,Z2401⟩,⟨Z3357,(R Z7153 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7428 u80 80),(R u65 Z27 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z4999 u56 56) u120 120),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u102 Z1965 102),Z5674,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2635,Z6774,Z2635,Z2635⟩⟩,⟨⟨Z294,Z3861,(R Z7603 u31 31),Z294⟩,⟨Z1361,(R Z5166 u84 84),Z1361,Z1361⟩,⟨Z2141,Z5858,Z2141,Z2141⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6868,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4242 u56 56) u120 120),(R Z7759 u28 28),(R u76 Z581 76)⟩,⟨(R u65 Z1694 65),(R (R Z5310 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u76 Z2278 76),Z6244,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3116,Z7019,Z3116,Z3116⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4683 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1827,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1827,Z1827⟩,⟨Z2438,(R Z6560 u28 28),Z2438,Z2438⟩,⟨Z3417,(R Z7194 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R (R Z7458 u31 31) u80 80),(R u1 Z43 1)⟩,⟨Z1103,(R (R Z5033 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1992 7),Z5755,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2665,(R Z6797 u31 31),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z3883,(R (R Z7643 u28 28) u31 31),(R u71 Z327 71)⟩,⟨Z1392,Z5212,Z1392,Z1392⟩,⟨Z2190,Z6001,Z2190,Z2190⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6894 u74 74),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z620,(R (R (R Z4409 u56 56) u93 93) u120 120),(R Z7781 u31 31),Z620⟩,⟨(R Z1738 u38 38),Z5444,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2316 u61 61),(R Z6320 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3198 126),(R (R (R Z7072 u28 28) u74 74) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z864,(R Z4914 u84 84),Z864,Z864⟩,⟨Z1847,(R Z5573 u93 93),Z1847,Z1847⟩,⟨(R Z2480 u64 64),Z6652,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3471,(R Z7250 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,Z7494,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5094 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,(R (R Z5786 u56 56) u120 120),Z2035,Z2035⟩,⟨(R Z2713 u120 120),Z6823,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4090,Z7707,(R u71 Z363 71)⟩,⟨(R Z1472 u61 61),Z5235,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2230,Z6072,Z2230,Z2230⟩,⟨(R u121 Z2961 121),(R (R Z6937 u31 31) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z664,Z4575,Z7827,Z664⟩,⟨Z1758,(R (R Z5478 u56 56) u120 120),Z1758,Z1758⟩,⟨(R u62 Z2354 62),(R Z6412 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,(R Z7111 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z922,Z4953,Z922,Z922⟩,⟨Z1863,Z5611,Z1863,Z1863⟩,⟨(R u57 Z2518 57),Z6725,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,Z7285,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R Z7398 u80 80),(R u1 Z15 1)⟩,⟨Z986,Z4982,Z986,Z986⟩,⟨(R u102 Z1951 102),(R (R Z5640 u56 56) u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2599,Z6751,Z2599,Z2599⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3823,Z7583,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5136 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2097 57),(R (R Z5829 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2764,(R Z6855 u31 31),Z2764,Z2764⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4172 u84 84),(R Z7744 u28 28),(R (R Z464 u12 12) u26 26)⟩,⟨Z1641,Z5287,Z1641,Z1641⟩,⟨Z2259,Z6192,Z2259,Z2259⟩,⟨(R u121 Z3059 121),Z6987,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4636,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1815,(R Z5515 u93 93),Z1815,Z1815⟩,⟨Z2406,Z6504,Z2406,Z2406⟩,⟨Z3375,(R Z7158 u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7437 u80 80),(R u65 Z31 65)⟩,⟨(R (R Z1075 u87 87) u93 93),Z5014,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨(R u102 Z1971 102),(R (R Z5684 u56 56) u120 120),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2644,(R Z6782 u80 80),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z310 7),Z3866,Z7609,(R u7 Z310 7)⟩,⟨(R Z1365 u28 28),(R Z5172 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2154,(R (R Z5869 u56 56) u120 120),Z2154,Z2154⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6874,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R (R u76 (R Z594 u74 74) 76) u80 80),Z4335,(R Z7763 u28 28),(R (R u76 (R Z594 u74 74) 76) u80 80)⟩,⟨(R u65 Z1701 65),(R Z5423 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2282,(R Z6260 u31 31),Z2282,Z2282⟩,⟨(R Z3120 u122 122),Z7030,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4699 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R Z5555 u93 93),Z1831,Z1831⟩,⟨(R Z2450 u127 127),(R Z6577 u31 31),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3425,Z7210,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R Z7463 u80 80),(R u65 Z64 65)⟩,⟨Z1114,Z5038,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z5761,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2670,Z6807,Z2670,Z2670⟩⟩,⟨⟨Z334,Z3899,(R Z7657 u31 31),Z334⟩,⟨(R u90 Z1424 90),Z5218,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2207,Z6020,Z2207,Z2207⟩,⟨(R u57 Z2941 57),(R Z6898 u74 74),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z638,Z4435,(R Z7792 u31 31),Z638⟩,⟨(R u102 Z1743 102),(R (R Z5451 u56 56) u120 120),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2321 u61 61),(R Z6340 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z7079 u74 74) u80 80),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z887,(R Z4919 u84 84),Z887,Z887⟩,⟨Z1851,(R (R (R Z5581 u56 56) u93 93) u120 120),Z1851,Z1851⟩,⟨Z2486,Z6672,Z2486,Z2486⟩,⟨Z3489,(R Z7263 u31 31),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3763,(R Z7513 u31 31),(R Z162 u12 12)⟩,⟨Z1187,(R (R (R Z5099 u56 56) u84 84) u120 120),Z1187,Z1187⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5793 u56 56) u120 120),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6832,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4100,Z7715,(R u71 Z370 71)⟩,⟨(R u62 Z1510 62),Z5240,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2236,Z6092,Z2236,Z2236⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6943 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z4591,Z7834,(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1768,(R (R Z5485 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u62 Z2367 62),Z6428,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3325,(R Z7123 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z940,Z4958,Z940,Z940⟩,⟨Z1867,Z5617,Z1867,Z1867⟩,⟨(R u121 Z2542 121),(R Z6731 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3534,(R (R Z7298 u31 31) u80 80),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R Z7406 u80 80),(R u65 Z19 65)⟩,⟨(R Z995 u28 28),Z4986,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u102 Z1955 102),(R (R Z5650 u56 56) u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2610 u122 122),Z6759,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R Z270 u38 38),Z3833,(R Z7590 u28 28),(R Z270 u38 38)⟩,⟨(R u121 Z1277 121),(R Z5152 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R (R Z5840 u56 56) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2770,Z6859,Z2770,Z2770⟩⟩,⟨⟨(R Z515 u12 12),(R Z4184 u84 84),(R Z7749 u28 28),(R Z515 u12 12)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5295 u56 56) u120 120),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2270,Z6208,Z2270,Z2270⟩,⟨(R Z3092 u64 64),(R Z6994 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z768,Z4650,Z768,Z768⟩,⟨Z1819,(R Z5522 u93 93),Z1819,Z1819⟩,⟨(R u63 Z2415 63),Z6524,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3384,(R Z7165 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R (R Z7446 u28 28) u80 80),Z35⟩,⟨Z1080,Z5019,Z1080,Z1080⟩,⟨(R u102 Z1975 102),Z5691,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2651,(R Z6786 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z316 7),Z3875,Z7615,(R u7 Z316 7)⟩,⟨Z1373,(R Z5176 u84 84),Z1373,Z1373⟩,⟨Z2164,Z5964,Z2164,Z2164⟩,⟨(R u63 Z2839 63),Z6878,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z599,Z4345,(R Z7767 u28 28),Z599⟩,⟨Z1714,(R Z5429 u93 93),Z1714,Z1714⟩,⟨(R u76 Z2286 76),Z6284,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7048 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4711 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1835,(R Z5560 u93 93),Z1835,Z1835⟩,⟨Z2454,(R Z6592 u31 31),Z2454,Z2454⟩,⟨Z3441,Z7220,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R Z7471 u80 80),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),(R (R Z5044 u56 56) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2013 71),Z5768,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2681,Z6811,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z338 7),Z3947,Z7680,(R u7 Z338 7)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5225 u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2216,(R Z6044 u80 80),Z2216,Z2216⟩,⟨(R (R u57 Z2948 57) u61 61),Z6919,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4458 u56 56) u120 120),Z7799,(R Z650 u93 93)⟩,⟨(R u102 Z1750 102),Z5466,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2339,Z6356,Z2339,Z2339⟩,⟨(R u126 Z3302 126),(R Z7090 u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 Z899 90),Z4928,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1855,Z5589,Z1855,Z1855⟩,⟨(R Z2502 u80 80),(R Z6713 u74 74),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3501,Z7269,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3780,(R (R Z7522 u28 28) u31 31),(R u76 Z178 76)⟩,⟨(R Z1207 u56 56),(R (R Z5108 u84 84) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2061,(R (R Z5804 u56 56) u120 120),Z2061,Z2061⟩,⟨Z2723,(R Z6840 u28 28),Z2723,Z2723⟩⟩,⟨⟨(R u1 Z392 1),Z4114,Z7728,(R u1 Z392 1)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5245,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2240,(R Z6120 u74 74),Z2240,Z2240⟩,⟨(R u57 Z3020 57),(R Z6950 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u80 80) u94 94),Z4604,Z7846,(R (R (R Z704 u74 74) u80 80) u94 94)⟩,⟨Z1787,(R (R Z5491 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6448,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3333,(R (R Z7139 u31 31) u74 74),Z3333,Z3333⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z4964,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1893 u38 38),(R (R Z5622 u56 56) u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2550 121),(R (R Z6738 u28 28) u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3550,Z7325,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7357 u28 28),(R u1 Z5 1)⟩,⟨Z973,(R Z4972 u93 93),Z973,Z973⟩,⟨(R u102 Z1899 102),(R (R Z5629 u56 56) u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2582,(R Z6743 u74 74),Z2582,Z2582⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3799,Z7547,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5117 u84 84),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2081 u120 120),Z5817,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z2740 u61 61),(R Z6845 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4137 u84 84),(R (R Z7737 u28 28) u31 31),(R u65 Z430 65)⟩,⟨Z1606,Z5268,Z1606,Z1606⟩,⟨Z2245,(R Z6160 u74 74),Z2245,Z2245⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6965,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z716 7),Z4616,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1794,(R (R Z5503 u56 56) u120 120),Z1794,Z1794⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6468,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3352,(R Z7149 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7418 u80 80),(R u65 Z24 65)⟩,⟨Z1046,Z4994,Z1046,Z1046⟩,⟨(R u102 Z1961 102),(R (R Z5669 u56 56) u120 120),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2620,(R Z6769 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u102 Z291 102),Z3858,(R Z7595 u28 28),(R u102 Z291 102)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R Z5162 u56 56) u84 84) u120 120),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),(R (R Z5850 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z2790 62),Z6865,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u76 Z529 76),Z4215,(R Z7754 u28 28),(R u76 Z529 76)⟩,⟨(R u1 Z1672 1),(R (R Z5304 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u76 Z2275 76),Z6232,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3105,Z7011,Z3105,Z3105⟩⟩,⟨⟨(R Z780 u12 12),Z4668,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1824,(R Z5543 u93 93),Z1824,Z1824⟩,⟨Z2431,(R Z6548 u28 28),Z2431,Z2431⟩,⟨Z3412,Z7181,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R (R Z7455 u31 31) u80 80),(R u1 Z40 1)⟩,⟨Z1100,Z5030,Z1100,Z1100⟩,⟨(R u7 Z1986 7),(R (R Z5702 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2662,(R Z6791 u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z322 71),Z3880,Z7630,(R u71 Z322 71)⟩,⟨Z1388,(R Z5208 u93 93),Z1388,Z1388⟩,⟨(R (R Z2187 u74 74) u122 122),Z5988,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),(R Z6890 u74 74),(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z612,(R Z4391 u93 93),(R Z7777 u31 31),Z612⟩,⟨Z1732,Z5439,Z1732,Z1732⟩,⟨Z2306,(R Z6308 u80 80),Z2306,Z2306⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7063 u74 74),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4906 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1844,(R Z5568 u93 93),Z1844,Z1844⟩,⟨Z2472,Z6636,Z2472,Z2472⟩,⟨Z3456,Z7241,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R Z7484 u80 80),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5065 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5777,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2695,Z6818,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z343 7),Z4071,(R Z7694 u28 28),(R u7 Z343 7)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5231 u93 93),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2223,Z6060,Z2223,Z2223⟩,⟨(R u121 Z2958 121),(R Z6933 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z656,Z4496,Z7813,Z656⟩,⟨(R u102 Z1755 102),Z5473,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2347,Z6392,Z2347,Z2347⟩,⟨Z3318,(R Z7100 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4934 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1860,Z5608,Z1860,Z1860⟩,⟨Z2507,Z6720,Z2507,Z2507⟩,⟨Z3512,Z7276,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3595,Z7377,(R u1 Z12 1)⟩,⟨Z980,(R Z4977 u93 93),Z980,Z980⟩,⟨(R u102 Z1905 102),Z5636,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2590,(R Z6747 u74 74),Z2590,Z2590⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3808,(R Z7568 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5125 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),Z5824,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2748,(R Z6850 u31 31),Z2748,Z2748⟩⟩,⟨⟨Z458,(R Z4154 u84 84),(R Z7741 u28 28),Z458⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5279,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2253,Z6180,Z2253,Z2253⟩,⟨(R u121 Z3047 121),(R Z6973 u31 31),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4632,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1805,(R Z5512 u93 93),Z1805,Z1805⟩,⟨Z2402,Z6492,Z2402,Z2402⟩,⟨Z3359,(R Z7154 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7432 u80 80),(R u65 Z28 65)⟩,⟨(R Z1072 u87 87),Z5000,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u102 Z1966 102),(R (R Z5677 u56 56) u120 120),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2637,Z6777,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z302 7),Z3862,(R Z7604 u31 31),(R u7 Z302 7)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5167 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2145,(R (R Z5860 u56 56) u120 120),Z2145,Z2145⟩,⟨(R u126 Z2807 126),Z6869,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4243 u56 56) u120 120),(R Z7760 u28 28),(R u76 Z582 76)⟩,⟨(R u65 Z1695 65),(R Z5418 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2279,Z6248,Z2279,Z2279⟩,⟨Z3117,Z7020,Z3117,Z3117⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4684 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1828,(R Z5551 u93 93),Z1828,Z1828⟩,⟨Z2440,(R Z6568 u28 28),Z2440,Z2440⟩,⟨Z3420,(R Z7195 u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R (R Z7459 u31 31) u80 80),(R u1 Z44 1)⟩,⟨Z1105,Z5034,Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5756,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2666,Z6799,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z329 71),Z3885,(R Z7645 u28 28),(R u71 Z329 71)⟩,⟨Z1393,Z5214,Z1393,Z1393⟩,⟨Z2194,Z6004,Z2194,Z2194⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z6895 u74 74),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z621,(R (R (R Z4411 u56 56) u93 93) u120 120),(R Z7787 u31 31),Z621⟩,⟨(R u102 Z1739 102),Z5445,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2318 u61 61),(R Z6324 u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3201 126),(R (R (R Z7073 u31 31) u74 74) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z868,(R Z4915 u84 84),Z868,Z868⟩,⟨Z1848,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1848,Z1848⟩,⟨Z2481,Z6656,Z2481,Z2481⟩,⟨Z3472,(R Z7252 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,Z7496,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5095 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2048,Z5789,Z2048,Z2048⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6829 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4091,Z7709,(R u71 Z364 71)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5237,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2232,Z6076,Z2232,Z2232⟩,⟨(R u121 Z2962 121),(R Z6939 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z665,(R (R Z4578 u56 56) u120 120),Z7828,Z665⟩,⟨Z1762,Z5479,Z1762,Z1762⟩,⟨(R u62 Z2358 62),(R Z6416 u31 31),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3322,(R Z7120 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z926,Z4954,Z926,Z926⟩,⟨Z1864,Z5612,Z1864,Z1864⟩,⟨(R u121 Z2535 121),Z6726,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3528,Z7288,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R Z7400 u80 80),(R u1 Z16 1)⟩,⟨Z989,Z4983,Z989,Z989⟩,⟨(R u102 Z1952 102),(R (R Z5644 u56 56) u120 120),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2602,Z6753,Z2602,Z2602⟩⟩,⟨⟨Z247,Z3824,Z7584,Z247⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5148 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2099 57),(R (R Z5832 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2766,Z6856,Z2766,Z2766⟩⟩,⟨⟨Z493,(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7745 u28 28),Z493⟩,⟨Z1650,Z5288,Z1650,Z1650⟩,⟨(R Z2264 u12 12),(R Z6196 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z3060 121),Z6989,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4638 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1816,(R Z5517 u93 93),Z1816,Z1816⟩,⟨(R u63 Z2407 63),Z6508,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3376,(R Z7160 u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R Z7439 u80 80),(R u65 Z32 65)⟩,⟨Z1076,Z5015,Z1076,Z1076⟩,⟨(R u102 Z1972 102),Z5685,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2645,(R (R Z6783 u28 28) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z312 7),Z3868,Z7610,(R u7 Z312 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5173 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2157,(R Z5918 u31 31),Z2157,Z2157⟩,⟨Z2825,Z6875,Z2825,Z2825⟩⟩,⟨⟨(R (R u76 (R Z595 u74 74) 76) u80 80),Z4339,(R Z7764 u28 28),(R (R u76 (R Z595 u74 74) 76) u80 80)⟩,⟨(R u65 Z1703 65),(R Z5425 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u76 Z2283 76),Z6264,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R Z3121 u122 122),Z7033,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4700 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1832,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1832,Z1832⟩,⟨(R Z2451 u127 127),(R Z6580 u31 31),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3427,Z7216,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,(R Z7465 u80 80),(R u65 Z65 65)⟩,⟨Z1118,(R (R Z5039 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u71 Z2007 71),Z5762,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2674,(R Z6808 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z335 7),(R Z3903 u84 84),Z7667,(R u7 Z335 7)⟩,⟨(R u76 Z1426 76),(R (R Z5219 u56 56) u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2210,(R Z6032 u74 74),Z2210,Z2210⟩,⟨(R u57 Z2945 57),(R Z6908 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4439,(R Z7794 u31 31),(R Z646 u93 93)⟩,⟨(R u102 Z1744 102),Z5452,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2332,(R Z6344 u80 80),Z2332,Z2332⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7082 u74 74),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z888 u26 26),Z4922,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1852,(R Z5582 u93 93),Z1852,Z1852⟩,⟨Z2488,Z6680,Z2488,Z2488⟩,⟨Z3491,Z7265,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3775,Z7514,(R Z163 u12 12)⟩,⟨Z1193,(R Z5100 u84 84),Z1193,Z1193⟩,⟨(R Z2055 u56 56),Z5796,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6833,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4110 u56 56) u120 120),Z7716,(R Z386 u80 80)⟩,⟨(R u62 Z1515 62),Z5241,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2237,(R Z6104 u74 74),Z2237,Z2237⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6945 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),Z4594,Z7835,(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z1770,Z5488,Z1770,Z1770⟩,⟨(R Z2370 u38 38),Z6432,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3326,(R (R Z7130 u28 28) u74 74),Z3326,Z3326⟩⟩,⟨⟨Z941,Z4959,Z941,Z941⟩,⟨Z1869,Z5618,Z1869,Z1869⟩,⟨(R u121 Z2544 121),(R (R Z6733 u74 74) u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,(R Z7300 u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z7412 u80 80),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4988 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u102 Z1956 102),Z5663,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2611 u122 122),Z6760,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z287,Z3835,(R Z7591 u28 28),Z287⟩,⟨(R u90 Z1316 90),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2119 121),Z5841,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2771,Z6860,Z2771,Z2771⟩⟩,⟨⟨(R Z518 u12 12),Z4195,(R Z7750 u28 28),(R Z518 u12 12)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5296,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2271,Z6212,Z2271,Z2271⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7002 u31 31),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z772,Z4656,Z772,Z772⟩,⟨Z1820,(R Z5525 u93 93),Z1820,Z1820⟩,⟨(R u63 Z2417 63),Z6528,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3385,(R Z7167 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R (R Z7450 u28 28) u80 80),(R u1 Z36 1)⟩,⟨Z1082,Z5022,Z1082,Z1082⟩,⟨(R u102 Z1976 102),Z5693,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2656,(R Z6787 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z3876,Z7616,(R u7 Z317 7)⟩,⟨Z1375,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1375,Z1375⟩,⟨Z2173,Z5968,Z2173,Z2173⟩,⟨(R u63 Z2840 63),Z6879,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z603,Z4348,(R Z7768 u28 28),Z603⟩,⟨Z1720,Z5433,Z1720,Z1720⟩,⟨(R u76 Z2287 76),Z6292,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 Z3188 62),(R Z7049 u74 74),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z845 65),Z4716,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1836,(R Z5562 u93 93),Z1836,Z1836⟩,⟨Z2458,(R Z6596 u31 31),Z2458,Z2458⟩,⟨Z3443,Z7222,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z7472 u80 80),Z88⟩,⟨(R Z1126 u94 94),Z5047,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2016 71),Z5770,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2682,Z6812,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z3963 u56 56) u120 120),(R (R Z7688 u28 28) u31 31),(R u7 Z339 7)⟩,⟨(R u90 Z1433 90),(R Z5226 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2217,Z6048,Z2217,Z2217⟩,⟨(R u121 Z2954 121),(R Z6922 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4459 u56 56) u120 120),Z7800,(R Z651 u93 93)⟩,⟨(R u102 Z1751 102),Z5467,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2342,Z6360,Z2342,Z2342⟩,⟨(R u126 Z3303 126),(R Z7092 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u90 Z907 90),Z4929,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1856,Z5591,Z1856,Z1856⟩,⟨(R Z2503 u80 80),Z6715,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3503,Z7270,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3782,(R Z7529 u28 28),(R u76 Z182 76)⟩,⟨Z1222,(R (R Z5109 u84 84) u93 93),Z1222,Z1222⟩,⟨(R u102 Z2067 102),Z5805,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2726,(R Z6841 u28 28),Z2726,Z2726⟩⟩,⟨⟨(R u1 Z398 1),Z4116,(R (R Z7733 u28 28) u31 31),(R u1 Z398 1)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5249,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2241,(R Z6128 u74 74),Z2241,Z2241⟩,⟨(R u57 Z3021 57),Z6954,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z705,Z4607,Z7849,Z705⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨(R u126 Z2384 126),Z6452,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3337,(R (R Z7141 u31 31) u74 74),Z3337,Z3337⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z4967 u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z1894 u38 38),Z5625,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2551 121),(R (R Z6739 u31 31) u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3572,Z7346,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R Z7368 u31 31),(R u1 Z6 1)⟩,⟨Z974,(R Z4973 u93 93),Z974,Z974⟩,⟨(R u102 Z1900 102),Z5632,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2584,(R Z6744 u74 74),Z2584,Z2584⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,Z7549,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5119 u84 84),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2083,Z5819,Z2083,Z2083⟩,⟨(R Z2741 u61 61),(R Z6846 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4144 u84 84),(R (R Z7738 u28 28) u31 31),(R u65 Z431 65)⟩,⟨Z1620,Z5270,Z1620,Z1620⟩,⟨Z2247,(R Z6168 u74 74),Z2247,Z2247⟩,⟨(R u57 Z3032 57),Z6966,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4622,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1796,(R (R Z5506 u56 56) u120 120),Z1796,Z1796⟩,⟨(R u126 Z2393 126),Z6472,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,(R Z7150 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R Z7421 u80 80),(R u65 Z25 65)⟩,⟨Z1049,Z4996,Z1049,Z1049⟩,⟨(R u102 Z1962 102),Z5670,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2623,Z6771,Z2623,Z2623⟩⟩,⟨⟨(R u102 Z292 102),Z3859,(R Z7596 u28 28),(R u102 Z292 102)⟩,⟨Z1341,(R Z5163 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2128 121),(R (R Z5854 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6866,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨Z545,Z4223,(R Z7756 u28 28),Z545⟩,⟨(R u65 Z1689 65),(R (R Z5307 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2276,(R Z6236 u80 80),Z2276,Z2276⟩,⟨Z3114,Z7017,Z3114,Z3114⟩⟩,⟨⟨(R Z783 u12 12),Z4676,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1825,(R Z5544 u93 93),Z1825,Z1825⟩,⟨Z2432,(R Z6552 u28 28),Z2432,Z2432⟩,⟨Z3413,Z7183,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R (R Z7456 u31 31) u80 80),(R u1 Z41 1)⟩,⟨Z1101,Z5031,Z1101,Z1101⟩,⟨(R u7 Z1987 7),(R (R Z5705 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2663,(R Z6792 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z324 71),Z3881,Z7631,(R u71 Z324 71)⟩,⟨Z1389,Z5209,Z1389,Z1389⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z5992 u28 28),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R (R Z2874 u87 87) u120 120),(R (R Z6891 u28 28) u74 74),(R (R Z2874 u87 87) u120 120),(R (R Z2874 u87 87) u120 120)⟩⟩,⟨⟨Z615,(R Z4399 u93 93),(R Z7778 u31 31),Z615⟩,⟨(R Z1734 u38 38),(R (R Z5440 u56 56) u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2308,(R (R Z6312 u28 28) u80 80),Z2308,Z2308⟩,⟨(R u126 Z3195 126),(R Z7064 u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4911 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1845,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1845,Z1845⟩,⟨(R Z2475 u64 64),Z6640,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3469,Z7243,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,(R Z7486 u80 80),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),(R (R Z5780 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2700,(R Z6820 u31 31),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z344 7),Z4082,(R Z7695 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z5232 u56 56) u93 93) u120 120),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2224,(R Z6064 u28 28),Z2224,Z2224⟩,⟨(R u121 Z2959 121),(R Z6935 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z657,(R (R Z4502 u56 56) u120 120),Z7823,Z657⟩,⟨(R u102 Z1756 102),Z5474,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2348,Z6404,Z2348,Z2348⟩,⟨Z3319,(R Z7102 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z917,Z4935,Z917,Z917⟩,⟨Z1861,Z5609,Z1861,Z1861⟩,⟨(R u57 Z2509 57),Z6723,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z7278,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,Z7378,(R u1 Z13 1)⟩,⟨Z982,Z4979,Z982,Z982⟩,⟨Z1914,Z5638,Z1914,Z1914⟩,⟨Z2596,(R Z6749 u80 80),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3809,(R Z7578 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1250 57),(R Z5133 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2093 57),(R (R Z5825 u56 56) u120 120),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2755,(R Z6851 u31 31),Z2755,Z2755⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4162 u84 84),(R Z7742 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5282 u56 56) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2254,Z6184,Z2254,Z2254⟩,⟨(R u121 Z3048 121),(R Z6983 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4633,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1813,(R Z5513 u93 93),Z1813,Z1813⟩,⟨Z2403,(R Z6496 u28 28),Z2403,Z2403⟩,⟨Z3372,(R Z7155 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R (R Z7434 u28 28) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z1073 u87 87) u93 93),Z5012,(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u102 Z1968 102),Z5678,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2640,(R Z6779 u80 80),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z305 7),Z3863,Z7605,(R u7 Z305 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5168 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2147,(R (R Z5863 u56 56) u120 120),Z2147,Z2147⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6871,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4315 u93 93),(R Z7761 u28 28),(R u76 Z592 76)⟩,⟨(R u65 Z1698 65),(R Z5419 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2280,Z6252,Z2280,Z2280⟩,⟨(R Z3118 u122 122),Z7028,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z819 1),Z4688,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1829,(R Z5552 u93 93),Z1829,Z1829⟩,⟨(R Z2448 u127 127),(R Z6572 u31 31),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3422,(R Z7197 u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R (R Z7460 u31 31) u80 80),(R u1 Z45 1)⟩,⟨Z1108,Z5036,Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z5758 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2668,Z6800,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z331 71),Z3886,(R Z7650 u28 28),(R u71 Z331 71)⟩,⟨(R u90 Z1421 90),Z5215,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2196,Z6008,Z2196,Z2196⟩,⟨(R u57 Z2939 57),(R Z6896 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z629,(R Z4416 u93 93),(R Z7788 u31 31),Z629⟩,⟨Z1740,Z5446,Z1740,Z1740⟩,⟨(R Z2319 u61 61),(R Z6328 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3202 126),(R (R Z7077 u74 74) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z877,(R Z4917 u84 84),Z877,Z877⟩,⟨Z1849,(R Z5577 u93 93),Z1849,Z1849⟩,⟨Z2482,Z6660,Z2482,Z2482⟩,⟨Z3475,(R Z7254 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R Z7503 u31 31),Z141⟩,⟨Z1182,(R Z5096 u84 84),Z1182,Z1182⟩,⟨(R Z2052 u38 38),Z5790,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6830 u31 31),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4092,Z7713,(R u71 Z366 71)⟩,⟨(R u62 Z1504 62),Z5238,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2233,Z6080,Z2233,Z2233⟩,⟨(R u121 Z2963 121),(R Z6941 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z676,(R (R Z4579 u56 56) u120 120),Z7830,Z676⟩,⟨Z1765,Z5481,Z1765,Z1765⟩,⟨(R u62 Z2360 62),Z6420,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3323,(R Z7121 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z928,Z4956,Z928,Z928⟩,⟨Z1865,(R (R Z5614 u56 56) u120 120),Z1865,Z1865⟩,⟨(R u121 Z2538 121),Z6728,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,(R Z7293 u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,(R (R Z7402 u31 31) u80 80),(R u1 Z17 1)⟩,⟨(R Z992 u28 28),Z4984,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u102 Z1953 102),(R (R Z5647 u56 56) u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2607 u122 122),Z6756,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z268,Z3825,(R (R Z7588 u28 28) u31 31),Z268⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5149 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2112 121),Z5833,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2767,Z6857,Z2767,Z2767⟩⟩,⟨⟨Z509,(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7746 u28 28),Z509⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5289 u56 56) u120 120),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2268 u12 12),(R Z6200 u31 31),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3069 u127 127),Z6990,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4639 u56 56) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1817,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1817,Z1817⟩,⟨(R u63 Z2409 63),Z6512,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3380,(R Z7163 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,(R Z7442 u80 80),(R u65 Z33 65)⟩,⟨Z1077,Z5017,Z1077,Z1077⟩,⟨(R u102 Z1973 102),Z5687,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2646,(R (R Z6784 u31 31) u80 80),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z314 7),Z3873,Z7613,(R u7 Z314 7)⟩,⟨Z1368,(R Z5174 u84 84),Z1368,Z1368⟩,⟨Z2159,Z5956,Z2159,Z2159⟩,⟨(R u63 Z2836 63),Z6876,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4343,(R Z7765 u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨Z1706,(R Z5427 u93 93),Z1706,Z1706⟩,⟨(R u76 Z2284 76),Z6268,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3123 u122 122),(R Z7045 u74 74),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u1 Z827 1),Z4704,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1833,(R Z5557 u93 93),Z1833,Z1833⟩,⟨(R Z2452 u127 127),(R Z6584 u31 31),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3428,(R Z7217 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3727,(R Z7466 u80 80),(R u65 Z67 65)⟩,⟨Z1121,Z5040,Z1121,Z1121⟩,⟨(R u71 Z2010 71),(R (R Z5765 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2675,(R Z6809 u31 31),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z336 7),Z3923,Z7673,(R u7 Z336 7)⟩,⟨Z1427,Z5220,Z1427,Z1427⟩,⟨Z2212,Z6036,Z2212,Z2212⟩,⟨(R u57 Z2946 57),Z6909,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z647,Z4443,(R Z7796 u31 31),Z647⟩,⟨Z1746,Z5464,Z1746,Z1746⟩,⟨Z2334,(R Z6348 u80 80),Z2334,Z2334⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z7084 u74 74),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z895 90),Z4925,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1853,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1853,Z1853⟩,⟨Z2491,Z6688,Z2491,Z2491⟩,⟨Z3498,Z7266,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3776,Z7515,Z164⟩,⟨Z1203,(R (R Z5105 u84 84) u93 93),Z1203,Z1203⟩,⟨(R u102 Z2057 102),(R (R Z5799 u56 56) u120 120),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2719,Z6834,Z2719,Z2719⟩⟩,⟨⟨Z387,(R (R Z4111 u56 56) u120 120),Z7718,Z387⟩,⟨(R u62 Z1516 62),Z5243,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2238,(R Z6108 u74 74),Z2238,Z2238⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6946,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4595,Z7844,(R (R Z702 u80 80) u94 94)⟩,⟨Z1771,Z5489,Z1771,Z1771⟩,⟨(R u126 Z2377 126),Z6436,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3327,(R (R Z7132 u28 28) u74 74),Z3327,Z3327⟩⟩,⟨⟨Z942,Z4960,Z942,Z942⟩,⟨Z1870,Z5619,Z1870,Z1870⟩,⟨(R u121 Z2547 121),(R Z6735 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,(R Z7303 u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R (R Z7413 u28 28) u80 80),(R u65 Z21 65)⟩,⟨Z1032,Z4989,Z1032,Z1032⟩,⟨(R u102 Z1957 102),Z5664,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2612 u122 122),Z6762,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u102 Z288 102),Z3837,(R Z7592 u28 28),(R u102 Z288 102)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5157 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2121 121),(R (R Z5844 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2772,Z6861,Z2772,Z2772⟩⟩,⟨⟨Z519,(R Z4199 u93 93),(R Z7751 u28 28),Z519⟩,⟨Z1659,Z5298,Z1659,Z1659⟩,⟨(R u76 Z2272 76),Z6216,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7006 u31 31),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z774,(R (R Z4662 u56 56) u120 120),Z774,Z774⟩,⟨Z1821,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1821,Z1821⟩,⟨Z2423,Z6532,Z2423,Z2423⟩,⟨Z3386,(R Z7168 u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R (R Z7451 u28 28) u80 80),(R u1 Z37 1)⟩,⟨Z1088,Z5023,Z1088,Z1088⟩,⟨Z1977,(R (R Z5695 u56 56) u120 120),Z1977,Z1977⟩,⟨Z2658,(R Z6788 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),Z3877,Z7618,(R u71 Z318 71)⟩,⟨Z1378,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1378,Z1378⟩,⟨(R Z2183 u122 122),(R Z5972 u80 80),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2848 u56 56),Z6881,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z605,(R (R Z4358 u56 56) u120 120),(R Z7769 u31 31),Z605⟩,⟨Z1726,Z5435,Z1726,Z1726⟩,⟨(R u76 Z2288 76),(R Z6296 u80 80),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 Z3191 62),(R Z7050 u74 74),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4722 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1837,Z1837⟩,⟨Z2459,(R Z6600 u31 31),Z2459,Z2459⟩,⟨Z3445,Z7232,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R Z7474 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5048 u56 56) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2018 71),(R (R Z5771 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2686,Z6813,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z340 7),Z3967,(R Z7690 u28 28),(R u7 Z340 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5227 u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2220,Z6049,Z2220,Z2220⟩,⟨(R u121 Z2955 121),(R Z6923 u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z652,Z4461,Z7801,Z652⟩,⟨Z1752,Z5468,Z1752,Z1752⟩,⟨Z2344,(R Z6364 u28 28),Z2344,Z2344⟩,⟨(R u126 Z3306 126),(R Z7096 u74 74),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u90 Z908 90),Z4930,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1857,Z5592,Z1857,Z1857⟩,⟨(R Z2504 u80 80),(R Z6716 u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3505,Z7273,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3783,(R Z7532 u31 31),(R u76 Z185 76)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5110 u84 84) u93 93),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u102 Z2069 102),(R (R Z5808 u56 56) u120 120),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2729,(R Z6842 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u1 Z405 1),(R Z4122 u84 84),(R (R Z7734 u28 28) u31 31),(R u1 Z405 1)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5251,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2242,(R (R Z6136 u31 31) u74 74),Z2242,Z2242⟩,⟨(R u57 Z3022 57),(R Z6961 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4610 u56 56) u120 120),Z7852,(R u7 Z707 7)⟩,⟨Z1790,Z5495,Z1790,Z1790⟩,⟨(R u126 Z2386 126),(R Z6456 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3339,(R (R Z7143 u31 31) u74 74),Z3339,Z3339⟩⟩,⟨⟨(R Z967 u84 84),(R Z4969 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1895 u38 38),Z5626,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2560,(R Z6740 u74 74),Z2560,Z2560⟩,⟨Z3574,(R (R Z7353 u28 28) u31 31),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36606 ok36606)
