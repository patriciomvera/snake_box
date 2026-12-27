import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s40122 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16644136984) (lf 155653) (lf 155653)) (node (lf 123705863938193) (lf 8855419042361449857082) (lf 123705863938193) (lf 123705863938193)) (node (lf 869299194305118384) (lf 138001058578458) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1071983720075411622) (lf 7453205263087864905748) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 614411) (lf 136354072715354) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 136354744303688) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 138000118448170) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762365821102) (lf 828755800930730020) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1204243) (lf 8043618171436002656284) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 8634085152666482901082) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 14899019870) (lf 5302214727) (lf 5302214727)) (node (lf 3227907) (lf 111063023091786) (lf 3227907) (lf 3227907))) (node (node (lf 120409073868947) (lf 116561924227148) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 1130522262853320712) (lf 1531963) (lf 1531963)) (node (lf 1126021967331868826) (lf 8191246156226359771144) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3227975))) (node (node (node (lf 1335431) (lf 123157383012448) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 8043681241621995257920) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 96767761055776) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962027) (lf 7969732112650693017622) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112710479093893) (lf 136355549110384) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913990596238000266) (lf 1117015866581188684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119310502109321) (lf 138000521297968) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175169712) (lf 1071957877524906022) (lf 16175169712) (lf 16175169712))) (node (node (lf 99516339626131) (lf 8634112140179386712092) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766673) (lf 1144039664711090272) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 6493929528659879837704) (lf 53331750395977) (lf 53331750395977)) (node (lf 3244303) (lf 999903577860980798) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 128654940913750) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107381) (lf 138001058463756) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612367) (lf 7969669056758351577100) (lf 140202699612367) (lf 140202699612367)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 136351925231674) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 8634058116775067467840) (lf 15369412773) (lf 15369412773)) (node (lf 125907571875973) (lf 1130494776941264932) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906480301) (lf 7305631313796454940698) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187979) (lf 1144016568389681176) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 1144034166347645018) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813212455107) (lf 138001460822078) (lf 113813212455107) (lf 113813212455107)) (node (lf 2089207) (lf 855777394668585002) (lf 2089207) (lf 2089207))) (node (node (lf 10256777031044682629126) (lf 1116998272247398444) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824083) (lf 9372026982006338224234) (lf 12550824083) (lf 12550824083)) (node (lf 119311307415701) (lf 6493992579054663139336) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178785) (lf 108858631127110) (lf 3178785) (lf 3178785))) (node (node (lf 4228112411) (lf 136354878357606) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608856825886) (lf 1130496974890811412) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101313240) (lf 7305676342096147333132) (lf 15101313240) (lf 15101313240)) (lf 3441003))) (node (node (node (lf 1122439) (lf 981896878281670732) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 1117004871196311624) (lf 11879637157) (lf 11879637157)) (node (lf 98531217821735768226848774) (lf 1130507971215212582) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140203907735787) (lf 792721500716531744) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1140957193) (lf 1008926169741606936) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 1008926169741606998) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921925) (lf 130855172161606) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438225983) (lf 891809490222497840) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50029859659795) (lf 1117024660526858284) (lf 50029859659795) (lf 50029859659795)) (node (lf 855785096216887446) (lf 16846274670) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136903762026697) (lf 891813890416492552) (lf 136903762026697) (lf 136903762026697)) (node (lf 3244337) (lf 8781650096957661364312) (lf 3244337) (lf 3244337))) (node (node (lf 1318945) (lf 8486403096093294919738) (lf 1318945) (lf 1318945)) (node (lf 140200551866527) (lf 1130500273559961622) (lf 140200551866527) (lf 140200551866527)) (node (lf 129757741859012) (lf 891789699013197836) (lf 129757741859012) (lf 129757741859012)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 837764098019508268) (lf 286731) (lf 286731)) (node (lf 1008894837821505680) (lf 1053967669613379642) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 869298094524989600) (lf 111061009776666) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 62129454243913) (lf 891813891221798932) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1663115) (lf 136354475335776) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 8855491107652069310536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 138000118644778) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856913489) (lf 8781442902787499622436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 8486367050803601473564) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 1035953273251348570) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731143) (lf 15972810856) (lf 7449731143) (lf 7449731143)) (node (lf 3350935) (lf 122058139484240) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 1080976072835465292) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105016045559963) (lf 1130534357481406472) (lf 105016045559963) (lf 105016045559963)) (node (lf 1826911) (lf 999873890375827464) (lf 1826911) (lf 1826911)) (lf 3195211))) (node (node (node (lf 1597579) (lf 16644472971) (lf 1597579) (lf 1597579)) (node (lf 8338730055520019054755) (lf 954875284074102848) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1459208065542299714) (lf 1130507970812559392) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 9224444023324234301610) (lf 999900282413105174) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7526974222789667537028) (lf 1035913683047514136) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 1117024662674341964) (lf 26941055131661) (lf 26941055131661)) (node (lf 972888033719779464) (lf 138002266783818) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023603) (lf 8781559997477323096102) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670533) (lf 9371999917527620468764) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174817457) (lf 1080990369707851878) (lf 16174817457) (lf 16174817457)) (node (lf 101553310987325458780586000) (lf 675614716265152520) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195157) (lf 8191246189211708604484) (lf 3195157) (lf 3195157))) (node (node (lf 103914654638221) (lf 1008926175378800730) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559213) (lf 1130514566540247052) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621479582) (lf 7010456379322219577356) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 136352327852096) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 1026943873228472384) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 1130507971080994852) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574827) (lf 8781415875692177211418) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695889) (lf 116561923375128) (lf 1695889) (lf 1695889)) (node (lf 8707655931444491223180) (lf 128658163007594) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129206375243971) (lf 1130514570298343492) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712122552) (lf 8781541985277836836906) (lf 16712122552) (lf 16712122552))) (node (node (lf 13745439023113) (lf 136350985273388) (lf 13745439023113) (lf 13745439023113)) (node (lf 103915996881045) (lf 16845471756) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112082825364) (lf 8781397851398063046664) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162407) (lf 999907975907491910) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 136355549446256) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405487) (lf 1130511268542185492) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504023779) (lf 7969786150348663422988) (lf 15504023779) (lf 15504023779)) (lf 3162479))) (node (node (node (lf 1122313) (lf 16644735115) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 1080980472224153672) (lf 11879637129) (lf 11879637129)) (node (lf 927851487757353094) (lf 137999850012710) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 132507192058063) (lf 891813892027105312) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731785) (lf 1035951066443415576) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 1144034160575987798) (lf 11879702695) (lf 11879702695)) (node (lf 1495239061920055308) (lf 122059347443786) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1720444884026638398) (lf 8781650074967428808752) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 85232590831888008332066826) (lf 136351925567546) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107989974287171734) (lf 1130488177992351752) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136354006204616) (lf 101164197412872) (lf 136354006204616) (lf 136354006204616)) (lf 3506491)) (node (node (lf 53328528777233) (lf 8633995063081749282874) (lf 53328528777233) (lf 53328528777233)) (node (lf 1581121) (lf 1130512368188047382) (lf 1581121) (lf 1581121)) (node (lf 129757741613220) (lf 8781623033578455236620) (lf 129757741613220) (lf 129757741613220)) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053936880133685292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 8855473085556978401338) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5033746499) (lf 1130522264061280282) (lf 5033746499) (lf 5033746499)) (node (lf 199018987479114) (lf 8191210134026410508308) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 81000833945388945089052676) (lf 1053968763756265483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 9372026963314640552008) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933166948361) (lf 1130507971886301232) (lf 48933166948361) (lf 48933166948361)) (node (lf 1657386792662138960) (lf 891802891542118436) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10403111059) (lf 136353670201372) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 8855473103149164445786) (lf 11879702701) (lf 11879702701)) (node (lf 16040714443) (lf 6493884492663606050824) (lf 16040714443) (lf 16040714443)) (node (lf 3227913) (lf 118759604682840) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236557) (lf 15302557876) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 87970325725196) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451415) (lf 972852293282758664) (lf 69825364451415) (lf 69825364451415)) (lf 3457357))) (node (node (node (lf 7158066364012550996100) (lf 981886979388424199) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 8633995066380284166208) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 10738073632) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906726117) (lf 891795196571336726) (lf 15906726117) (lf 15906726117))) (node (node (lf 139271) (lf 109963242962968) (lf 139271) (lf 139271)) (node (lf 1351106279510458380) (lf 123159530176598) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 50032947060803) (lf 15973417070) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859795) (lf 7453277332776530870314) (lf 1859795) (lf 1859795))) (node (node (lf 954848892909928580) (lf 136351522848812) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482931) (lf 136355549839472) (lf 1482931) (lf 1482931)) (node (lf 14698586323) (lf 7969687068957837836296) (lf 14698586323) (lf 14698586323)) (node (lf 3293463) (lf 107759119499332) (lf 3293463) (lf 3293463))) (node (node (lf 846763051944411276) (lf 1144034164200161370) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 1130525561656688652) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 7010483400919983849484) (lf 1843297) (lf 1843297)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 116561655423048) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 8634112159970596012096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 137999715794980) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574767) (lf 891797393983979546) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302663) (lf 123159530176536) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 136354878619750) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 130855037943876) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056427) (lf 972878686393663536) (lf 2056427) (lf 2056427))) (node (node (lf 48929945346057) (lf 1053967668673855532) (lf 48929945346057) (lf 48929945346057)) (node (lf 846776247694688404) (lf 16845684774) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1540282755513507910) (lf 7453250292487068925960) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3309863) (lf 8191327257303536304202) (lf 3309863) (lf 3309863))) (node (node (lf 14966595743) (lf 8043645209526441345082) (lf 14966595743) (lf 14966595743)) (node (lf 12953575583) (lf 137998642053140) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 891813890684928012) (lf 15772475619) (lf 15772475619)) (lf 3375473))) (node (node (node (lf 9740205143287027277830) (lf 16644104278) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416491657) (lf 1008916274136924232) (lf 12416491657) (lf 12416491657)) (node (lf 1035941177349128326) (lf 96768432144426) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411994831) (lf 7969849211738563002400) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5436088337) (lf 128658162139160) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 1144037459110920278) (lf 12819226795) (lf 12819226795)) (node (lf 129756131049612) (lf 14496235600) (lf 129756131049612) (lf 129756131049612)) (node (lf 1148555360443678942) (lf 104465953521726) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 102815008792731) (lf 918844287226576968) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 1130496974085505032) (lf 16711622837) (lf 16711622837)) (node (lf 190221820584010) (lf 8191210127429340741640) (lf 190221820584010) (lf 190221820584010)) (lf 3375425)) (node (node (lf 87045020344130017658339344) (lf 981886979388653626) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926222913568) (lf 1130525562327777302) (lf 175926222913568) (lf 175926222913568)) (node (lf 57731273252903) (lf 6125012668180596998164) (lf 57731273252903) (lf 57731273252903)) (lf 9060401163)))) (node (node (node (node (lf 1335429) (lf 112162266734668) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 9371999934020294885434) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1130493677161185312) (lf 15235326147) (lf 15235326147)) (node (lf 131407546245323) (lf 6051252714582900473878) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 95118293082253) (lf 1080992560946429959) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361715875) (lf 136353670594636) (lf 129204361715875) (lf 129204361715875)) (node (lf 57729796874249) (lf 11811815472) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175186156) (lf 7453250308979743342630) (lf 16175186156) (lf 16175186156))) (node (node (lf 14161240211) (lf 1026943870812553244) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 1117024663613866074) (lf 16174686383) (lf 16174686383)) (node (lf 1071978770998051014) (lf 7305577260705321746440) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3244301) (lf 130854232637544) (lf 3244301) (lf 3244301))) (node (node (lf 1279038238836817932) (lf 16644735156) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227824150619963546) (lf 1130496974353940492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202833862875) (lf 828743704692031500) (lf 140202833862875) (lf 140202833862875)) (lf 3342673))) (node (node (node (lf 2483101701) (lf 1053944574500093959) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 136353670496320) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840344261) (lf 1130525562998865952) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177933) (lf 6125039693076896153626) (lf 16175177933) (lf 16175177933))) (node (node (lf 253959) (lf 981886979388424216) (lf 253959) (lf 253959)) (node (lf 95119232770189) (lf 1008926177526284378) (lf 95119232770189) (lf 95119232770189)) (node (lf 99739700883462732043010058) (lf 111063425695806) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114800375) (lf 972878685991010346) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 8043618180232095678508) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 1117024664419172454) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 7010483398720960593928) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 909835983359918150) (lf 3277083) (lf 3277083))) (node (node (lf 2214846487) (lf 1144037462735044704) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244511) (lf 1130488178797658132) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315872) (lf 7969714092754625363980) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3457383))) (node (node (node (lf 73735) (lf 125357748478024) (lf 73735) (lf 73735)) (node (lf 1368227) (lf 9371999937318829768768) (lf 1368227) (lf 1368227)) (node (lf 56630687899719) (lf 1130496976098770982) (lf 56630687899719) (lf 56630687899719)) (node (lf 110620845065368920025317422) (lf 1071941381092343834) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695903) (lf 119852807929880) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 1144042962440667242) (lf 7449485359) (lf 7449485359)) (node (lf 8634058124478226456714) (lf 138001997496390) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2056381) (lf 855780693203468336) (lf 2056381) (lf 2056381))) (node (node (lf 1269787) (lf 9371981911925203976236) (lf 1269787) (lf 1269787)) (node (lf 12819259559) (lf 16845946950) (lf 12819259559) (lf 12819259559)) (node (lf 48934106505241) (lf 7305703361494888349704) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375405) (lf 1071975465952673872) (lf 3375405) (lf 3375405))) (node (node (lf 12819095703) (lf 7527172404258653405242) (lf 12819095703) (lf 12819095703)) (node (lf 12819325103) (lf 1130491477466808342) (lf 12819325103) (lf 12819325103)) (node (lf 15772442787) (lf 1071957875780075532) (lf 15772442787) (lf 15772442787)) (lf 3252619))) (node (node (node (lf 1138699) (lf 1035947767908483083) (lf 1138699) (lf 1138699)) (node (lf 96768164659336) (lf 1117012567777820744) (lf 96768164659336) (lf 96768164659336)) (node (lf 57729259987013) (lf 1130511270018580522) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773452495) (lf 1071944679627030560) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456909) (lf 136355548889112) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 1144046255204073558) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 16845176912) (lf 5436465227) (lf 5436465227)) (node (lf 3162371) (lf 108863999836230) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 1035937877538422856) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526453) (lf 1130511267736879112) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066955) (lf 882780300735184904) (lf 122610245066955) (lf 122610245066955)) (lf 3547567)) (node (node (lf 106113677910173) (lf 1144016568389910586) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 1130493676758532122) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941351) (lf 6125039689778361270292) (lf 135805726941351) (lf 135805726941351)) (lf 9060401176))))) (node (node (node (node (node (lf 286725) (lf 774704907143184412) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 1117012566838296634) (lf 123708011454621) (lf 123708011454621)) (node (lf 869299194305118368) (lf 1130507970409906202) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1108012517094375590) (lf 8781415872393642328084) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155211) (lf 1144034161180262490) (lf 1155211) (lf 1155211)) (node (lf 58827026571307) (lf 8634112164368642523208) (lf 58827026571307) (lf 58827026571307)) (node (lf 57730333745223) (lf 118758665027626) (lf 57730333745223) (lf 57730333745223)) (node (lf 9372026984762097385646) (lf 7969759141945038684196) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1543675923) (lf 8633913981795782049820) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 8855446081551400173658) (lf 62125695672337) (lf 62125695672337)) (node (lf 6375989323) (lf 138003608305758) (lf 6375989323) (lf 6375989323)) (node (lf 3252619) (lf 111063023288394) (lf 3252619) (lf 3252619))) (node (node (lf 6862900449933387776138) (lf 1008918478797406284) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 1130525561388253192) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331803290) (lf 891787499989942280) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3260743))) (node (node (node (lf 1597575) (lf 126455917895782) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 8486403099391829803072) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1130500274231050272) (lf 15235375299) (lf 15235375299)) (node (lf 131407411765419) (lf 7969786155846221561878) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552835717) (lf 1144046255204073479) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 136354744336460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118760746303684) (lf 1130534360165761072) (lf 118760746303684) (lf 118760746303684)) (node (lf 2056439) (lf 7453376409769309945894) (lf 2056439) (lf 2056439))) (node (node (lf 117108525670547) (lf 8855473069064303984668) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607917) (lf 1117024664016519264) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418185) (lf 828744803935240200) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260687) (lf 1071961172301643838) (lf 3260687) (lf 3260687))) (node (node (lf 103914386186389) (lf 131953475846230) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107373) (lf 1130507969470382092) (lf 12685107373) (lf 12685107373)) (node (lf 140202699612319) (lf 6125012663782550487052) (lf 140202699612319) (lf 140202699612319)) (lf 3490139))) (node (node (node (lf 9463472261) (lf 981890277923356679) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 8855419045659984740416) (lf 15369281669) (lf 15369281669)) (node (lf 125908377247941) (lf 1130496975964553252) (lf 125908377247941) (lf 125908377247941)) (node (lf 8855504637150434525356) (lf 7453205266386399789082) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1187975) (lf 125357210992664) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 136354475966560) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 130854635290686) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023655) (lf 7453376411968333201450) (lf 2023655) (lf 2023655))) (node (node (lf 10671546515) (lf 1117002670293975084) (lf 10671546515) (lf 10671546515)) (node (lf 103915996995733) (lf 1144050660498456682) (lf 103915996995733) (lf 103915996995733)) (node (lf 118761551708356) (lf 7969732104954111623176) (lf 118761551708356) (lf 118761551708356)) (node (lf 3211553) (lf 1071965570347958342) (lf 3211553) (lf 3211553))) (node (node (lf 6375596059) (lf 1080992565509881962) (lf 6375596059) (lf 6375596059)) (node (lf 11732696719620923834398) (lf 1130500273425743892) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709958062240) (lf 7453250294686092181516) (lf 123709958062240) (lf 123709958062240)) (lf 3457387))) (node (node (node (lf 1237127) (lf 1008918476045942860) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 981901280421822536) (lf 12416508069) (lf 12416508069)) (node (lf 113812943986883) (lf 1130511269750145062) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192090831) (lf 7969786161343779700768) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214731789) (lf 125358956036120) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 125358956036182) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921869) (lf 1130534361642156102) (lf 44535388921869) (lf 44535388921869)) (node (lf 210015244632158) (lf 8781541988576371720240) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 50031738740763) (lf 9372026947921477763116) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974287270054) (lf 1130480481410842632) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 136904298930377) (lf 101164197216264) (lf 136904298930377) (lf 136904298930377)) (node (lf 3309873) (lf 1071975465952804952) (lf 3309873) (lf 3309873))) (node (node (lf 53328528793629) (lf 1117002671233499194) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325167) (lf 138001058545686) (lf 17114325167) (lf 17114325167)) (node (lf 129757741858980) (lf 909804097522712588) (lf 129757741858980) (lf 129757741858980)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 900814492802809900) (lf 286739) (lf 286739)) (node (lf 1008911880453079196) (lf 136354744188986) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1597507) (lf 1130514567479771162) (lf 1597507) (lf 1597507)) (node (lf 197919610052680) (lf 101165002522644) (lf 197919610052680) (lf 197919610052680))) (node (node (lf 1155085) (lf 136354475368544) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 1117021363870974024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 130853293113386) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856913457) (lf 972878685588357156) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 1116998271173656604) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 1053967671760863322) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449862223) (lf 138004682096744) (lf 7449862223) (lf 7449862223)) (node (lf 3482023) (lf 12348883024) (lf 3482023) (lf 3482023))) (node (node (lf 8043618172539877081226) (lf 136353133527116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399648923) (lf 1130484879725854732) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034775) (lf 74773770665992) (lf 53332690034775) (lf 53332690034775)) (lf 3244363))) (node (node (node (lf 1335443) (lf 139650057429118) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 8265060184905422045248) (lf 1351717) (lf 1351717)) (node (lf 112713432342723) (lf 1130511269347491872) (lf 112713432342723) (lf 112713432342723)) (node (lf 9224435015574619766954) (lf 101165136936982) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 7527046280383705464964) (lf 136349911056408) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 9372026965513663807564) (lf 24741897609229) (lf 24741897609229)) (node (lf 118760746303624) (lf 16845832272) (lf 118760746303624) (lf 118760746303624)) (node (lf 2056419) (lf 828759099868315690) (lf 2056419) (lf 2056419))) (node (node (lf 117110136348821) (lf 1117024659453116444) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686353) (lf 136354878750822) (lf 16174686353) (lf 16174686353)) (node (lf 101553901283135817486237712) (lf 7969669054559328321544) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162391) (lf 891820485338775620) (lf 3162391) (lf 3162391))) (node (node (lf 720662262378037388) (lf 1053962171652587610) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953559197) (lf 9395896332) (lf 12953559197) (lf 12953559197)) (node (lf 9371954918371161129118) (lf 7305604284502109274124) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 136352327884864) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 1117015865775882304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167502018) (lf 1130511269615927332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856929871) (lf 792718203792261146) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302667) (lf 136353132675096) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486540) (lf 16644866260) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 129207314784459) (lf 138001863278660) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905708208312) (lf 8191327239711350259754) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 48929945346069) (lf 1144008871808516140) (lf 48929945346069) (lf 48929945346069)) (node (lf 846777897163571364) (lf 16845553686) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118761551593620) (lf 6494019600652427411464) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211559) (lf 1071965570348154950) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 1144046258828066928) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405471) (lf 1130512368053829652) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772459235) (lf 792710507210866700) (lf 15772459235) (lf 15772459235)) (lf 3244399))) (node (node (node (lf 9739988966106397196292) (lf 119855827861590) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 136353670561864) (lf 12416508041) (lf 12416508041)) (node (lf 8486430125394151096454) (lf 1130525563401519142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203907735759) (lf 972878685319921696) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3288473609) (lf 136354475016216) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 125359358738518) (lf 12819243183) (lf 12819243183)) (node (lf 112713566560397) (lf 1130525565817438282) (lf 112713566560397) (lf 112713566560397)) (node (lf 140204310388959) (lf 1071953475720249392) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590957989897477251082) (lf 116561118920768) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1107989973884518550) (lf 1130491476527284232) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 136354476007624) (lf 1071957875511640072) (lf 136354476007624) (lf 136354476007624)) (lf 3522875)) (node (node (lf 53330676293661) (lf 1117004870256787514) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 1130514567211335702) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 999876090070286348) (lf 1892455) (lf 1892455)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 136350985707564) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 9371981919621785370682) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 1130525562596212762) (lf 13356277955) (lf 13356277955)) (node (lf 199018987479082) (lf 891794095449096212) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 81000834017446539126980612) (lf 1080990361923141643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 1144050658216755272) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259970569) (lf 1130511270421233712) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657386792662138928) (lf 891802893152731172) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013723795) (lf 136349911531548) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 9371981937213971415130) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 7305541231908302716936) (lf 14966972615) (lf 14966972615)) (node (lf 3293449) (lf 1071975470918910040) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 126458065748070) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 1130491476795719692) (lf 102816351084699) (lf 102816351084699)) (node (lf 105785658228184424664121374) (lf 999873891047030792) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178833))) (node (node (node (lf 1089541) (lf 981886982408585274) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 1117004870659440704) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 137999447359520) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906726093) (lf 82470352060438) (lf 15906726093) (lf 15906726093))) (node (node (lf 253969) (lf 12080300056) (lf 253969) (lf 253969)) (node (lf 1351106279510409228) (lf 128657088397398) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829979623499) (lf 138004682702958) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 792726998274670634) (lf 1859763) (lf 1859763))) (node (node (lf 954862087519248530) (lf 7084387488397454164012) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550840499) (lf 139654621593726) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 6051252706886319079432) (lf 14295916739) (lf 14295916739)) (node (lf 3326231) (lf 8191327254005001420868) (lf 3326231) (lf 3326231))) (node (node (lf 846764701413179532) (lf 1053965470187470944) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 7084401006900703232156) (lf 137998105378828) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690018385) (lf 7305631306099873546252) (lf 53332690018385) (lf 53332690018385)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 109960223178824) (lf 13221666949) (lf 13221666949)) (node (lf 1324114368157466630) (lf 8855473088855513284672) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8412670172895966150788) (lf 1130525563267301412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324327) (lf 891797395594592282) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433735) (lf 15302557720) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 1144040763417411686) (lf 3288719403) (lf 3288719403)) (node (lf 129207314768067) (lf 1130534361507938372) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056411) (lf 101166881767472) (lf 2056411) (lf 2056411))) (node (node (lf 18143619751945) (lf 136354744074284) (lf 18143619751945) (lf 18143619751945)) (node (lf 846777897163456660) (lf 16845717546) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1777753) (lf 7969759126551875895304) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 8781650089261079969866) (lf 3162411) (lf 3162411))) (node (node (lf 10671579287) (lf 8633941019886220738618) (lf 10671579287) (lf 10671579287)) (node (lf 17114341567) (lf 1130525562193559572) (lf 17114341567) (lf 17114341567)) (node (lf 15504007363) (lf 909828289194442764) (lf 15504007363) (lf 15504007363)) (lf 3408241))) (node (node (node (lf 13490004101) (lf 16644137046) (lf 13490004101) (lf 13490004101)) (node (lf 12416589961) (lf 136352864321608) (lf 12416589961) (lf 12416589961)) (node (lf 1646665) (lf 1130500274902138922) (lf 1646665) (lf 1646665)) (node (lf 131407411994799) (lf 8191210140623480274976) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5436219409) (lf 16644866072) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 16644866134) (lf 16040452267) (lf 16040452267)) (node (lf 1062962225558880396) (lf 138003205521488) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1148555360443678910) (lf 909834889216999492) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 120407194837147) (lf 116561655791688) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581241) (lf 1130500272620437512) (lf 1581241) (lf 1581241)) (node (lf 190221820583962) (lf 7305793433487435923464) (lf 190221820583962) (lf 190221820583962)) (lf 3473729)) (node (node (lf 87046200935750735069642768) (lf 1008908577555529786) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691421873) (lf 137998776467478) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029808136231) (lf 828747003763834900) (lf 61029808136231) (lf 61029808136231)) (lf 94567060045848)))) (node (node (node (node (lf 1597573) (lf 14228553863) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 9372026955618059157562) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1130494776672829472) (lf 13624729795) (lf 13624729795)) (node (lf 131407546245291) (lf 6493974572352735019030) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 112710479126669) (lf 136355146457194) (lf 112710479126669) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 1144030867275890764) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57730333745161) (lf 138000521101360) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507124990128) (lf 8781415882289246978086) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7748434236364146507923) (lf 8486511165991677591580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607919) (lf 9372026973210245202010) (lf 132504104607919) (lf 132504104607919)) (node (lf 44535523156041) (lf 666607517010395144) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326221) (lf 891817185193279550) (lf 3326221) (lf 3326221))) (node (node (lf 88521223397525) (lf 139652205281406) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224218816401005428890) (lf 96766418878476) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025195679) (lf 7010429357724455305228) (lf 123710025195679) (lf 123710025195679)) (lf 3424599))) (node (node (node (lf 4630585349) (lf 1053944574500093963) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 8265123235300205346880) (lf 12148121765) (lf 12148121765)) (node (lf 112713432342661) (lf 10738270240) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175177901) (lf 6272613645666841002010) (lf 16175177901) (lf 16175177901))) (node (node (lf 385055) (lf 1008908577555300376) (lf 385055) (lf 385055)) (node (lf 103915460059277) (lf 1035947775290556506) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291179273090748661770) (lf 1130514569895690302) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130791) (lf 101166479114282) (lf 16712130791) (lf 16712130791))) (node (node (lf 47830836387863) (lf 8486340038001930223660) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466531) (lf 9372026979807314968678) (lf 1466531) (lf 1466531)) (node (lf 119311307530437) (lf 7305631303900850290696) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293467) (lf 8781560015069509140550) (lf 3293467) (lf 3293467))) (node (node (lf 4228128799) (lf 16644866228) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956091) (lf 1130491477332590612) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457250336) (lf 7969732107153134878732) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178857))) (node (node (node (lf 188423) (lf 1053952273296474184) (lf 188423) (lf 188423)) (node (lf 1433767) (lf 1117024661869035584) (lf 1433767) (lf 1433767)) (node (lf 56630687883331) (lf 1130500274633703462) (lf 56630687883331) (lf 56630687883331)) (node (lf 110621361578709332567638062) (lf 7969732118148251156512) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695919) (lf 123151745466392) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 136355549708400) (lf 3154468903) (lf 3154468903)) (node (lf 8634058123378647646346) (lf 122059079008326) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941693) (lf 7305793455477668479024) (lf 1941693) (lf 1941693))) (node (node (lf 32437539397651) (lf 8855491092258906521644) (lf 32437539397651) (lf 32437539397651)) (node (lf 12819161239) (lf 16845979722) (lf 12819161239) (lf 12819161239)) (node (lf 53332287234073) (lf 792708306576998408) (lf 53332287234073) (lf 53332287234073)) (node (lf 3457325) (lf 122052770775120) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 900822185827434554) (lf 14966579351) (lf 14966579351)) (node (lf 12819325087) (lf 1130493676490096662) (lf 12819325087) (lf 12819325087)) (node (lf 8634112179769926238370) (lf 855760901994168332) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3449251))) (node (node (node (lf 106507) (lf 1053962166686400519) (lf 106507) (lf 106507)) (node (lf 101166211170440) (lf 9371927884122838220872) (lf 101166211170440) (lf 101166211170440)) (node (lf 40136939708425) (lf 1130512369530224682) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762366017742) (lf 8191327234213792120864) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10805715081) (lf 116560313417756) (lf 10805715081) (lf 10805715081)) (node (lf 8781505959783715651750) (lf 139654620758102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465223) (lf 15972810832) (lf 5436465223) (lf 5436465223)) (node (lf 3187075) (lf 999907981276201030) (lf 3187075) (lf 3187075))) (node (node (lf 102815008776339) (lf 1053952276047937608) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184565) (lf 1130512367248523272) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245066907) (lf 7453376393276635529224) (lf 122610245066907) (lf 122610245066907)) (lf 3227973)) (node (node (lf 123705863954589) (lf 8265123232001670463546) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171361) (lf 1130494776270176282) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143297191) (lf 828750302298767380) (lf 131407143297191) (lf 131407143297191)) (lf 123154362794008))))) (node (node (node (node (node (lf 548869) (lf 900805696709787676) (lf 548869) (lf 548869)) (node (lf 123708011454609) (lf 9371927876426256826426) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305052832) (lf 1130511268944838682) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1108016365720617126) (lf 828759098391920660) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1269899) (lf 1144034161448697946) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 8855473093253559795784) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964745) (lf 1130522265135022122) (lf 48933166964745) (lf 48933166964745)) (node (lf 9372022478413690945710) (lf 8781415881189735350308) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1812111379) (lf 8043645193033766928412) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 1117015867520712794) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731147) (lf 130856782774366) (lf 7449731147) (lf 7449731147)) (node (lf 3285391) (lf 1071967774337515594) (lf 3285391) (lf 3285391))) (node (node (lf 8043492070650799079562) (lf 1035940076561678412) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 172627486793770) (lf 9127657480) (lf 172627486793770) (lf 172627486793770)) (node (lf 1126020317460381850) (lf 8781541966586139164680) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293511))) (node (node (node (lf 1204363) (lf 128654941151338) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 8633977051981774651456) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 138001058627616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224444023324234498250) (lf 891813891356016662) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112711552966797) (lf 139654620864638) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 8855473095452583051340) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 138001461477438) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023651) (lf 891803991053746214) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 9371981903129110954012) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833297) (lf 1144050659827368032) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192781) (lf 7010438362724686807048) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293455) (lf 891820483728162884) (lf 3293455) (lf 3293455))) (node (node (lf 88521223348365) (lf 16644472918) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107357) (lf 1130511268005314572) (lf 12685107357) (lf 12685107357)) (node (lf 1144037465621479630) (lf 6272586616372495335436) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3539291))) (node (node (node (lf 10000343173) (lf 1053947873035026443) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 1117012567240949824) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 1130500274499485732) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 7010528444612839030810) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 136352327270424) (lf 1302673) (lf 1302673)) (node (lf 6936768500368374268044) (lf 1144037464882528352) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129206509478091) (lf 1130534361105285182) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905775325369) (lf 891806190077001770) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86871553228934) (lf 8043699245025388494892) (lf 86871553228934) (lf 86871553228934)) (node (lf 99517816152213) (lf 1144050660901109872) (lf 99517816152213) (lf 99517816152213)) (node (lf 118761551708308) (lf 6272640657369000624136) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244321) (lf 8191327255104513048646) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 136355146793066) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719070832476190) (lf 138001058529300) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101313184) (lf 7969759128750899150860) (lf 15101313184) (lf 15101313184)) (lf 3506539))) (node (node (node (lf 1368199) (lf 136353133191244) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 1008922878186094664) (lf 11208532105) (lf 11208532105)) (node (lf 127007083520195) (lf 1130512369261789222) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192090799) (lf 792721502327144480) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473613) (lf 1144034160575987736) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 1053962166686400598) (lf 7449600047) (lf 7449600047)) (node (lf 42336231399437) (lf 13556645962) (lf 42336231399437) (lf 42336231399437)) (node (lf 210015244632126) (lf 8191327243009885143088) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 50031738707987) (lf 1144050656337707052) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107989974287270038) (lf 1130484879457419272) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123159866671304) (lf 972878683709308936) (lf 123159866671304) (lf 123159866671304)) (node (lf 3391803) (lf 1071978764487688286) (lf 3391803) (lf 3391803))) (node (node (lf 35736342732825) (lf 8043699252721969889338) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114325151) (lf 1130507970141470742) (lf 17114325151) (lf 17114325151)) (node (lf 125909249589412) (lf 972854491232206860) (lf 125909249589412) (lf 125909249589412)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 981879286095626284) (lf 548883) (lf 548883)) (node (lf 8265006124671624773776) (lf 1144039662160953402) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4765294659) (lf 10335420442) (lf 4765294659) (lf 4765294659)) (node (lf 1925227) (lf 972878684514615316) (lf 1925227) (lf 1925227))) (node (node (lf 42334217805837) (lf 16644866183) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 9371999941716876279880) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120437257) (lf 1130534359763107882) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856716849) (lf 101166076461092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 1117002669220233244) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 136354744451162) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 13893198023) (lf 6051162634893771505672) (lf 13893198023) (lf 13893198023)) (node (lf 3178761) (lf 130854232637520) (lf 3178761) (lf 3178761))) (node (node (lf 1286173) (lf 119860995981402) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 1130485979237498892) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 1071931485487497224) (lf 69825498701915) (lf 69825498701915)) (lf 3293515))) (node (node (node (lf 1597587) (lf 900822189384204346) (lf 1597587) (lf 1597587)) (node (lf 1315075282931302404) (lf 1026932878112030784) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 117111478853827) (lf 1130512368859136032) (lf 117111478853827) (lf 117111478853827)) (node (lf 9224444022773874507946) (lf 7969849206241004863510) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 7527046286980976582794) (lf 837764092583575576) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 1144050658485190732) (lf 26941055082509) (lf 26941055082509)) (node (lf 118760746287240) (lf 138003608961118) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056403) (lf 7010555475006696325162) (lf 2056403) (lf 2056403))) (node (node (lf 117110136283269) (lf 9372026939125384740892) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607889) (lf 136355147186282) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298487312) (lf 675614717875765256) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227927) (lf 972885277557784644) (lf 3227927) (lf 3227927))) (node (node (lf 846764701413228692) (lf 1080983769416859738) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12685058221) (lf 137998105182220) (lf 12685058221) (lf 12685058221)) (node (lf 1144037465621381278) (lf 6125039685380314759180) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 1144019866924613643) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1053967670016032832) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 1130512369127571492) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574823) (lf 101165405372442) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433739) (lf 14227783704) (lf 1433739) (lf 1433739)) (node (lf 8707709974640019669132) (lf 1053968770869837926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410416439491) (lf 1130522266879852612) (lf 120410416439491) (lf 120410416439491)) (node (lf 16711876792) (lf 8781623050071129653290) (lf 16711876792) (lf 16711876792))) (node (node (lf 18143619768329) (lf 8486484153190006341676) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163571348) (lf 16845586458) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 52232775721031) (lf 828755799051681800) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 972888576092667978) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 139654621200510) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117051) (lf 1130514567077117972) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789635) (lf 8781442889593360089100) (lf 15369789635) (lf 15369789635)) (lf 3285391))) (node (node (node (lf 79791760533807327459983364) (lf 123154362794070) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 1144030867007455304) (lf 12416589989) (lf 12416589989)) (node (lf 1035937878814244998) (lf 137999850209318) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203907735727) (lf 999900283084193824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5435957257) (lf 1144037459110920216) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 1053965465221333078) (lf 16040468655) (lf 16040468655)) (node (lf 129756131049668) (lf 138002266128458) (lf 129756131049668) (lf 129756131049668)) (node (lf 140204310257855) (lf 891817192172601406) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 85232590957989897410068490) (lf 1053947878001426496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 1130493675550572552) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 7305766411889671651336) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 35736342700049) (lf 9371864826031473524794) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926223028272) (lf 10066984982) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616135) (lf 1071933684510949388) (lf 61029942616135) (lf 61029942616135)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 1144008872681259052) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 8855491099955487916090) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 137999044902938) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545428901930) (lf 891794097059708948) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000834017453136398098442) (lf 136354878021734) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129204227498147) (lf 981901280690257996) (lf 129204227498147) (lf 129204227498147)) (node (lf 57730333810761) (lf 1130512369932877872) (lf 57730333810761) (lf 57730333810761)) (node (lf 1657386792661942320) (lf 6494019617145101828134) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161207443) (lf 1117012564825030684) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 8855491117547673960538) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714439) (lf 7969624018563054534664) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 122058139566174) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 128657089003626) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 1130493675819008012) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105785658223678075989245982) (lf 1071931485487693832) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3211601))) (node (node (node (lf 872488965) (lf 981886982677020730) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 981901279884951616) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 118757993938976) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906726061) (lf 8191327228716233981974) (lf 15906726061) (lf 15906726061))) (node (node (lf 647185) (lf 16644472856) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 16644735062) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979639883) (lf 1130511271360757822) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 7969786166841337839658) (lf 1728691) (lf 1728691))) (node (node (lf 954862087049461892) (lf 7379535393577343860780) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170915) (lf 8855491124144743727206) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 6493974564656153624584) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 972885278631592004) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 1080987067951743072) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1130534357749841932) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 7453205258689818394636) (lf 53332689952801) (lf 53332689952801)) (lf 3539297))) (node (node (node (lf 13221798021) (lf 981894679258415176) (lf 13221798021) (lf 13221798021)) (node (lf 1324114368627269638) (lf 8855491103254022799424) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8412670172896167501956) (lf 137999715991588) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826438324303) (lf 8191327230915257237530) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695879) (lf 128657088397336) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 1080992567657365610) (lf 3288719399) (lf 3288719399)) (node (lf 8043708269824413548682) (lf 1130514570432561222) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056379) (lf 1071957878195994672) (lf 2056379) (lf 2056379))) (node (node (lf 48929945329673) (lf 8634112148975479734316) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819308711) (lf 16845766704) (lf 12819308711) (lf 12819308711)) (node (lf 53332287348809) (lf 8781415865796572561416) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195179) (lf 999917870841004112) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 8855301948771138011194) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117039) (lf 1130534358286712852) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007331) (lf 101164465651724) (lf 15504007331) (lf 15504007331)) (lf 3457393))) (node (node (node (lf 13490069641) (lf 1008926172627337306) (lf 13490069641) (lf 13490069641)) (node (lf 828759099600830600) (lf 1144024264971305032) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120453701) (lf 138001058709546) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773485263) (lf 891800692518862880) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731940489) (lf 1053968763756265496) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 1053968763756265558) (lf 12819226791) (lf 12819226791)) (node (lf 129756131000460) (lf 14898937936) (lf 129756131000460) (lf 129756131000460)) (node (lf 1148555360443547838) (lf 107764488208452) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 102814874558611) (lf 109963243077704) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711688377) (lf 138001058430984) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224209946) (lf 882780299124572168) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3506497)) (node (node (lf 87046201075363972919820304) (lf 1053944574500323386) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389105) (lf 1130534358420930582) (lf 106115691389105) (lf 106115691389105)) (node (lf 1612349146718330950) (lf 7010456383720266088468) (lf 1612349146718330950) (lf 1612349146718330950)) (lf 109960223064088)))) (node (node (node (node (lf 1138823) (lf 14228553867) (lf 1138823) (lf 1138823)) (node (lf 11476967587) (lf 1144050657277231162) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 93469226123296) (lf 14161600707) (lf 14161600707)) (node (lf 130307900137643) (lf 828750302432985110) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112711552868493) (lf 1144042956669141003) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 8265123241897275113548) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125765) (lf 1130522265537675312) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507124990128) (lf 8781442903887011250214) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1220629) (lf 1117015863359963164) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 1144050659424714842) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 666607518621007880) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162383) (lf 891817186803892286) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397517) (lf 119858847760470) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227823600260169882) (lf 1130500272888872972) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862863) (lf 7305577262904345001996) (lf 140202833862863) (lf 140202833862863)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 1053944576715079738) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 1026940574693539904) (lf 15369347237) (lf 15369347237)) (node (lf 125908377215173) (lf 137999447556128) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676941) (lf 828750302701420570) (lf 15906676941) (lf 15906676941))) (node (node (lf 647215) (lf 1053944574500093976) (lf 647215) (lf 647215)) (node (lf 130303739125901) (lf 1053962173800071258) (lf 130303739125901) (lf 130303739125901)) (node (lf 99740291233317385855918090) (lf 138001460625470) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040055) (lf 1071957877793341482) (lf 2040055) (lf 2040055))) (node (node (lf 10256524826167014998022) (lf 8633913990591875072044) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1466515) (lf 1144050660230021222) (lf 1466515) (lf 1466515)) (node (lf 119311307530389) (lf 720650712538939400) (lf 119311307530389) (lf 119311307530389)) (node (lf 3391773) (lf 972886377069412422) (lf 3391773) (lf 3391773))) (node (node (lf 6375612447) (lf 1053968768722354278) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705583) (lf 1130493676355878932) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401054597152) (lf 6494019602851450667020) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3359083))) (node (node (node (lf 319495) (lf 136352864723016) (lf 319495) (lf 319495)) (node (lf 1892519) (lf 9372026958916594040896) (lf 1892519) (lf 1892519)) (node (lf 98530627489893313900199942) (lf 12349390886) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332299202606) (lf 6494019613846566944800) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7600842271574581133446) (lf 16643702808) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228243499) (lf 1144046260975550576) (lf 4228243499) (lf 4228243499)) (node (lf 8634058124478159274122) (lf 1130525565549002822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16779149500) (lf 882802289357127728) (lf 16779149500) (lf 16779149500))) (node (node (lf 50029725442067) (lf 1117021361991925804) (lf 50029725442067) (lf 50029725442067)) (node (lf 16577454247) (lf 2056272) (lf 16577454247) (lf 16577454247)) (node (lf 123709622493385) (lf 7969786148149640167432) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178801) (lf 130849266532432) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 8043681238323460374586) (lf 14966841503) (lf 14966841503)) (node (lf 17114325179) (lf 1130494776001740822) (lf 17114325179) (lf 17114325179)) (node (lf 125909316706469) (lf 891789697402585100) (lf 125909316706469) (lf 125909316706469)) (lf 3187075))) (node (node (node (lf 221195) (lf 1053962168901124186) (lf 221195) (lf 221195)) (node (lf 101166882275464) (lf 1117015866312753224) (lf 101166882275464) (lf 101166882275464)) (node (lf 48933703852103) (lf 111062083518506) (lf 48933703852103) (lf 48933703852103)) (node (lf 9372026984762366017710) (lf 972865487422292000) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11879456905) (lf 136351522717724) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 1026943874973302874) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 138004682096720) (lf 6376005711) (lf 6376005711)) (node (lf 3195139) (lf 108864000032838) (lf 3195139) (lf 3195139))) (node (node (lf 120407194820755) (lf 1080973873812209736) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622837) (lf 1130514566271811592) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 891787498379329544) (lf 122610245001371) (lf 122610245001371)) (lf 3162439)) (node (node (lf 123708011454623) (lf 8486484160886587736122) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 1130496975293464602) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846534) (lf 7010483405318030360596) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 126452897726488))))) (node (node (node (node (node (lf 286727) (lf 136349911965724) (lf 286727) (lf 286727)) (node (lf 864779649745649808) (lf 9371954898024021098554) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 869299194036617376) (lf 1130512368456482842) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870067985174806694) (lf 882806691967041556) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 1080987064931844192) (lf 1400971) (lf 1400971)) (node (lf 58827831894059) (lf 9371981927318366765128) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259986953) (lf 1130525563669954602) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 7969786163542802956324) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 1026926278626246684) (lf 1812127763) (lf 1812127763)) (node (lf 11215908654132681342992) (lf 9371954915616207143002) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 1130534363252768862) (lf 6375989319) (lf 6375989319)) (node (lf 3318163) (lf 118759604551760) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 1053954475071193164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 172627285327898) (lf 137997836943368) (lf 172627285327898) (lf 172627285327898)) (node (lf 9224371956382669815962) (lf 972852292208951304) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342663))) (node (node (node (lf 1335435) (lf 16644472967) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 1117002671636152384) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 104464342564896) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234498218) (lf 972878684648833046) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 6346382602072256233604) (lf 125354794778648) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 1117021364139409484) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514207752328) (lf 138001998348358) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023635) (lf 891803992664358950) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626117) (lf 1117021360918183964) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953460881) (lf 1053968771943579750) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192777) (lf 7305586267904576503816) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326223) (lf 7969885260326791331908) (lf 3326223) (lf 3326223))) (node (node (lf 103914654638229) (lf 139650057355350) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559221) (lf 1130512367516958732) (lf 12953559221) (lf 12953559221)) (node (lf 1008928926708908190) (lf 828747003226963980) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277151))) (node (node (node (lf 11074084997) (lf 1053947875249963072) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 9371927879724791709760) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 138001058660388) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929895) (lf 7453250302382673575962) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433745) (lf 136352864206872) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486564) (lf 126459139752038) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 120410282221763) (lf 1130512371275055172) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712122584) (lf 891806191687614506) (lf 16712122584) (lf 16712122584))) (node (node (lf 18143619768341) (lf 136353670332460) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973625493) (lf 16845438984) (lf 101716973625493) (lf 101716973625493)) (node (lf 972894631594852500) (lf 7305658325498614562824) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178789) (lf 972886378143219782) (lf 3178789) (lf 3178789))) (node (node (lf 6375596055) (lf 1144042960293183594) (lf 6375596055) (lf 6375596055)) (node (lf 12953575611) (lf 1130507970007253012) (lf 12953575611) (lf 12953575611)) (node (lf 15101264032) (lf 8781415867995595816972) (lf 15101264032) (lf 15101264032)) (lf 3539307))) (node (node (node (lf 1630343) (lf 16644735111) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 1053958874459881544) (lf 12416589991) (lf 12416589991)) (node (lf 127007486189767) (lf 1130514568285077542) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203907735783) (lf 8781442900588476366880) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5435957261) (lf 125359358738456) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 136354072313942) (lf 11879702699) (lf 11879702699)) (node (lf 44535388872717) (lf 138002265931850) (lf 44535388872717) (lf 44535388872717)) (node (lf 210015244501054) (lf 8781623053369664536624) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 85231410240267290920763402) (lf 1053944579466543162) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107986675349635222) (lf 1130485978969063432) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136354476007636) (lf 999900281473581064) (lf 136354476007636) (lf 136354476007636)) (lf 3473723)) (node (node (lf 53328528777241) (lf 8486421110491804434490) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371810785588751483038) (lf 1130511268676403222) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1062975421309026468) (lf 8191327223218675843084) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 1035922481624170540) (lf 548899) (lf 548899)) (node (lf 1008911880453079184) (lf 8634112156672061128762) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033730115) (lf 137999044706330) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 101165002719252) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 16644866187) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 1117024662405906504) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57730333745221) (lf 138001058758704) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454063665) (lf 1071957877390688292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161191059) (lf 1117004868243521564) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333661712) (lf 8634112174264247173210) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14966972619) (lf 6272523563778688778248) (lf 14966972619) (lf 14966972619)) (node (lf 3211529) (lf 999917876880851032) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236565) (lf 123159530864736) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 1130488178260787212) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 8191327221019652587528) (lf 69825498701911) (lf 69825498701911)) (lf 3342667))) (node (node (node (lf 1597603) (lf 918836583665713159) (lf 1597603) (lf 1597603)) (node (lf 1315075282931302404) (lf 8486421113790339317824) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 125907571876035) (lf 1130514567882424352) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175177963) (lf 891795194960723990) (lf 16175177963) (lf 16175177963))) (node (node (lf 7527046286980775231620) (lf 136350984929304) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1351106279510458404) (lf 119860995244118) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1663051) (lf 16845832296) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 7305703380186586021930) (lf 2056371) (lf 2056371))) (node (node (lf 810733704834072708) (lf 116560313548844) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8855301943827497320592) (lf 1144042963514409066) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553901350691461298454544) (lf 7305604282303086018568) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3277079) (lf 999906875724660804) (lf 3277079) (lf 3277079))) (node (node (lf 846764701413228684) (lf 136354073051226) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685058205) (lf 122055186694156) (lf 12685058205) (lf 12685058205)) (node (lf 1144036915530023070) (lf 828750301761896460) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 918844284475113544) (lf 13221601413) (lf 13221601413)) (node (lf 1324083581831888902) (lf 136354744238144) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8412634141899923931268) (lf 1130514568150859812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 69826572574799) (lf 8191210137324945391642) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1695883) (lf 119860995244056) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488437388) (lf 1080990368634110054) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129206509461699) (lf 1130525565414785092) (lf 129206509461699) (lf 129206509461699)) (node (lf 2089211) (lf 1071950177185366058) (lf 2089211) (lf 2089211))) (node (node (lf 48930482233367) (lf 1117012565898772524) (lf 48930482233367) (lf 48930482233367)) (node (lf 828761849185206420) (lf 16845668388) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232641372183) (lf 7305676339897124077576) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260711) (lf 999910174259544138) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 864793388808405050) (lf 12819112095) (lf 12819112095)) (node (lf 12953575599) (lf 9932767252) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 882806691430170636) (lf 15369789603) (lf 15369789603)) (lf 3309935))) (node (node (node (lf 9740205138888510980100) (lf 123151745466379) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 981894675970048072) (lf 11879620745) (lf 11879620745)) (node (lf 1035941177416278150) (lf 1130534359494672422) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203773485287) (lf 101165808025632) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3288604689) (lf 126459138850840) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 136354475016278) (lf 11745452199) (lf 11745452199)) (node (lf 112713499443340) (lf 1130534361910591562) (lf 112713499443340) (lf 112713499443340)) (node (lf 140203773386943) (lf 972881985465417790) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 87421711769747) (lf 136352328220736) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515701) (lf 1130494775062216712) (lf 1515701) (lf 1515701)) (node (lf 52232909840411) (lf 7969849198544423469064) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 53330676293657) (lf 136353670447162) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028256) (lf 137998776270870) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616103) (lf 828744804740546580) (lf 61029942616103) (lf 61029942616103)) (lf 9059893259)))) (node (node (node (node (lf 1204357) (lf 109963243479112) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 1117021362931449914) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1130534358689366042) (lf 14161584323) (lf 14161584323)) (node (lf 131407546245347) (lf 81370840432660) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 112709673787525) (lf 1144040757645852683) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167038635) (lf 1008922878454530124) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852041) (lf 1130514568956166192) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192107185) (lf 828755801064947750) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 9371927859933582409756) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 9371999951612480929882) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 828743704423596040) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 1071978769453793374) (lf 3195149) (lf 3195149))) (node (node (lf 1279039888305635348) (lf 131955623886960) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9224227824150620029082) (lf 1130494775330652172) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025195727) (lf 6124985642184786214924) (lf 123710025195727) (lf 123710025195727)) (lf 3244369))) (node (node (node (lf 1409359877) (lf 1008908580441292858) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 1035944475413495872) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747322053) (lf 122056528871456) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175177957) (lf 1071939182069088278) (lf 16175177957) (lf 16175177957))) (node (node (lf 385035) (lf 918836583665713176) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 139652204838998) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979607107) (lf 1130512370872401982) (lf 58829979607107) (lf 58829979607107)) (node (lf 1126035161941164210) (lf 8781442906086034505770) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 954862087519248516) (lf 7527109346167288709164) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12148170899) (lf 1117021365884239974) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 828750301493461000) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 1071964470836527172) (lf 3244315) (lf 3244315))) (node (node (lf 2214846491) (lf 136354475704416) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244527) (lf 1130485979774369812) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401457315920) (lf 720652911562194956) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424615))) (node (node (node (lf 1105927) (lf 1008916276754251848) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 1117021363334103104) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 1130534359360454692) (lf 1630279) (lf 1630279)) (node (lf 69826438324271) (lf 999883786651680794) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433759) (lf 16644735000) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 136355147055210) (lf 4228259887) (lf 4228259887)) (node (lf 8634004080183119200394) (lf 13288210502) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056429) (lf 7305766433879904206896) (lf 2056429) (lf 2056429))) (node (node (lf 48930482233353) (lf 8855473077860397006892) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819308695) (lf 16845881406) (lf 12819308695) (lf 12819308695)) (node (lf 53332287348761) (lf 7231916385199915925512) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244331) (lf 118754235842640) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 9371810782835944980538) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117023) (lf 1130488178931875862) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772442819) (lf 101164465848332) (lf 15772442819) (lf 15772442819)) (lf 3482023))) (node (node (node (lf 900799099506311300) (lf 1035947770123173978) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166882275492) (lf 8265123239698251857992) (lf 101166882275492) (lf 101166882275492)) (node (lf 48933166964805) (lf 1130507971483648042) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773485231) (lf 891800694129475616) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715085) (lf 1080990361923141656) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 136355548889174) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 138003608223824) (lf 1695823) (lf 1695823)) (node (lf 1148555359906676926) (lf 107764488405060) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 120407060603027) (lf 981894682009878600) (lf 120407060603027) (lf 120407060603027)) (node (lf 2039993) (lf 1130507969201946632) (lf 2039993) (lf 2039993)) (node (lf 190221619118106) (lf 7969876220142187741192) (lf 190221619118106) (lf 190221619118106)) (lf 3522881)) (node (node (lf 87046201075363972919787536) (lf 136351924797498) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691389089) (lf 1130491477735243802) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526567) (lf 7305604288900155785236) (lf 131407143526567) (lf 131407143526567)) (lf 14228185112)))) (node (node (node (node (lf 1204359) (lf 119858848129114) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 7527172407557188288576) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 1130496975696117792) (lf 15235342531) (lf 15235342531)) (node (lf 131407411962059) (lf 7010483406417541988374) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293049477) (lf 1144042957541720170) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913991695816810634) (lf 9371927886321861476428) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 110514274869385) (lf 1130525564072607792) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175186096) (lf 855785095410728998) (lf 16175186096) (lf 16175186096))) (node (node (lf 10182728842672787832836) (lf 136354743943196) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16174686381) (lf 136354744500320) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434569) (lf 6051207670890045292552) (lf 62127843434569) (lf 62127843434569)) (node (lf 3211535) (lf 8191327250706466537534) (lf 3211535) (lf 3211535))) (node (node (lf 103914654638235) (lf 123157382692950) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559227) (lf 12349177868) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862815) (lf 7453151215494289850380) (lf 140202833862815) (lf 140202833862815)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 1080966172666970119) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 8486484164185122619456) (lf 12148056197) (lf 12148056197)) (node (lf 117111478853765) (lf 1130534359092019232) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676909) (lf 7010483408616565243930) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 1080966172666970136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 136354073313370) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385788735498) (lf 1130525565012131902) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114783975) (lf 7453340383171314171946) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517438318590189256710) (lf 8633941012189639344172) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 1117024664687607914) (lf 12550824099) (lf 12550824099)) (node (lf 117112149942421) (lf 6272631650169745866760) (lf 117112149942421) (lf 117112149942421)) (node (lf 3473693) (lf 999907975236288582) (lf 3473693) (lf 3473693))) (node (node (lf 2080595991) (lf 1080990366486626406) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705567) (lf 1130494775867523092) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025179297) (lf 828755799320117260) (lf 123710025179297) (lf 123710025179297)) (lf 3391851))) (node (node (node (lf 581639) (lf 136352864755784) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 954875284610973768) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 138001058676774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192090855) (lf 7453277327278972731424) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187857) (lf 139646433148952) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 139654621462654) (lf 7449468971) (lf 7449468971)) (node (lf 1679437) (lf 138001997692998) (lf 1679437) (lf 1679437)) (node (lf 2089087) (lf 891809488611885104) (lf 2089087) (lf 2089087))) (node (node (lf 50031738724379) (lf 9371999926323713490988) (lf 50031738724379) (lf 50031738724379)) (node (lf 16577257623) (lf 16846143582) (lf 16577257623) (lf 16577257623)) (node (lf 136904298930389) (lf 8781442887394336833544) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211569) (lf 999917871512141912) (lf 3211569) (lf 3211569))) (node (node (lf 8191210140627843104918) (lf 1026930678686089274) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866543) (lf 1130496975025029142) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307497435301) (lf 7969885229540465754124) (lf 130307497435301) (lf 130307497435301)) (lf 3219847))) (node (node (node (lf 352267) (lf 1080983766665396314) (lf 352267) (lf 352267)) (node (lf 101166882259080) (lf 9371954905720602493000) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729796874311) (lf 1130514568553513002) (lf 57729796874311) (lf 57729796874311)) (node (lf 8855513644349823500462) (lf 999887085186564128) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11879587985) (lf 7527109337371195686940) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 8486511200076538052698) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449747535) (lf 122060286967896) (lf 7449747535) (lf 7449747535)) (node (lf 3219847) (lf 1071965575314260038) (lf 3219847) (lf 3219847))) (node (node (lf 120409073901723) (lf 136352865091656) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711688377) (lf 137997836746760) (lf 16711688377) (lf 16711688377)) (node (lf 1126021967331868874) (lf 7969885227341442498568) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211591)) (node (node (lf 106113677893777) (lf 8634058113476532584506) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115288670369) (lf 1130500273828397082) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846502) (lf 7305631310497920057364) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 16644104216))))))
set_option maxRecDepth 524288 in
private def p40122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33da407c6d10d9e20544088653101d258e3298962a0bb0bd436c86d50d9e0d5420483e706b6077464782df00fe2e8415480e5195a2f8c285805b017e1c7437d875d20b9426603f82a901ca001a84bcfbb19b942563e49043202e416a849c72d0279424627f8c80a11f0404083902317f93e7e0838f9ea11b01ac000813ca0f703cc27f907a86170c2c05f50618e2e417e3ef875e8f93417c131905f05ea020c82b8b610f9206d40ee81d903aa073c1328be320c2323a845d083017d418683b90609f3f3e7c05f50898fb21cb2529c6d10d9e297452a865314a5421e2a78be2a10b1b5c34d50838e5a1f64390506196ea016c16c80eb184a3004830906d829a041c7cfc7231f3e04f23e4c2f51fe2417c041905700ca2d8436c86d50d9e0f9c06e83e908120d6c823906d054a1f2283dc0bf0d1a0c2e392830b0ec71c1c3b147c989ee1b5c36a86d30da241ec05980bb20e241cc183875d0df61f2484085130a1e1a7484181bf17de2fac346860f142a058c58a5083981e302c603868d0c1e19642f68c14a10341fc60981c717ad41fe0df81c317e141ee83d8c8ea0fb001422f507ba0ee13dc003826520e9001e16c86d30da20c1c801875d000e016c02f86fb17be2fa43a98fbb051641e63078beaa0ef01f403f8bfca0eb03cc0758b7ea0db086c02680830db21b5c35786ad0d5602ac837834d0236092c7cd84330bc1417e17a808320ae01945b086d90daa1b3c82f83e707d20d541ad8ff108120374823906d18ea2f8c6478c0105be06fc03e84f700b6400c0798caaa0e72ffc0df8be0a0e32ff40df8bdea0db323c8368c46a0df020c0d28ff6a0db0a9c63a505f8db21b5c17a808320ae0b1c5b080c5036a07740ec81d5039e416c03f82df20be31145ed8bf91832314c077850b20d640940a68c4704d62db2835c083031a063c053804b1779417e5b082f50106415c82d82df00fe073c0ec81dd036a417c6118be1193e142c834906b16e5409602d9024a0d709ac647506980b600e4074814d20cf01ac05f8ffd9ffa1c3282fcb6105ea020c82b905b039e07640ee81b5054e0d5482f906581de03cc61950638a9e050282fc2df00fe417c3ae86fb0e3a41865f18cad00b6142c05f505f85be4176184868d1955416e1aa8c74a0b31a2c64447398f9a1ce27f8c6d90daa1b3c06280f71fe1312e6258b6d08f6313282bc6d50da2088c151505587d24112829c0bf20a31c84827c7030e9a4022826c2d500ba404e80980bea0971d34127501ba0361d22824c1bf0279411e0ce902ea08b0c1c7d9824ea0871b6436b86d50da20b2c167808705e2410610e82a2a07f073c36a86d30d9e16bc2d280db04060f9a81ec4df0da61b443678fbb09d6338c6698cfd081a11d481b8d072077143c2d750398fba1df281bc4fb00be070c05f871d0e421bec38187930f0214a42c5845ca06b073c36a86cf05d640ce1fc83e6a027404c39250318daa1b3c1f380dd07d213dc0f880bf1ffa1d02817c6d50da640b604281869ff33fe40c88083176940ae35786a300c601941b350298df61c3403550278daa1b3c0e783f707cd409608380bf0e3a1c7c39086fb0dfe1c0c3a087350e5a07cc0b4858b027d408e0ea8feea0431f343a7501f827a01ac80ec72b20371f7438650199ff633f280bc6d50da24036043900ca02b036c2d74f9581123e52809c24f0e0e1d42808c7e70f7f1f843df500f8ea202fc3838724a00b1b543699004a01b0bc414f500b810a401205cc0bb0172402610c824ea00f16bc68350058222062a801c307200302fc7ffc75d1ffb1f7438e4ffb8da61b4407983070eba1bec38e80bf09f213ec7f94ff9831a063c0c88bd5176a3fde02580a69feb1b4c36885070a063fce6718fbb19dd1f563f486930e171c2c3ea4ff188120f9a4a4c59112913fbe36a86d31fdb02140c54feb8a2616ba7f4c6d50da21b3c17c868501b20f9a7f3c6d71fcb0ca43504fe3886e150a7f0c5610d8d3f7e0f385b89fbb057c0cb4fdb8d7a3f661ba86c89faf0cc41a64fd583ba0f9c06d85ac9fa31af47e84fd39f3200c27e8c37f0d951da63d187b30ed11e763f2879c9f9f080c2e34fcd8daa0e5c1cc833f05390c6e196831b01b93f2e015802d0bb53f2604d8201035d3f1e11382f305393f16178829a9f870bbc14e4fc18c7a110c2764fbf802e00b4226421f843e08747d84fbd872e3ec4043821d05e20a727ddc0890a1a106c26e4fb9874e0d2a7dbcfb71b0e11fc6bf4fb79f4e362c2418d7c9f6b0c247d9c7490fba1d721cdc6d507460e6a7d8c6d507353ebe0ed85a69f5b1b3c7d5c3a90db93ea606480d904113e9e24a847d1b053e9603384689f47018407d80769f431e0c7cfc7cd0e5d3e761d0833306953e6e06780d500613e6610f82210d6d3e5e033850d08d13e5628784dc9f2703ec0e682069f231a6435082ed1f1f145c06e4f8d83a2169a7c5c4f90a593e2607d8061094201da108c1090261082e10880c504153e1e2b186cc9f0b1ae43654f838d9e1b4436a8a189f031df47bfc7dd0f253df617686829ef72df42b78b828b5309042f445a58b5203642d24f79849208e40184f7787621b727bac3ab0db93dce179829e9ee3088c14d4615896618527b7c6410db93db625985768fc71f943f14f6b823206127b4c5330a6a00c27b3c58b0ae12a8629185271541) (ReplayFast.packedGroup 6 0x1f2435186ab0c0e076484a870516c21b5c34e876312b20aa45d38b8f175a1a342408923219e2d8a4acc6d10d9e25544ac86491029253603f8b97171e2ec4863854c92770b6436a86d30da21b3c4a6893b12aa2564324880ea1431f246498b610e0a0b6485090bf18b231ec5b8850901d643045cc90d721a1436e38e87dd0e29430685087c9217e2dc48608c7aa1b3013c05550c1a182435e2408c80a17f1b54368808705e20a7c85f9042a14302c403186d50da2428404382f1053e0a8c821801901ea01da86ac0830086029a869c6d50da21b3c5098649141d248e36a86d3162228440af8922a19f018c03b90b98db2010c02281b0a1432d8463d850903b2425483b80b10f92324c35186ab0c0e018c38282d90dae1b54369869d190203cc3468b1114222a144078475018e428463c40b18f92324c35186ab0c0e076484a8b610e0a0b6436b86d50da602c4821901720ee433c5cc8c7b01ca142434e8c810d1a2c44508880f06ae42e2868c0350e0e01bc128870d001e1bec3be845ea19f076484a80b108e61f245b087050ec603cc0728bac816311cc3e481d9212a1c145b080b1218241d43b150cd8a0a142466a50cb8e06058c86147098f0e02fc38487268e0f1d243a886fb0e0e1c343c2907ca1831f2485f8c930d461aac30381d9212a2d848608704a193095464390c78e9a070c862c70321871c8405f50c18dae1a7485b50bf81061b5436882f1053e0ae41ab8274a16f41d416c86d50da641dc5fe8c7b19022dc4284868d162228440b190af817e1c7439086fb0e061c343c0907da0fa01ba058c7c903b242545b08705016242bc85b50bd817e117c39090bb8fb21e0285cc2f118e9203e0ec90950daa1b3c1f383e9061a1d7437d871d0e9202fc12a880ea16f020c36a86d106ae09dc63a82f1216b0ae414f50b386ae09da857c4730ec701fc64986a30d56181c16c86d70d3a10343b1854d0e921d3437d87030eba1c84854868d19b2303c67b8509038602fa854c6d50da22cd4508828506111d8e03f82d90daa1b446348bfb18d613fc34681c3166a284405f82850e4a1d8c1844c9380ba017c632440d80fe0b6436a86d30da2103427f868d166a2c44508828506121d7437d871d0e9202fc2a6880f82c62fea206c6d30d9e31a466c854d0a12324a058c0f5010611cc3e481d916c21c1416c86d30d9e02c405a80f3081a203c6348cd90a9a324e3a887070f0a117c208903b19cd203e0ec8063190231a466c82f101ba143c12a8ce70ea21044383878508bd103607980b10086020c16c86d50da2203c649840d190231a4178900584a2327610982a29927020c36a86d1190e0bc414f8357057209da407c80f12af0d5c656480f81620b64206854d06ae317a2a6c21904a1103607980ef016a02c43a887070f0a10341ab8ca6881b11cc22f8461081a15346198ccb1f1233ca382c7c916c2316c02e82e3213e203c041900501be1c1403181d9212a42bc5ff8c730432255c0218c9b01e2308c03b84732152327c85182510ea21c1c3c290b3192a117c230840d0a9a324c7c48c9ca167316c85186d30da21aac3518fbb192e17fc307856f161d42a60ec82e321521e14383875120e542a684f805d207e144c2878c95192e17cc208845e92af0d5c13e4705a00a037c059880f16c21f2462d82e300ba2f8485490af18e608644ab8b7301d2308c8238bff049e041c3a787050e5e04f40a48c8f17860fdc858c1a5040d255e3e48b61101e42a48578c8f18b631cc10c909f05c6017436c86d70daa1aac35182710d3617fc65082c70bde09443a687030f96326c34489570cb242b61428a10a15340140e78c2301e2326a852c6af0d460d9a802c80f01062d8484f87c918b60b8c02e86d50da2401406b81b503aa2ffc03e80bf0e421c0c3a68ca10bde09441098219054631ca802c80f01061f2462d8b61215a42bc63990b101b6429480290a8a14b0864171805d214a42545ff909f05c601743a687030e4202fc0e1903f193d42c63e48c5b16c2203c8578c730432020c856909f05c6017436a86d30da21b3c35786ab0d460f9c1b9902b1fe20d9c12780dd212a1d345ff87030e4202fc0e18c9f0a26143c3038c95192e17cc3078a0f02c62c3a857c0830daa1b4436782f1053e0ae41f3837304ed42b636a86d100fa01fc5ff8c731fde0bc4855c02b054542a684f82e300ba02fc39087030e9a41ce02e86d50da2093c804821318e60bc415150058106401483990a7a08e308a802c1b703722ffc8028be0a14b0944851c5ef194142860248076901f1f245b0880f1935427e36986d10a0a142484ecc971f76325284dc0dd004a051284cc1090289417630784110ade12fa407cc5b2086405c639821905c60174127874d0e061c845ce807b01ce13fc05f81b5101e42545ff81c320ba327a84ac0852009417602e807b09fe0b8c3a687030e42039c05f81b50e961bfc3c4903f0a1e144c64b8c950c1e138c20884baa07f1b4c36785ae901f06d45f090730372071c8178c23207e327a3e4cb610daa1b3c17a87c92086425440781b507ce0dcc12e8c8f17420aa436b869d102a258e346868b19f1205636886cf12ae258c4ad480f96c242543e49043202e0bd403286d50d9e41740e7902707ce0d6c12e8c8f17420fa436986cf0552426427b84ff0a16203c06e82050b56)) (q (ReplayFast.packedGroup 6 0x31ec01685090be6408c528889104aa41c43a687030e421f2c05f83050cb12bd636886d31f76022436a86cf07ce03640ee84dd005e0a8c57a8c58a1bf1b5436986d10d9e2fac5ef808905e20a8c1f3802f01b213725a8c0990f922d4257acc7b190e17cc2a78af496a30dcc8524aa58da61b447dd8cd892771b4c3688c6718da3eec3458c650bda2cd2181c0ef01d62daa17fc7050f922d845a890df1276183c55280ef05fe0fdc87442ff954a2d4449d821916c2183c02e80810e0a0b6436b86d120121d2c37f875505160bfc181869b14a92a965b0893b0c1e439486f8b510a0a020438282d90f922a940da81b9037e43c415490e907ee1b5c36886ab0d461a6c2ff90f306022cd42f78bb3208e3052879c6d10d9e2944529864d14b143c610c805d21df0a2c876c7550dfe1d2c80450e98dae1b4435586a30d3617fc8708c3c954b0864826493ba1ca437c5a8805d16c21414040870505b22a9480b893b21d2307c0dc80bf0e421c0c3a690eb16e209c46448c430bde085412850eb80ba06e405f87210e061d3438e86fb0e1a05340358003191217bc12850e996c21c1404c80810a0a2d4486f90e5154a24ec8749017211e017416c87c90dae1aac35181cf204e0fdc06380db040e0634875904703362e645e082ad188609c434d85ff19122dc434585ef029223da875c0810da61b3c8388bfd017e1c7c37f873502d215bc2d78c869277405c49d50e9a02e43ac0dc907121d2307a875c05d05b2416480050e9a02e07547f7810b178240bc0c6805d05b21b443679047173200f404787150e2e1bec37f87490ebe095418486470c9a257a552d0e521be2d4402e8b610a0a020404c870505b21b6436b82a520862a94163827119122dc434580eb200206d40dc9071208e307a552d043010643945a88b610a0a020404c87050f921b5c36a86d30da21aac35182f1054608c401582132046439c82680ef17ee1a6c2ff8c3d0d1617bc5888923166a12cc0528aa4a1cf06e40df8bf6a1cb2d445b085050102026438287c90daa1b448728bdf010e0bc415182310056084c5ec902301de2f5c0db904ca1cb183c871505fa0be0c22871c6d70da21aac351869b0bfe2fcc870c68b0bde2cd286fc7c90132429286ec18d02d1435e1538b94a19f01147d150cb806e01aa5a8c7c916a108c635786a3204e0d9a04cc7c904620262854cc670be6335204cc0990f9242a486590cf18cd40068008308a19f1f245b086d10da63eec63285ed18d9432e5b0809921521b4c36885ef21963eec67650cb96c243262f985ef19bd431e36986d117f6302c2f98fbb180d42a60ec909501321f245b090a917f617bc60a50a98f9242a45a850c181e631a2854cb6103b202642f990a916b21d8c5af50bf99b21d8c67b50a981322d84854860f0dae1b4c36886cf0ade2c5c326869b162942a60ec909520ee02645b0870505b21f2436986d118b22ff402e85f318f63eec3b1893b18fe321c28281c30ade02fc38f87210dfe1c0c3c4874d2152093a859c64d0c8e2c5a854c6d10da617cc63d8fbb18fe141436b86cf001e12fc32386530d3a2c6a43dc04d014d02660ec909516c21c1416c87c90da61b4404c8fbb0ec621ec1188c59190e2ff463f850b010224ec02e81d90ec6432244cc899017d24ee0798c8091331c84381874d04a908c636a86d1010e0bc414f82a3046242ca43dc1d901321d8c84a8b610e0a0b643e4887b1132183c8508bfb127631aa850c07f00ba08642a6828b0e961f7c3aa493b96c21f2438280991132183c36986d10d561a8c2b785ff161d226603f81d90ec61b443698fbb212a302c6338ceb03860864285893b209921ee03f87630da21b4c7dd909505b22264346868b060621ec6058c6719d6070c02e854d0a16403a43dc6d30da2183c67b90a100ba42a443d50a18a0a33dc03f90a10e061d342a68c6ca15b080c20450a18e4202fc0e18c0e91331d8c84a82d92142141430786590f961c0c3a6889918d601742a648998dae1a6c36986d111322c542a690a98ade2fea850c07f0ec61b443698fbb212a0b646058c6719d601742a6850b03861d343818721017e24ee0798ce68ec7144c81f409983b242545b087050f921b5c35586a30c0e428404c87630d3602c23b1c2d90da61b4434690d306060a14587807f192631a466c8c0f0a9a1424865874c81631b5436890ad1669026685087c919261a8c355860703b242545b0870505b21b5c04c8bfb0a9a1d2437d875d0d3a303c079868d2151026636c86d721420a0449d82c7047a1d8c03f80b10f92324c35186ab0c0e2d84382869d217e43044b18098901f192458940998106076484a82d90daa1b4c36886cf12462cd45888a111676026486780a50caa41d426c80db101d430603f86d50da6339c8668c6701e61a3410c904d1622058c50850bf8da2183c593494d98ce2df42a680eb1f6924ee3e486a30d56181c5b086d7217d1d8e85087c919261a8c355860703b242545b0870505b21b5c8218763129a24ec15490bf8d3a256249dc07f172e2e3c5c9854d01de06dc8074763816207643828b6112761d8c4a6c4ff0a12336249dc06301be03ac0728b6300ee005c0a24763a086428403f87c919261a8c355860703b242545b0870505b21b5436986cf0ec6031c06483e71276081415485ab12991d8e82190a10162) (q (ReplayFast.packedGroup 6 0x259a41dcc0117fe1c1487e8c030da21b5441e8f83054a1b6436986cf222e031c06b80db10762fe415382ad17fa2e3c15082f30032305c05386e1182616ac8428a150602274c101840490771c1487e86d10daa20f41528263220a2fec6018bff05ae1b54368883b107243b45fe511785ae1b543688705107620f441c82a5053e2ff41538bf904c62fec876c21921da0a3a88ac6870cf943f615286d10daa405c87a896d17fa3004813835721fa22f45fb911197ae05345b4496da1ea07547f386fb191d1c1636c86af12da444488a904d069a1c1436786d1138d44568888c00a227163c373511192da43d437d81d5169925b64b68b56a21f3294131826718920a9c648510d954a32ea885ccbb0a0a3312881c0850da21b548815105843a0a82881c2a1053e00ac06b8fee9683084c150496da2062d041dd896d18012d0636786d11682440436c86af0d9e1b441a589c69683300436786d10dae09b41b98bff14b20c043508b40a20742541da910307764412884c26306d5441e84a86af0d460d92882d0950d5e1a8c1b2896d86de1b441b9896ca2071abc35186cf0da20d94880c377168543fe8748408a1fb09cc1388bff054e2fe284ac1d3212943e604286d30daa43e287dc0850da61b5401a803717462f1c87cc10b0342062287bc5070a0613f45528c0a8e0b43d436c86d30d9e1b5404281d5209a061c7f386fb07ce1c1404581b3206a323a87ac2f9137b0bac04c470583aa425482686d90d5e1a8c36786d10e0a0ca418b83f5069a0d9c12e89c30cfa26f4875c64d16c11c160ea86d90e0a2e7417c90470df610227f3c1d5212a1abc35186cf0da21b5417e809905f21bec1f38fe706cd43a607b906ea1cf05340a48bbb208e2e2a394c7290fbe1c3a86fcbfd0c1e302a7bdcf7b16d1253e29284b319cd25264a4894e98ab1b3c36b86d10a2e41d23c6d01718aa435c17e809905f21abc35186cf0dae1b4436a836703b20f9c1f4878d0a2a41d635086808f1b425483b90e11926437c06f80b501ca03cc64090e5019e144428b907518d22eb46078cf719ce33648048043015610442b7875109be1ea43c684b8a1cb1aac35186cf0da2438e3018684a1c30b4c16a8c58a1bf324c18387610fb21d3486f900918bd437e6498c5918f609542f88c88a1af0bf404c82f90d9e1b448658fe784ba3f9c33e508f80b6321c63d908f038e418a868c4110021432e12e8fe898ab405c17e86cf0da2315404c82f9204e0d5c37d80d9036a07540ee86850d0241dc343825d0da61aac35186d117ba316460d8c6b0c06016c16980ef1f7640042818c66a0e3141c2818304a0cb03d486a504d8216408a7fbc0c501963fda5dcd04d17722e2c0c78b8e977306540c88bb8a09b2eec5fb8193172531568388c5505f2409c80b906505f20b54126805d0d561a8c36786d10df603640ee86850d021a1c0ea860320ee115c826900115ea140c64346fb8d9e1b5437d50a58d9e1b4433e86850d0e13dc185504d85f20b5402e86cf0da2086482684f70d0a1a042f586871f6a1532838cc5505f21b3c36a81b50df5315617e809896a330bc0dc8bea966b439c5eb81b717b12ca60da8c1f036e06e45fe909517bd224e44990d717312bd636986d118fe3eec63d4959810e0bc436a86d10546084c826494d87d20c3249dc2190be6095a47bc7d90e99224e15682a9188522463a288158fb21c423e5c05d21951c0e36986d10a0a1424182cc671f76319217fc05b017e420c0a040b18da61b3c3e540998f922d8436986d10d9e1aac351870505b2026417f830518ce2f7486080891f76016c3038c650a1242944488c5900fe02c460d81cf204e036c26e802d20462fec0df8107017e1c84381872d02821f2e2a785af18d502c603f850900b60b6436b81b90d3631b434585ed01624002182c0990f921abc351830506cd196607980be860b017418282ff01322d8438282d90f921b5c35586a30cb209c434d85ff0f962fac5be8ced0d1617bc47b814d185e409c1788c7f016225323e5c2710da61b447dd90c90f96256411e896316511f2e36886d31f764324448907505b21f2c34590d3050a32223e5c05d0d9e2cec44988f7016219545b88c7b17be32248758149090e307c5e090d1039e409c1fb8b99018e42c232cc30505fe026438287c916c21b6436b86ab0d461a6c2ff8659189e3154448868b0bde0b1c62180b112b1196635586d70bc61b643e5865911220b1c40a868b0c8e32241538958902b20541538c7b0be62ca2448c0890daa1b4c36886cf05e20a8c01784dd01b21bee1b983e68cb3085402e82d90db21b5c8548ced0cb209444ac868b0e920b1c37d82f10eba08c418480ef185d1f2e36986d11f7633b434585ef16511bfe24f80768cb30a94153901718fd0c1604c8b610e0a1f2418290e317b90c163e4870505fe1a8c5b086d30da21aac32c8fbb0c0e0c1436b869b12750c163e486a30d561b443698b610e0a0bfc5a88099060a016c32c8fbb0c0e01fc16c821920121d2c37f875505161b5c368869b21e643841808cdf0be62cd232cc6d70da21aac3518c670d3617fc8708cec860b2d8436a86d10d9e437c1828c7f18ce021c17882a304620f9c1098c2f036a07740ea80ef19d6302c285807d20990c1602d8b6105b21b4c36886ab0d4602247dd860715ea036c17884dd18b2) (ReplayFast.packedGroup 6 0x327460f501f80b21c4c3d48751049e002c001901e8e633274643471380b21c4c398908ca253142c7fa424da12a075435786a3049a0daa893cc2f1f7630b2892c7cd0ed944860da80cb00b21b4c36a814d027a07c40809120a05340a438e51238da61b44281850717d63eec5f45121831a062288fc503017d44760ec8362a0831b4436a8c4518e6021c820511b8212445a88cc2ed0d0944468888c16a1af087486b511780c6076c0a25111870632323bdc7d90ef544163b78786a207020c36886d5056e0a7a86dd0db017d3dfe05f852f1efe1c72880c2ed0d311ca601b805901d2063c036811f8e52047a878cc7307063242877c08712bd43ae2178f78a1af1b4436a8087056a0a82504c1491411432e44881f0a1430e0c0b3508580b203848424bbd82922f125c5c035006e2ef45c5887b17854216047806d0e33205438c507b820e04f282fc58b0ae5415e36786d5209707547fec2eb07cd3fa603f82889f6b0eec1f64b2f85ce0a8a4afc6d10daa257a3b2c7e10ec92bb602c80e9037207c409e90890e89061e36c80850da61b540c38fef021606cc045909521ce2edc504c15317b1271e3cc871b8ede1c6a43dc08301f20afc43d496da06a2ffa4afc22305de0a8a49fc47b180924f65f886e117e922762408845817e3ff403648118f9a1c8a3cfc7e70ebf1f843cf4753980642545f2470597c61bee84a8c0086231b4c36786d10daa1c1418886fb1022211484a889d19222f9402d8753185203bc0dc893d01ae03640eb8cbf0ebe31dc1519057005e318426e82d51976020428190010d0e1a044ad475f81de1b3c368807f05a61d7c66286810d0a1a1c2f590012142141c63085fb196d1d7e285875e927b425444e8be50ea630a40dc805b1922204436c86d30da21b540c58187005600b408581b3127e31dc49e895f198a1d7c27b850512cf137465d475f85a601fc077875e92bf30a45f286d112ba145c28a8cbd197e171465b85b50a9e2bb24aec6cf0dae1b4483a493d992231dc169807f01de204436986cf0da2036c26e8cbb127a0bdc63090a1043217ac145867b0eaa1a1c82f493d992231dc169807f01de24f4662493fa12a2f940dc80ef00b61b4c36886d522060a8c05280db05a20bcc26c8cc51976020449ec5050ebf24fc80047539022227464886d30da21b540e5818b030e411c015810b031a2e8c5e3807b01ca00f404787170e2a1f7c3ee875f0ea624f415182d105e60c244adccc5127f1a3465e493d974601ec6488c7705a60a2c10c821718c231241318ca4917b0a8c63b489da12a204436c86af0d461b5c1b5836504b6415c1318373058e24f2422c89d06222ffc37d8c0305ae1c1435786a304b62fec1b1805d06e60dbc45e82f3182e2ffc16b86cf0da2256c49f8a59077e303c422907a92b7305c5ff86d70da21b54607869d12ab1a3450a493f8d9e1b441dd89c6927b1b3c36886d5127a257c1dd893e917b01745fe9077043243ba44ec6fb06221c1445e889d17f522f660188110db21b3c36886d520ae22f449e895f0776227c49f48bd8db21b5c16382631801227618886fb0db2093444e889f86e61002408c6d90dae1b4404380830596204244ec6d10daa22f437d8bfb06222ffc6018705113a03cc607489d80ba0b5c36786d112aa0eec1dc889f11e21d443a487a90fba1c943ae83090d0e256c44e80be92b71b3c36884f70d02305c27f8c0e91e3017436886d511e1255602e86d10daa211c18387610fb21d34478d009049e32745fe483b8d5e1a8c1b546fb86221c1436786d10daa43d404c896d17fe435c5fd805d05aa1bec1f38fe901b2073c2f5868117ee095434380ef1f691bee188870512da2ffc86b8bfb05aa01743c690430106026487a86d90da21b541f486fb20563fc420481cf01ba14446058c0f010203cc878830717fa1d8415187d90426412a37dcbfb05aa017487a86d30da21bec81380d9036a07745fb90e5182603bc7dd8c0b0102140c80143118e0a1abc35186cf0da21b5418890f5107623c484a81d50df60f9c1b3831d065209744ad867d21d625524a8c3f5180123c638283110d461b44478831d07ea1b244ae48f18e0a0c4481a8bf721ea1abc35586a30d9e1b5c36886d507ce07645eb895106ce09b41398b690bc6053447849518daa43d436783e703ba304c0ec8bd7036a032c81a8bf704c209a4865905717f22da45b08bfd20ee142c16f906890770c4487a86af0d561a8c36786d70da21b544af831d07ce07644a8896706cd0c4641d86af0d561a8c36786d70da243b46018311077625441b1896784c2178c59749518d9e1b448804311a1da254418e8311063e1abc3518a0904ba259c1b14a098d9e1b4433e90f3182d25468768c0310761abc35586a30d9e1b5c368895f077624fc1b9836304c2178c4a849678da21aac13686d70bc6293418e895090771abc35186d10daa24f418e83111076421436886d5117b259c600483b8daa1b3c1f381d511791c1635786a30d9e1b4436a87051f0620ec50490f5220a42540ea86fb07ce0d9c194825d142a283c33e90eaa20b282441d8705117b300481a8bf70da21b541398357222222f2504c83b0e0a1aac36b86d10daa43b4600826d0bc6282287ec26106c543b635786a3210b42541b290950d5e1a8c133836a90771c1436886d521fa20ec883896786de)))) (q (q (ReplayFast.packedGroup 6 0xfac8a64a098a16454c12681b501b2032c02c86d30da228241888bfb21f241dc5fe90df017e183c7dd84dd0e42431c603840b082a1f646028781078543e612681b501b2035c06880cb00b21b4436a82a3220600bc1098b8f00f600d405f900f0e3a17ac2f987dd180e327638690f89413142c8a98253039a06d402c807d017e1c843ec874d1412327460d4a098a16454c0da805900fa02fc39087d90f02455c8af87230f9a1e9c38e87dd0e1a1c5412981d901ae032c36886d522c61b848b0856f18fe0a7c88182a514122ea28b1c07d01ae032c36886d518ee0a7c88182a514122e8a8b0d15304a607340da85930b6a320412680d70db21b4c367910321ae06bc48b81e703222bc45ca515f81b2035c06580590da61b4436a84af09ba00bc2058415054631e462c915b15e9455e2859153036a016403e80bf0e461f343b6825303b2455a8aec0591275456e2f983c2a2b317cc6345157836a2d5c37083830789454636986d10daa454461451558c1e27fa8a9c253039a44f28a8cc2f0706183c2b789fea01f403c1284b4b81da2fba129c2531695453e0ed81dd1075452636986d10a0a1424893425581b2035c36786d10d0a1a042f58687229209528a6c2e300b203ac05f871d0e421f743ec875d0e9a0c3412886870c8e17ac87951499f660c32810c2a3183d094e1298139049a035c8a4914b2042300c1188bf6a29707440ee8c28a043035c09c82532292452c35786a320420daa87cc46b08e601ba810d0f904a604e406c80d70d9e1b44118902105aa0b6c1718c23183e30fc80b831f0d01408602c8107204230bc281807d036a32743a887a90e4a44ec05f5021836a036406b80cb0da61b4436a8fbb09ba30b4017854f0546050460f872f05b64084804514b997e08c461c514982721abc35183b506d5450e10c8383227f0a94144512f982607445fb50f984a604e406b86af0d46306c118836a939f16444e7508b854a3fda578c05915e1318e083807d0e6e059a207c24d1806041c03e81e10272077c0a680e901b2034406580590da61b3c368806d0e1a1f7437c8011081613742d28cbb0b8e103c2088cb5196e127423448bd81ae032c36886d50426086445e474f997a11cc06c80d10902123465b8cb50e87104c23447378da61b3c39a87df0e861cae0f982b98b621692129c14d01d204e412681b500b21cdc1298bfb00fa41ec395872f0fba1f3438687230e9e02fc15c8c4115e300e403542b981d20314065805900d600cc01a8b9710f6029c62d82b921c1282601a90f88e9f1abc35190711411094e0a680e9049a06d4845874f17fe094c5fc90d718c62ff2129c14d01d209340da80d901ae016436786d1042a407c38982e30f52305c3a882528e9f06d48458af1029a03a402c907b0e561f74386874f173a00d4035508b829a03a416a901e8e9f01640a681b520f61cbc3e6874f0e561f7438680e901b2035c36786d12116407c03582e3000600e4849825384a644862f58684a1f306440475093991a435c62b508b829a06d40748c6385b6407a39bc7370db2078412681af15e301640a681b515e241ec39587dd0e1a1cbc3e6874f029a03a40da80d901ae016436786d1203e01ac16a82db05c6000c01c904104a6440c2f5868519192bc60a680e9049a06d406b901f05aa0b6c5ff910317f91cde36c81e1049a06bc0c6814d01d204e40da80d90196016436986d117f601f4083907b0e561cb43ee87d90e1a1cdc0b48af118ce3eec26c84eb18ca31a46318481007601b2578c6af0d4615bc504cc6b03ba0daa126c6af0d4642540ea836b049a072c0eb80d901ae1b3c36890ef224221bc504850b09fa141c7fa86850bf63362437c07f0102307c57a854f0b8a32042da886e94134484877824d0396075c0ea81b500b2282463b8c1f01d2053457880bf0e42422c3ec800121252bc68778c1f01b2035c36786d10daa0b9464686850bf617146408c7b0b6a153c57883bd13e5422e12681cb21de307c0a680e92051282612681cb03aa42540da80cb00b21b4c36a913f211628240a68c25185243e45dd82dd006a042c05f81890e3a06343ee8715011e0aa4897508ba27e09340ea81b500b2450c00090fb027a0b74845514780b2419a8a2c2dd05a632428a1d121049a056418881cb03ae07540da80d901ae016436786d10daa44fc81480bf05ba0b7c1438c29198a1a142fd85c5197a32dc8a0c5b50a9e27ca814c059205143e65c990f9177544fe0e5913d81d244ee0768c32a24343bc12681cb03ae07540da8059197e30e464380e900fe0b7489d80bf0e3a1c843ee87d90e821cb489083eb195a099c64f513b83ae1b4c368913919d63eec66e84fb19ed44e606c80d70d9e1b44280850519ba341c89bc5fb0d0944d63078ceaa26700d401b8b9721f22efa838c6d30da241c2898c2e5191944be1338c22a25b0fac1864c4b81b2032c02c80690da61b446278fbb09ba313420584150a9e312c22e512ba1de31d41318c42a24741a4621507d98ae098c65943c388f6117a126d09503ae2fc489181d517ca09345ee90ef17be0b740e58bd901d206d402c807f017e1c8c3e6876d0e421f643c0871d0fba1c3483e8bf50dc20f0c1f58be304ce2f8283ec0d901ae016436786d10d0a17ec2f58be917e6121c83e508d8b6a14ba64ec0d701961b4436a9009049e) (q (ReplayFast.packedGroup 6 0x2f5a003c24d04a643bc83b87c90e6206d402c80bf0e461f343b6893f07821c743ee875d0e1a07341858a430db21b5c0038c752256098c01c82c7060e01ac449814921d22f02003c24d04a643bc83b81b507060c4414280069487093412990ef20ee06d402c8c3f191a07446838ff5017e1c743ee875d20fa256e1538306927f094c87787c90e620c2c1269077036a036406580590da61b445ab893f182e30fc88881cd03a22fd468381071fea02fc38f87210fbe1f6439a878102da15bc6778fbb09ba338c20584150a9e117423d8cd2927f0164126825306161f24877873116ae41dc0da80d901961b4c368895b16a6183c28580bf0e421f643c08a5d14862fdc8978c0b039a3eec26e8bd7180e102c20a854f127e117252ec50b01b2032c02c86d30da21b8432983c303a230bc7dd84dd185a102c20a845f08f630aa1e1c0d90196016436986d119d63eec26e8cdd081610541e1450b8da61b448a4850b14b9290e1c1824d04a643bc83b81b500b202fc39187cd0eda0f124add077036a1b4c36786d10622256c60f9091039a07445ef8c87020e0bfc370854f162e15bc57a495b836a031406586d30da20e0c7c186e112b6290c3aa87df0e3e02fc8a48a5d8a12074484b4a599f7633aa521c6d70da21b5414683010d3628524adc505017e1c7c3ef87350eaa1e24147828d001e002c15282a90976059c26f818d015a2d22499c1b5229a1b4c3688cbb1f7632dc325c54f05fd0a2e12990ef18ee093483b80d90196016436986d10072085c008828b0816183c4b3430b84a6036406b86cf0da224cc34087c90616192c1f5895a8c9724cc12980d90da21b3c06b86810f921b640f084050616290c8778731049a41dc0da80592032093412990ef20ee06d402c90030d9e1b44325864f14b1290e06c86d10d9e035c340895b0602036436886cf01ae1a0412990ef049a1b5452189d3222209748794a438602036436886cf01ae1a0412990ef0daa290c4eb8649191a0a9c83e4a4381b21b4436780d70d02093412990ef22220a1482c430b8db2078412980d90da21b3c06b89330d021f2420290ef049a1b4c36a830b221a297452189d514aa0a146468bfd18ee1b840b2815f190e076c5ef8aed829a2bb2886d0ef07d6443c63b430b84a643bc06c86d10d9e035c49986810f921cc436c81e1080a09340da8059221a41dc36786d10daa0c2c52e89d514aa19548888cc4a21b0fac662916509fe1414284910ca2cb093412990ef20ee06d402c900092671b5c499869aa2c7053483d50cda19a338c2808ceea2c332fc0ed8be4a29f1c7405f50f9800601ba499c25301b2035c36786d104ba1a12426c3eb070624ca398d14505ae31da129c253039a1cc460d80e9049a2fec03e90f9036a01648a78c6b20e202fc38e87dd0f26036436886cf01ae2134340868718da31a4810c5b5093214ba398d0f901b2035c36786d1109a1a142f58253039a453c12680592042304c61c807d01d21cc406c86d10d9e035c34286d30d561a8c3018cf71f7613e46754731836a02fc39087d90e9a035c06586d10daa403c2a68730a04343e406c80d70d9e1b4442686850bd6094c0e6824d036a032c02c86d30daa40845fb80e921ee44ec151802f042613748078081181544ee83b8bfd224f08648075021a1f2036406b86cf0da2213434285eb04a607340da80590da601f48b090212276403c2818507224d408606b80cb0da21b5410982192041458603e90f901b2035c36786d1109a1a142f581b50196016436986ab0d461b54074860308ae3eec8b0821304320a8c57a85031131458680784fd22bf140c6734fff817e0fac7ff830ca2af12042975153870627ea8a6c6d30da2140c2838cbb1f7632da87cc0d90da21b3c06b884d0d02094c0ec80cb0daa43e417082d505b631dc5048c90a1f3036436886cf01ae2134340825303b2032c36a8c6105ba0b5c62c8c5b14130c7c14f484d84a6076442688bd917a0b8c1728c60917b31bc1708cc4909b454c12981cd03b2453c12681b501ae032c02c86d10daa21346378c17187e33146838ff500fa02fc38e87dd0e8e22f464682a3053e084c10e82a518ae08be01c822e917b093460b807d036a01647fa80bf0e3e1f7c3aa873501b2031406586d30da20e0c10c8289054a3fe40b3816b001a15bc6778fbb09b2137467184df082a334c23d903719f921368a9825303b2453c12686d30da221346358cbf182622f46438383141214142849097a12e33aa504c8bd190e08641268c1300fa06d406c80cb00b21b4c36880bf0e3e1c843ef87d90eaa1e04147860f19d63eec26e8cdd081610542f983c38786333a45ec24d182601f40da80d901ae034406580590da61b4436a82a3005e084c10e84dd18a633ac01c8505201e02fc2f585f30e3a33743ee8c9c909b454c12981cd03b206d402c86d90da61b3c2858a09080a43e4426807d017e1c843ec878122be22f460d8c6118ce316c3709156917b453436c81d9039a101406b80cb0da61b3c36886d50426085445e82a320821b8460f8c7f22af0fac2b78a46a29b142c0da901380b201f4809484d8db2094c0ec81cd080a142c12681b501ae032c36786d10daa2fec6018bf717fe2ff437083eb05462134109914ca1f31b6412981d9039a2824202850b049a06d403f915717f6300c5fb8bff0432) (ReplayFast.packedGroup 6 0xa9489b4c19849a094c877907713be06d402c83c320fa02fc39087d90e5a1c743ee879301b2032c36986d11902307c24090af190e15bc2da8c7f0a522f2626f84d89717093412990ef20ee277c0da8059078641f405f871f0fbe1d5439a80c5019606345c58c19177230ac1c1913102da002c082828917920a9402780a69857307c0c78bc098332e2c0c6824d04a643bc83b89df036a01641e1907d017e1c7c3ef87550e6a001c06280cb18560e0c8a6816d1832002c8b38289054a029c8358481175930ae0c6824d04a643bc83b89df036a01641e1907d017e1c743ee87930e1a001c06280cb1902307c2408191173221ec02580a91886137c01c852903ce01b25c5c18d049a094c877907713be06d402c83c320fa02fc38f87df0eaa001c17e815f229a3064615800300722e2c6218b9521160a22615c24d04a643bc83b89df036a01641e1907d017e1c743ee870d185617140ed917320da30cc5ec8bbb22eb12040a4806ca0db063c8368bb6a2e730ac2e281db0b62094c877824d20ee0f0c83e89df036a016405f871f0fbe1d540af8007229a30640c6871d0fba1e4c06280cb22ce45b48368c3317261204054917189be14a2836c24d04a643bc83b89df036a01641e1907d20da02fa615c6d30d9e1694615516f829204fa8b6cbdf171a2f6c7fb913f842e44fa8b5c059029a04fa60cc191183e306410b82ab051130ae00383c3049a057c8a6818d076a077c615818f032245ac36786d517a22f545e985b50dc2281a8b5c00704a61b64357810922ce04bc133834aa2d3036406280cb0da61b4426c80a9175215bc5d8516784a643bc1e1907d13be093483b81b500a6012c8988ba49857094c87783c320fa0ed44ef824d20ee06d406c80cb0da61b4461f8c1f187244c48a88c2b22cb105426e514d84c2094a89bd06b090e099c657506b849a094c877907713be06d402c83c320fa02fc38f87df0e6a1c743ee870d000e0314130806f000200d401c8167183241ac5ca513180b2418a019c059006601ba897cbf117a62ec4083819302cd44ae36986cf0daa28144fc856f221f153c5f5510d84a643bc12690df8622437c60b50f38c1e12fa857c24d04a643bc5fe81b500b242ba86ec25321de307c1268bfd036a016436c8b99035e064448b8c87215f076c8b18bde922f1b4c36786e10ade245a848c1b5039a07445ef8c870a9e1b842b78594a0fb0b748985063817e416638e87dd0e1a0164631c03b08f601ba4efc3c30a1213ec67e440f829a318a1e1c45704a643bc12680d9019601a436986ab0dae1b4436a83c30a0e140427d8cf71902303c67c8ce703ba121c26e8cbd082a0e0c25385e113bd0f0e06c86d10d9e035c34086870d0a17ac129824d21de41dc0da80cb00b21b4c20783c3191233e416e8481017e4064390852b0fb2137c3c084d908be104467643c3881e036436886cf01ae1a142f5824d04a643bc06580590da6121c82c83c320c6118422f854f0816104426e8beb039a30ba831d077036a1e043c187d90f9a1c8439780bf05ba307c5fe81cd17be041c83143c380b2032c06c81b504a643bc126907701ae1b3c36886850bd6103c24390190d021a1c83e81d1190e0f0c67b507da0b2016406580d9036a094c877824d20ee035c36786d10d0a17ac207848720321a043438c1f18660f0e16e852f017e16c439391050785416602c80cb01b206d412990ef049a41dc06b86cf0da21a142f5840f090e406434086870da641f482c852f0b620f0c3c087d90e4202fc16e85a5190d0f0e02c86d30d9e117c20885a507854166243840f01b21b4436780d70d0a17ac126825321de41dc0da9058a0fb016406580d9036a094c877824d20ee035c36786d10d0a17ac207848720321a04343908d20b3320416e830aa0331b4c36887970f321f643b787810e4e117c05f840b08220b747bfc4dd18fd29762da8f7e881f094c126840f18060d54600440f81b21b4436780d70d0a17ac0da840f198233e40e781d903ba120461e8bf314ba340a207c00701b21b4436780d70d021a1c34285eb049a094c8779077036a032c02c86d3090e103c4b39019185232f40e68be5020e153c230877d0efe1f743ef87930e6a14ac29784df0b6213646528cbb07fe15bc86e820aa033094c1aa81cf1849259e8a58cbf039e30e2207c48701b21b4436780d70d021a1c34285eb00b21b4c4b3858903ba458465e840f08be1df47fac7dd0f260ae4297440f800a003c207496784a6259c65f8fa186aa32b24b3c48701b21b4436780d70d021a1c34285eb036a01644b381d91f4229760838a5c92cf036406586d30da232f42da852f0f2e1f643c0845f081610444b34fa183c2094c12681df1f070d545f14a5d80b205342a7813f1f421182003c00716a9290e36786d1226d12de16e8383001a003c0b684b7051d256e2a786e113f1001e06c80d70d9e1b5c3689075000d24fe243830b80b242ba003c2530f922d5c49f825321de1f24398830b049a41dc0da80590db21b3c36886d51486142c05f80070e422fdc60f84050fb20e0c4eb89d30f02183c52e450b8a0a142a003c1d10616094c3e490ef0e6224fc521824d20ee06d402c80bf0e3a1f743ae80070dc2321c656826312b6314a003c24d04a643bc83b87c90e6206d402c80bf0e461f343b681cd127e0f040038bdf0706))) (q (ReplayFast.packedGroup 6 0x437443d91229183063409c8007049a094c8779077036a036406b8a43185a2fa463d8cb703220b745d3887b20d231321e0c139049a094c8779077036a016414589df0782077c5b082df017e1c843ec872d11822fc48b18c389183230412990ef02720a2c12683c103be2d8416f89df20ee06d436986d10ade2e2c7dd8c2f141a2faa5c5c139049a094c8779077036a30b45f48a0d829a4092460c24d04a643bc83b813913be06d402c828b0782077c5b082df017e1c7c3ef87550da61b440c6815f141a230466e4a0d82be0634126825321de41dc003813913be06d402c828b0782077c5b082df017e1c843ec872d0f021c7c3ef87550da61b442b78a0d1f7630bc5f5818f03222f345d4887b1fee0a946254a0d82ba057c0da86cf0daa30b45f4916b0b1616442e28a0683bf094c12681df06aa04e406c80d71486329a038c71100e10f06129813913be43bc145824d20ee06d402c86d30da207641e1838305ba02fc1e0871d0e3e1f743ef87930e6a1d5449e816700160a3c5068cdd1a0e3eec89a4a0d84a604e400386ab0d9e1b5c36a856f12ce1b8413085e31419277e06c80d70da61b444ef912919ba44e452c49df9486337427e8cd88783063412990ef02720a2c0ec83c305ba0e0c1269077036a016436986d1017e1c7438f87230fba1f7c3e687930eaa1db449e83c119ba341c460cc391f76063c0c88ceb17a62ec43078ff7054a0a321e0c3c305ba0e0c36986d10ade259c37083c1118230b47dd915091831b3c36a81e51181259e36986d11fe524f609c825301b2035c36786d10d02290c3438cdd185a337c8108cd887871b4c3688cb7197e3eec2b78cba85172bd42b78c868273093412990ef20ee06d402c83c313be04e460b8bfd18320b7c05f415b8c1e32ea09cc6d312ce056c36886d5027227fc3678a050786115c35586a316c2194c2fe89fc8273259c0ad8139127a06d41458b8b03ba452c2078be49717259c09c89df0786093412990ef20ee06d402c8b61171602fc16f8cf3020e2f7a5c5c96717cd0a2e4b3813913be0f0c0ae828b03ba33cc5c54967827224f41e1825321de1b4c36881e1039e259c63b8cc517b62f942a78cbb0c1e15bc572415b82b604e449e89df0786093412990ef20ee06d402c8c431f0602fc82e86d30d9e1b445d28b609f0704e449e824d04a643bc83b81b50e3e1f7c39a8169020e3e0c5f24c4382b604e449e89df0786093412990ef20ee06d402c8165188602fc679905d83ba416663b82df198933ce12990ef036a036406580590da61b445b082df183e2f7c643854f0ade45ac63f872f09ba1f3420584150f06117423d8c78988724f40da86d30d9e1c743ee874117ce16240ee914b0e5745840a6872a97cf1c843ec872d0272094c12681b500b2077c1aa8c2522c604e406c80cb0da61b445f8856f17d6137482c841517cd04e649e89df0786093412990ef20ee06d402c813903b2458463b8cc505be02fc38f87df0f122f6c82e8cba97b7093412990ef20ee277c0da8059127a0f0c6628c7705be02fc06c80cb0da61b44499c4dd20b2105465a415b927a0f0c126825321de41dc36986d102be056c5ed81e1039a073c4b38be518ee33142a782df15ca183c4994bdb851607741e1828b16c2076412990ef0da61b3c3688b8b174b0b7c5ef8c870a9e2b9432b8ae897170a2c0ec825306aa277c12690ef20ee06d402c80bf0e421f643968c2517c645ac2a78cac8517063449e89df0786001c126825321de41dc0da805918ee331461482df031e064405f8bc717461c7c43d8ff70fbe312415286fd0eaa0a2a49ec9df0786001c126825321de41dc0da805920fa02fc38f87210e461f7c3ec87cd0e6a1d543c087a718322e2c0e681d10b2a2e9449e81671886002c082810705122edc152826121d22f6c1558b8c927b07440e6825321de093406c80cb00b21b4c3689111070642446408bdf190e31fc240854f09ba102c22e4595a0ee1b4c36786d50b2a28140b6810712791656888838317be321c370854f0b292e960c6824d04a643bc83b89df036a01641e1907d017e30645c581d1039a1c843ec87810e3e1f7c3aa8735000e057c6218ba519e609848979137054a0a24625821717b544de06c80c501961b4c36b86d1014e02b400d804f09ba13b2897c6cf0daa44bc5da895b1719422e37083c499e71b3c36a808b032644bc5ea895b176d2e960da8253049a43bc83b800713be0f0c83e8059017e30645c581cd03a2310c89887210fb21e0438f87df0eaa036406586d30dae1b441308cf322ce45b48b48c4b054a3fdc5d2916509e1312e126825321de41dc144828d042e315c629860f189533ce06b8253000e0f0c12690ef20ee277c0da805920fa02fc60c8b8b04c2031436c86d701160b3467981fd0d320cba679c25307860934877907713be06d483e80352262422c2398485090233cc66585410ac9422e126825321de41dc4ef81b500b20f0c83e906d817e41ae38e87dd0e1a01ba621c6cf0daa32345ef895b190d30661e1824d01b2032c36986d1221a137482c841518092e2e126825321de41dc4ef81b500b20f0c83e80bf0e461f343d387210fb21cb45c58c8d1902307c60c90af190e1b842da859297172e2c126825321de41dc4ef81b500b20f0c83e80bf0e3e1f7c3aa8735000e0e0c0b3800b0512) (q (ReplayFast.packedGroup 6 0x93407b865501ba0bcc640413980b21b4436a8c7f19ce021c4af82f301da04e20adc5070ade01f400386d30dae1b4436a815b0112144426c84dd09be00bc205841509ea093432a8c8105e60a8a32ac07d04a703b42409036849b1b4436a82d105ae037415180f918e5056e02c86d10daa30bc63f8ce701d2021c4af82f302730a8c2408c67043a0b8462780bd817e00e48354007849a001c0768c0f000e03b412980d901ae1b4c36886d5017a073c0e88139154a1954285872b02b632fc6758d07070645520adc72b0caa001c0768139154a02f40e786d30d9e1b4436a873713fe28143a786e102b51d3e06b80d904a6001c07681390a1633f239bc0bd039e001c076872b070632f2395c253000e03b4380d0ef1901195609c800701da2a9467380bd0ade001c07681d119ed142e5218cd888d3341c2a78bf483bf1b3c36a895a827302f40e881cd039e001c076825321de2d2c64081390da61b5465e8cf70706153c4f8413984a643bc00380ed190202f40e78cbd070602f40e6800701b21b445a581d108ae03b407080cb00d21b4c36a8cf7175a33e42b7854f090e339c4ed84d909d6129a05ed13d000f094c12680d901ae1b4c3688139000e301c7dd8a432219001e09c824d04a643bc83b81b501b2035c02c80bd000e07340e781d117ce277c05f871f0fbe1cd43aa878903be290c36886d303be3eec5a98071141a041c0b6840f87062d5a038cbf500e233120efcbe918f632dc038c107070605b2003c0bd0272093412990ef20ee06d406c80d700b21b4c36786d10daa077c0ee81db17ce01c400387011f7611a428587350fbe1c7c05f873722160e0c50289ff081e195461f450b82d205ac083838317c911a606b80d904a604e40ee8be7049a43bc83b81b500b22e9446080be800f01c40ef81dd017a04e436986cf0da21b540c68469000e142c7dd910b070628144ff865517b5142e67190cd09fe2a92003c18d08d201c406b80d904a604e40ef81dd17ce076c05e8007049a43bc83b81b5018a016436986d1017e1c7438f87dd0fbe1c3439a87550f121cac2858fbb141a041c0b68383185232ec3a7814d21e600140364a0d97ca2fac25b90f28a1732dc1c18b8a88d301c406b80d904a604e40ef81dd17ce076c8778ba5141901c606b80d904a604e40ef81dd17ce076c8778a4318f61c0465b838300e1077e12990ef08d2077c06b80d902722f9c5b082df20b511a60ef8253000e04e44ef80bd049a43bc83b81b500b202fc285835503b22d846798c4b184a1b443698fbb049a094c8779077036a016405f871f0fbe1e2438e87dd0e1a02f45f1814d08d243cc654446981b2034402c840b000a11a4239806c99e704e46534c4b84a6310e8778c748a171c8c3e687a70e3e1f7c3c487550e6a41dc0da86d30da2142c0b58169001a310c1c18cb7198a3eec8798cba98871c8c3e687a718ee307c6438c8d0dc2164c2da8c808a1706d406280cb0da61b440c6850b0e56310c65b8c291f76063c0c88cbb178e2e8c307804b097a137c0544c438da61b3c36886d507062e2c50289ff1f7624f637091348e5730fc6628ff907060a940b6800b0511142e36986cf18ee307c6438c8d0dc2164c0f388e483bf094c09c89df049a43bc83b81b501b2035c02c893d03be1e640ec876f17ce0f0639380be817b04e4003824d04a643bc83b81b501b2035c02c86d30da202f40e781d107862f9c14589df017e1c8c3e6876d0782142c7dd872b07062d7c8458cea96bf15bc5af4c1997e215bc5f5472b9a0e15bc4b3450b84ce329a1e0c24d04a643bc83b80d701b204e405e81cf17ce06d402c81d113be02fc38e87dd0f26032c36986cf0da21a04521868719be337466c84990ade14ac5e48cd4817b04e412981b501b2035c36986d1078207740ed80bd17ce1cac60c87011f76290c88583830e6e103c285473797ea14145f5470183b6077409c824d04a643bc83b81b5185a2fa4380814d0e6d30668778c7b14862e925f3cbe705ba0b7c65b8a4319892f9e8778c7718f6290c83e472b817a0f040ed81dd0272093412990ef20ee06d406c80d700b21b4c36880bf0e3e1f7c39a87550e023eec52188c10e56059c0058107051e41e45fa472b878202f4460871d0fba1d040ee8589036a1b4c36783830e5630a2460c7210fb21cb412990ef215e307a380cbe918f632dc08390a0817b0f040ed815f118202f403887010a17142c61f470184a643bc09c8ba5017a05740af818d000e093483b80d901a201640c7819117b613fc2828aa517d62f345d48cd5029a21ec7fb8c4f054a00e410b82890eae1f643808711002201b4205847308d12f6e4b384f919f92e9657a8505191901c609c8007049a094c877907701b2035c02c8a4319be30b45f48c7b19b212640a68b8b0eae1f6403848c18782076c0ee825321de23045d28bb7a0fa41625d2c3c103ba076c460815f031a04e4003824d04a643bc83b81b5018a032c02c86d30da202fc38f87210fbe1f6439a87550f121cb45068b8b1f762e9461f914b185e12dc30784bb051a137c04682a5015a2e4a5d2c15f031a076c003824d04a643bc83b81b500b2063c0c89163176e2e3443d916c97170634616818f03222f2c5d3887b1fee44fc6264a0d849a094c8779077036a016405f87210fb21cb409c800718ee2bd460f8bdf191a) (ReplayFast.packedGroup 6 0x32fc0e0906c98a713ec07686cf0da21a0434286870bd614ac7c08bda8df317c4681424d81d6140449f416182b633ac03e805919ee03b427c816105a20bdc17c82f318d632fc64381c120a505860ad8cf701da001c02c86cf0da21b540b086810d0e093464386f90176070483f81b7197e30e41f3903506b60fa464f8c6b18970c347d990088df31b3c36886850bd6056c67584f901da01f402c8be5197e1be44ef8cdd148631ac16d912693bf13e402c841113bd2f9636786d10d0a17ac27c80ed00fa016416e80bf0e3e1c843ef87d90e6a1d543c0874d096e2f6c66e8a430a9a31aa5edc05913bf120422f424d8da21b3c34080070dae1b54043829f0546008406e83250d4105860ad8ceb19ee033c064851519ba10442408be5197e0584643824d12af255c83f472fa0121d2438382538fba17ac3ae82530cf9093636a80070d9e0f9c240815b19d6104427c80ed049a01f402c86d10df2117c2f5867d0d0e1cbc1698c9f0f070fd4656472f89f202fc38e871f0fba1f7c3c9875517b51be667584f901da01f402c87810f061f643e687210e5e02fc16982db193e31ac81a835b1872458c60c4161800e1b3c36a83e719ee03b403e80590da2257c1518c6b04260874629803900de1c343ee86f9002205844ef4be582b6145466e84810822032406784f901da093403e80590d9e1b440e0895b190e0b7405f871d0e3e1c843ee87df0fb21e4c3aa878108be17ac33e868717b714ac26f84b309c2138c1468ccf17622e2e15290d892b7016436886d512be0a8c635821d05c202f4629474f81d603845ce432d81d6141c2f8893e82b70cb417c82d101b603342b786d30da2056c1e18cbb197a136426e84df081619520adc32d05ee0bb416880db019a15bc0e1807d00b21b4c36786d102b61d3c7dd84d909ba137c205841512b617ac33d86871716326c66c8ccb01d6141c8314b8b838601f402c80ed09fa195405f8cc70e3a12343ee8b4b8f2614aa4adc1c300fa256c64d8cd9199603ac28389f388f60c2a4adc1c300fa016407684fd0caa449c632474f80b2339c63380ed09fa414a0adc32d05e6034c2b781c302b50cb600386d30dae1b444ad832d01121d3a196c6cf0da2256c340824d065a15bc00386d51976339c1f389db206a0c6c2e28c2f106f16d441b49db8dae1a8218dc31b07ea40aa4adc24d065a276c2b781c300fa1b5427b85150a22335465d895b19ce306489580ed020e153c2c682ff13e60b4c2e29035192d276e2b781c300fa001c36986cf0dae1b4436a89db0d022d2c04488c109ba31dc01183e706361a825a5c0070d9e1b4436a8cbb19ce31fc1f380ed09fa021c4af829f18ce0c8c4ac8c9693b701f400386cf0da21b5406784f70a2232ec6738c7f07ce03b44af829f18ce256418e8c96865b001c36986d70da20cb404485110e9f136426e802317150cb619682dd17b615bc0e1824d00fa016436786d11832339c08380ed09fa02fc38e871f0e421f743ef87d90e1a1e4c39a87550f021d340b38be519ce03b406780c90a2a33542408b4b13b60a22196c56f038601f436986d1065a1d3c044851100461372426c2a910992f6e031824d000e1b4c36b86d10e9e0b745ed80890a22136426e8b8b81ba10545c584f497b715bc0e1807d00b21b3c3688ce701da13f405f871d0e421f743ec87930f021d345ed8be58d021a1434385eb17ca3354521854d18cd2f9627e80ed00b21204297858b08c12f6e03e856f19ce03b40e1805909fa02fc38f87df0eaa1cd438e87dd0f261c340318007019e032428a8cd509022d2c14489db02ce2e9608081449697016487c49db831a1b5c15289db014e02b402784ec93b7339c27e86cf0dae1b542788ba9011a27b42c685288e9f15bc0e1807d065a23040adc15b15e90cb636886d519ce31fc27e808712be0a8c09c82130e9d09360b1815f02ca0cb41268b4b05f2276c65f4b4b97e2001c36786d513b632fc1f383e915da30e48138cac84a71a1c186424d849a01f436986d11696022428884d909ba137c2058ba505a20be465e825307852e9636b86d116960224369851109b2137420a84f50046001c06e8b8b81f225725a5c24d0ade0cb40b2815f000e1b3c36a8c1919760be41f383e915da30bc8138ca8849b15bc36986d10daa0e0c1268021003a008c06980d505463dfa196c16502c60cb44ed8957197d277e67b807d09f2277c6438a0d85b6414a4efccf709f201f436886d5010e0a7c4ac831d193d276e03e86d10daa0e0c643808712be0bcc46082a318d633ac109821d05c2314c01c8cf700b21b3c36880ed09f2403c05f85eb0e3e1a143ef85150dfa434466e432d8daa018c12689db07860be400386cf07ce0d5c2b786d30dae1b444ad80890a22136426e80dd0d0210541968ff109e9276e2b78063049a1b4c368895b0112144426c84dd09be102c4ed82d105f2195465e49db8dae1b442b7895b01121b4c28884d909ba105427a8063000e1b3c34080dd01f21a824adccbb06ae32a2126c56f02c601f436886d507060934145808712be0bcc15182130e9e230636a80870da20bcc151802f0da6144426e474f80b21b3c3688cd519ce319c28a80ed09fa0b8439bc6850e5717ac807424d8706058c0adc15b0a0e15bc03e80070da61b5c36881390112144426c84dd09be00bc205841509ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea43c987810f9e24843e48c91078632f4145c28b0d1a284c32d492182b644a403e81c3012a2d6c32b83c516c20b7c02c80bf0e421f643c0871d0fba1e4c1748921124a1b443698fbb0d9e1b548108a19140e284e04480590da61b4424089f50c8e333a4fac4810112016436986d113e9248603e81c305be057c4908925997a0d54655492185d2016405f871d0fba1d0436886d31f76001c4928059017e1c743ee87410f261c843ec878105d2284c04486d30da2120449086cb199f14bc295858b09be117420584da8d971a8c36786d10c8e2a345ab8b4315b20d542b086ca9427001c36786d50b1a408465e83e713f20fa40fa43c5838601f41c186d10da63eec1e280ed19fa1b8450980ed0da21b4c7dd8cd9154b17b467c4a138d561a8c36786d5199d0f1616e83c493eb2f6c230840b0b1626f68b884da8edb1a3c68543c5a252016405f87250f521f3c36886d31f761b3c36b86d5078a1b8450c876d0c8e1a6450d476d8cba1a1c67943c5a252016405f87230f9a1db439087d90f021c743ee87930da21b4c7dd8ce319fa0a2c1e2492189020c2a32bc09516b6056c4908657137a03ac0768cbd05d6326a4dec15b16b60254490865701121b4c36880db09ba105420582d12252070c03e8059017e1c843ec8781137a056c5b08059078631848ad8cb48caf022436986d101b6137420a840b05a21a8c7dd86ab0c0e0a0489481c300fa016436786d5076a0e0c17d8657017e03b45528cfd0dc2456450946578d461aac30386cf0da21b5432b86e11426286432383191435195e39087d90f021a8c3558607225201646378ce319a6195c23d859108b9248649089f5204b03a407580ed197a326c4fcd035186527d604a815b12421b443698b5b1f7627d44fc912900fa070c5b082df00b202fc39087d90e9a24ec04c8c6093f3026465b49f582b644a403e81c3012a24845b082df00b202fc39087d90e9a1e0438e87dd0f261a8c36886d316b63eec35586070d9e1b544fa902113f2284c50c8647204a281e65b9035185a17145035025890217cc8468c61206a306a4fcc07d03860b7c02c80bf02be27e47d950218da21b4c7dd80070d9e1b541458ff7996e0f9c1fa8ca693eb27d466c49f98e3a1f743a0800713f2249665b8925206a16d46164fb3800e1b3c36a892398c2248c1f349f98e421f643a682df22b927d616f8059127631a2492c6cf0daa32dc1f3903507d207d4616492182b62d6c04a81c300fa0e0c492892093e703e427a49258dc21b3c36a86d114321a8c3698fbb0d56181c509864714361b5c34c4921924203b467e492198de0b7435186d10da63eec35586072252016405f871d0e421f743ec87930f021b443698fbb19c644a432b8cfd05170164240828a8caf1b3c36a8a130cab17c4685428b81121b4c36885910b1a1174294840b09be136a04ac6d102b644a40e1807d000e1b3c36a809516c21954877828b18ee0bd41f387c9125a0d6c1f4903517be307c083854f15da0bfc0af89f50cae27e232ac15b012a2d845ad80892252070c03e86d30da2195449080db05a20bc417384dd0786318464884150be603ac4f98cb4924319540ad8b6116b6001c36786d5125a248445e82d905c60f9c62d892387ea317a490c6d30da2022436a82a3005e136c26f829f054a1a8c7dd86ab0c0e44a40e1807d00b21b5c05f871d0fba1c543c989291f6613ac88180a50d3a24942c68921124614b463485f319b1248636886490c9a434c0af89208cab025436886d316b63eec0ad9129038601f402c8c8d18b231dc1718655125a43147fb465582b6323462c82e305162d6c04486d30da2036c26c84dd09be102c32a4ff78e5a423c5ef835718e902565ad808902b644a40e1807d00b21b4c368809501b60b4426e84151fee43bc174828b18f231cc01d847b01d641b27fbcb5b01121b4c368809501b6137401782d10daa3fdc17382a1204203ac0768c9aa043056c35186d10da62d6c7dd86ab0c0e022426e841509b244a40e1807d00b202fc38e87dd0e1a318c37089249ff317cc44c49258d9e1b5c36886d509ea1a74052892502be286450986471435249636786d11249318e02c8ce318c6334a7fbcb5b01121b4c368809501b6137420584d909be0b4414586558caa320204ac92d1fe202527f9c6d10da63eec36b869919e53fc68778b529f0317b4644492d81d603840768c811936440c5d6409582b60ed445e86a30da21b4c5ad8fbb0d56181c0449129038601f402c86cf0dae1b5405f871d0fba1c547c086e116a60a7c15182a5005e136c26f809502be2864509864714361a748818fb3125300d4049409589be0a9402c80bf0e3a1f7438a86a30d56181c36786d70da202547d99103014a1a74492c92d1252191c4924fb3975a2e5c5d384811f0717cc1854f81811201f400386d30da21b54646829f05460a94017821d09b6315c26f903d0072024c5da4f7f8bda33b2679c6cf0da21b5450c86ab0d46286c3238ccf8bfa284a5adc56f16b5281e2da8a06998b05846334c9d80b21b4436a808712be0a8c6338021005e084c10e82e3189e02fc01c871d201e1f742f58c9d2151314e1aa8ca882c30164804415b8da61b440ad816101123eec28884d909ba337426f840b082a333c01d847b18a633da3abc8150ead314e03e805901da13ec62982d105f2) (ReplayFast.packedGroup 6 0x143c27b8b9900222e5a3cac0950a2e2d8428784f718fe319c008c2e300211bf601a84e301221c5c3ef8795057102d604a80070dfa03b405a89e0999b1d8c61649e18b1242fa252c51319b102d604a86fd01d203840768bad010603ac64d90270706037c00380690da61aac35186cf0da21b5422b80b50b564164552903d19fa181c26c8c3318d213ac2df85f3199a12944f0505980ca0ba406e40b5812a143c05a503d88ae2a94492cce719fa183c4925027975a1e0c6404aa58d561a8c36786d1204d02d637e80ed01c203ac05a809500b233cc6738c9b175a10443c18c81042e1f7c3bf903d154a117a81ec0ed2057121c67c42178e6a1d543c48216924b115c35586a30da21b544928c689997022436986d10a1e137420a8cca999b121423d8ccc99970b7402c8c69199600ec23d806f0e1a1f743a490088dfb1b4c04a86cf000e40ec37e49f381121b4c36884dd082a008c26c86d705d227cc06e46fd812a001c36986cf0dfa13dc2d74a4385ee290a7f5c3eb13a52d3e35586a30d9e1b4417686850ec6180a37ec6fd05ba070404a807d000e016436986cf017e1c7c3ef87350eaa1e245a7902b042e3faa815cb4f012a001c36986cf200a16ba62ac6d30d9e001c2d585b105ee315466fc2e90d9e1b442858a430d021a1c297849919bd405602c872a82b7070403e815a8e6f016436786d10e6d4016289851719c53dfe2408ce6969f1bf416e807d0382016405f871f0fbe1cd43aa8789200a085c673848100fa070402c80bf0e421f643c0871d0fba1c3425d8f7f17b512ee02c800500dd0a362d8852e842f0e0c16e81c100fa1b4436a84b70c1e12ec147883d051a137c0058217054a059c0c6808d16922d3c02680aea00b025436786d70da240ac80a900519de145c81bc2f720e9405637e82dd00fa070402c80bf0e421f643a6901518ce15342f88ceca0571bf416e807d0382016405f871d0fba1e4c04a80070da61b3c368902b05d2401467785170d0216ac3438ce70b62455a802c6fd05ba01f40e08059017e1c7c3ef87550e3a1f743c9870d0706025400386d30d9e1b4436a900509020ae426f84b309c600cc41e828d0b5e0a94064851701562ed2815c457012a1aac35186cf0da240546778517204f0bb487150158dfa0b7403e81c100b202fc38f87df0eaa1c743ee87930706025480280070da61b3c15c84b3051e16bc10c851718dd401600386d30d9e16bc679c51719f90ae636986cf09020ae429446fd812a33cc37e4fa189f63202679c6d30d9e001c81d46fd812a001c4ab8fa119e60b940e0809500fa001c02c86d30d9e02fc39087d90f021bf48778c7f172a40127c0c007207d2e568778c811f02277a37eccf3012a408437e8b949fd73fac66a4b95812a070403e8b95189b001c36986cf1fd631925cac2e500b202fc00386d30d9e405404386d10daa0a8c10987210fb21d341728059049d1bf617281c1045f01f402c80bf000e1b4c36786fd202a021c38e87dd0e8e1b4436a829f05460a94109821d045e310237ec08700b2001c36986cf0da21b542f985af01b60a8c0aec213201d0046043807d00b202fc04a80070da21b5417390d70f060a7c15182a5042600443b18cd50e3e1f7c37e871d0fba1c5403e8059189a2e9c01c815c802301f402c80bf0e3e1f7c37e871d0fba1c545ca8039189e319c5cb84110021313e02c8a06972b1c7c3ef86fd0e3a1f7438a807d00b2313c5ca8411006a0046008808ea0430b9403e81c100b202fc39087d90f02001c36986cf18fe31647f990059fd631ea7f9c5f313be3202679c09512ae001c6798fa18ec64332679cc8d010e257c1da88bd038201f400380590da61b3c05f871d0fba1c346678feb19c5333e667848119f9333e043800700b21b4c36786d10daa01bc01a80390b5e2ed462b80db21692d7e39087d90e9a3234043895f18de0ed445e8059212608541274b5b96b6335427c8cd896b7140427d8ce694370b5c1708c5a94271b3c36b86d105e641d24fcc0590da21b546328c7b010e0bcc80249578da61b3c00383068cb71b4c36783078a2e16ba0adc10705fd025636986d102b6025432d8fbb19ba0c1c4fc830b197e255c32bcd070cae0b7c284807d00b20864503c5f3201d0c2e4fc807d03820e0c185492d8d9e1b5c36886d50d1a1a7450d865314290c2e36886d31f76281c6838cdd0a120b7c02c80bf0e3a1f7439087d90f021c7c3ef87550f2633dc1858bdb0bda340a185c2df01121b4c368840b001e136c14784df1fe61924295430782b6025468386d10da6196c7dd8cdd0a12022403e8c8712be31ac17185f3125a0c1c65f81c1061524b604a8c8701d624b41738c9e8617281c36886d31f760c2c66e4a078da21b4c7dd8cdd090233da4fcc0ed19ed249630389218be6283a3c1c2e72205196e04a8b5f19d5195e7d08c6a8963001c36786d505d61e0c1f3430780fa001c02c86cf0da21b54043895f05e2405c63582a307ce0a94171821307d2093c3a887490f521f74392875d017e0c1c0db8c9f206a30e21e2c3c50d16340a1e2c08705ca02fc39087d90e9a1b4436a9001054a0a84109824e82bb24a404784b100230574008409582b62d6c04a8657078a196c07480ed197a27e43e4465b812a056c5ad8657078a2d8416f9129038601f402c80bf0e3a1c8439287dd0fb2)) (q (ReplayFast.packedGroup 6 0x43cc6434ba78e3a1f7438684ba953b0ffc103492981b6033c00886d30d561a8c36786d10daa337467186070dc2281458b8b130706191c63d8a0916351e1e0e084f701b6033c03e86d10daa144428a8cd518ca0b8405f871d0e3e1f743ef87150e6a1d543c485950972001425b865598f61e0c14f8ba7054a024a2cac2e10192033c03e84df09c2138c6638ba70f06013c63d9143015504e6008807d00b21b4c35586a30d9e1b4422b84fb090204e455288bd0c0e165465f8c6116c2070c2f980bf16262c3c38e87210c921f743ec87930f0214bc2c787868b2b115c09c8aa5117a120427d801100fa056400380590da61b440e080bf0e3e1c8439187df0fb21f3439a87810f4e1e1c49480ff0caa022426e8023005a037417381450b29195639087d90f021c7c3ef87890d46115c355860709f6004403e8a9d17b6195485485f309722bfe87984e318b21e0c5cb46558e421f643c084fb00221a8c22b86ab0c0e2a745ed865518dd2a7636986cf0822116c6758cef0dc22c4a494c05909f6120422b8aa50e421f643c087870e3e1f7c3c487350e3a1f743c9870d03821a8c355860700221b4c36786d1137a24a404484d909ba137c205852b21662f6a494c5c5090213ec22b801100fa24a45ed90a90be612fc6358c1b0c8e42324dec5c500221b4c36a8d07187e2d7c2da91529253004403e80590da60014006841108b601b40b48c2f03ce2bfa3c3c45708ba11842058411124642a46774139890213ec22b801100fa016436986ab0d461b3c3688139197e31840e1878716c222f430385f3017e2c4c587871d0e4219243ee87d90f261e04297858f08c11e1e27d801100fa01642888cbb08221e1c4ef85f119811e1e3bf87810fbe1f643c48721097202fc27182db17461e0c63b4139890213ec22b807d000e01640e08139117a146405f871d0e3e1f743ef87930e6a1e1c4948a9d01aa033c36986d1028a1c6c01685b113792a7606a8011000e30aa494c07d0382016405f87230f9a1e9c38f87df0e6a036c067801102b21b4436a859508d2256c151854f0426313c5ee47878e421f643c0871f0fbe1cd438e87dd0f261c340e080c9019e120427d801100fa001c02c86d30da21174230840b000a003426d806d02da05a426f8383031a14a45af85b103ce17cc1048c1a8273070406d80d5019e13ec03e800700b21b4436a81390f0e02fc16e82e118d631642a782a317ba00ac0a24787953a144406d848109f6001c36786d10e3a1c7c39087dd0fbe1f643c987350f0202d45ed85eb0cfa1a1c29785b10e37032435786a3041e0ffc1b141398a22070406d80cf090213ec03e80590da21b545f980bf05ba0b8409c8c5908221e0c14f845d172e0a943c384e30e3624a25f9c0590e3e1c843ef87d90e6a1e0405a845c953b14440e084fb002201f402c86d30dae17145f980bf05ba0b8409c8c6b18b2306c3c185b509e22e5c2718a9c97e7144406a848109f6004400380590e3e1c843ef87d90e6a1e0405a845d17b630ac5f985f118d6153c5ee4bf39a06153c5f94c5381aa30ae0a281c101b6033c03e86d10daa00ac0808109054605b40b48383185502d60e0801100fa0034208816d070604e2008c0b5204a0042508c0bf210604fa4f6c6cf0dae1b4404ac2f920e9004604a86d30d9e001c00885ae93d305640db8b3506b630a2491c6d30da21b2e04484dc881b1a1c36786d10daa286432689e6802302d404a85130a2e004465b8099000e1b3c06d86d5016a02542898ff7002302d404a8517002232f404c80070d9e036c36a80b5002232f40b2c3e707ea32aa008c0b5012a145c0b280110f922d5a008c0950a2e1b5c0b2869d16c2004416f84810a1e144c27b807d02b2016435586a30d9e1b4436a8607081a183c14680bf02c6279c50c864d142910360038059192e42a4206428d8e421f643c0871d0fba1e4c24086d30d9e277c2f98c5b0b4a1a341464165816a0254287892302ca314c65d416582ca025428b8b610022144c36786d70da21b543078a190d96283c326869914291b2e35586a30bf9059649180950a1e036c05a80070d9e1b540af81650d9632ec1f3903506b60fa46178aed17d51b2e27b807d016a025428b8b6100220b7c02c8163017e1c843ec87810e3a1f743c9892309021b4c36789df0b4a16c4297864d0d95248e05a80950022143c06d80070d9e1b544f4892319760f9c1fa8ca89247025428b86a30a261aac30380b516c2036c00386cf0da21b543078a0f0be6248a4f4c0b5012a145c5b0801105be13dc06d807d00b2058c05f87210fb21d3449d8fb28023025428b80b5002227a487787c918ed27a604a85170dae004434e848116c2144c27b81590d561a8c3038795045e058c4f385f3125a316a4f3c6d521a62842117c2d9045d2786346900085b30b641718c5a8f2b01640348c7318b217cc85b4011816a0044877905b18ed004605a80950a2e2d84287851309ee036c067807d000e016435586a30c0e1e544f389e100221e0c63b8c59206a0b8c7f98b290e11004605a8ba3002240d40db8b9293c31b5c04584e309e227824f3c6cf0da21b5463f90a919760a7c86983e7064628424f0c6cf0da21b544f489ed0ca6279a3cac0b5012a13dc06d807d000e1b3c36a816302be1e5437e80110f0631dc1f383f518e9004604a851716c2) (q (ReplayFast.packedGroup 6 0xf9c1fa90350caa06dc6124655845a00145b086d505d6001c36783e707ea317c03e805905c63fe2116c0070d9e001417586d507ce0fd46558005206a145c2ca85150daa0bac00386cf07ce0fd41168ca68b2b070c0db8c38845b001436a82eb000e1b3c1f383f518be145c00286d505d6001c36783e707ea08b4656425785b64022116c0050a22033c36a82eb000e1b3c1f383f500fa08b416d85951952104412b89de8b2b1b3c36886d50bd617c433e8323053e322212bc6d505d6001c36783e707ea004403e877f0fbe1e2425c84e318ea1e0c5d0422d8902016405f871d0e421f743ec87930f021d341168bdb001e095a116d03505d61b3c36885eb0be219f461e8687211900160028cbd000a004400386d30d9e08b427b85af09ee1b4c36884a52252341c284850514b2220a252c4f70da61b445528fbb22be33da116c22d000a3e0400886d30d561a8c36786d10daa033c06d85130a2e143c67984a518d2339c30385f3161e27f4589860f077619248108a3f16220c8c14f422d800a31a40e0807d000a08b42ca80110da61b3c36886d50caa3eec67e872b070627fc49e8a048e571b443698fbb08ae070403e8cf70e562bd41738c9c8e57019c00880070da61b3c37088850e5603741738c808e57056436c80f901fe409c61981af0322245a32ac011000e1b4c35586a30d9e1b4436a860711062d842f98877161e27f458983830dc219246438bb31621165600386cf0da22a94176868100ce3ecc6348c8105c2086439b422d83820014008807d00b21b4c36786d10daa033c06d8595117a02fc38e87dd0e8e33dc67e86e1140a0e0c640902721ae0a8c14f803518a2084c152822c8b2b0704002807d00b2144428a8ce718d2336420882e1017e1c843ec878100e240ac22f40718be233e2002c071000a13dc7c04005800a318403880070da61b3c2d7801100fa144c28b850f196e2d8465d85f30822277c38d877f0fbe1e22002c071000e001427b84fb09fe13e45a78966800b01c400386d30d9e00142d744bb810e0b9c06e42b98112136209cc383106900160e08071002201f402c85130a2e143c45e80bf0e3a1c7c3ee87df0f261e240028c6518ce31bc2088aff0571001603e81c100b202fc38f87df0f121d5438e87dd0e2a143c28980db019e004436886d5027212048028cd50b2a12f425c860f000a195209cc07d0382016405f871f0fbe1e243aa871d0fba1c3435185170d56144c303850f01aa004409c8cd50b2a119e25d84b8827301f40e08059017e1c7c3ef87350022001c36986d502720e0c0b689fd0202041c2f9814517e904e603e81c100b202fc7c18b5e80e3004403e80590da61b4409c84670f0e01c465f8c61196e070c0338fbb19762a7c45e8b61017e1c7438f87dd0fbe1c343c4871b0816003c25d84730e552a7e00386cf0da20bb434086851f6617ac6608c7709320b6c49447878da61b4427e84f9212d01c60e084670272004403e800700b21b4c36786d50f0e22f405f87230f9a1e9c441806700e231ac63786e1140a22142c983830b6a316460d82e7153b03fc06e40718da21b4c7dd807d0382016405f871f0fbe1e2400886cf0daa2a745d38a9f0706281463681c100fa004438f87df0e6a0e0c0b6810100ce001c0a28070953f1c8c3e687a70e3e1f7c3c481c1002201f454f8b5e974f11cc033807d03820164205800f0e571cac2354a9d8da21b4c7dd871f0fbe1e2439a81c1002201f436786d5174e30ac1c18a0502d6063454e8c6da1e6331a54ec007137a2a746594c2b8da21b4c7dd80670e461f343d3871f0fbe1e240e0801100fa001c3678b5f18561b842c98a7b0b6631b41738c9d1f6612e42928b1a98db2bd464284b9093a138463c4a9d81fe2a72441c6d30d561a8c36786d10daa337467186070dc22c4c5028b171106191c1c18b1b18f62ece1738fb28f0f0704008807d000e016436986cf0da21b5455282ed0d021a140338fbb0d0e17ac7d98787176631ac6368c5909320b741c180bf140a1c743ee89f10f26163c2974bb38382004403e800700b21b4c36a82e1017e1c7c3ef8789125212646768c890972138c1c18bb3106a03e406e492980b202fc38e87dd0e1a01bc001900e8f0f070403e8059001a1e1c6358c6d0932316449482dd017d3ece36886d5010e0a7c192c32501b924a6008807d000e1c7438f87dd0fbe1e4c39a852f211a05a42d88c1b031a03fc1044787801e070403e805905c2403a233c46716ad1c6e87984b918ee138c3c18ba288cf13dc09c801100fa016436986cf0da21b540e08787117a02fc38f87230fbe1f343c487a712523eec233895b0e362a7c1c190f3140a331e3708cea953f1b4c36786d718561b842c9852109722a7c57a878309e130ae6758c8709721e0c2718bb08e3704e402c80110f0e13dc03e81c1117a02fc49480070e461f343d3871b08ce11cc39087d90e9a0354205800f08da17ac128495b8e3e1f7c3aa8735038201f44b38b5f096e30aa38dc1c109ee31ac63786e10b2616c42da871b1835119e36886d31f761c7c3ef878900221b3c36b8ba71856256c3708b1714f6119c58986470d322c6a4adc1c109ee036c067801100fa256a615c71f0fbe1e2439a81c109ee0324067801100fa259c5af84b90706137c27084e302d6334c5da818d009e02a24adc95b19d6) (ReplayFast.packedGroup 6 0x19f2258c5110192036c0678481000a01f402c86cf0da2451405f871d016a1f742f587930cfa1a1c297852b0962137c65d8c9109c613848008ba3171632d2019c5110192036c002801100fa001c02c86cf0da231cc63b8c5905ae02fc494871d0e3e2fcc2f587dd0fbe153c33e870d0eba1cd45ef868700de0c246298035006e0a945cc906f17810016003800505d200cc27b8657101a142c5b085050efd203632b84f70a021dfe4f98ce68caf13dc27d84ff09f2259c52189f319a9118636986cf0daa0e0c3708a048617145466c41658a2e33da019cb5d000a001c36986cf006605940e089e9206a08b62d7859482cb05940028033045a0d547c08cac845b059432b8005000e1b3c17486d506b60f9c1aa9035006643bc00886d30da2162423085c516c21cac340831b064621f4142880c82cb00cc00282e900fa001c02c816517ce02fc38e87dd0f2608b4185877f197e1d8c65b477fa1de004400386d30d9e13662d784a58da61b4436a8cdd190e341c7dd838322aa33aa185ca4318aa3372116c07d00b200cc00282e902ca2f9c05f871d0fba1e4c185822d16ad0c2e019800505d243bc0328011000e1b4c36a8a4319be32dc63d85b5070630b441a8a9c82cb00cc00290ef002201f4003805902ca12945db80bf0e3e1f7c3c4830b18ee2d843a389f319750c2e38f87df0f12001487780070da61b3c2d7801100fa341c643830b0e8e33aa252c48108ae001417490ef1f0232fc00880690da61b4436a8c8717ca0e0c26c8cea82cb00cc00290ef002201f402c86d30da205945db80bf0e3e1f7c3c4822d18ee2d843a38cbb011224ca116c033000a0ba487780650022056400386d30d9e1b5411680ff01ba20d444286e1222108b639187cd0f4e162400290ef00221b4c36786d5137a1b845028593070616d460f4165890200cc00282e921de0194008807d000e016436986cf0dae1b443408687045a059461480ff01ba020c0448ba309e232ec1dec4e310c105962c4816514b908b600282e900661b3c36886850bd61a0434390ef00ca004403e800700b21b4c36a822d01fe03740448835110a02d41de80be845b16242408457002201f402c80690da61b4436a85c5094a08b460f80bf070602d426cc83513ba136426e86558856129a252c6d30b6a423443a90188067001487784a5076a40d41aa89e906b600cc0fb8b6108c301f402c8c7505be02fc39087d90e5a2f8c83d814d184907de28a8ca68067129400280070d9e0ba436a835b07ce0fa41da903513d20d54877801100fa0164369803316c2118432a850f0cae0b7c05f871d0e3e1f743ef87410f1216942d88747185e2fac0a681f68e8f1044879414188ba0034208814117d5195e00283551885195632b8c8688c31204008807d00b2162432a82df017e1c843ec8781210e1b4c36786d108c100ce252800506aa145c65684a5000a1b3c1ad8517206a17141da89e921de004403e80590da61b4432a8033017e1cac1438b171602163c572472b8da61b3c36a8a0513f6163c4f840338a221294002835b076a40d44f480590e421f643968033185e2fac0a681070a9e04fa019c7210fb21e0438f87df0f121c743ee870d0902129400280070d9e0ba436a835b07ce0324067801100fa0164368841113be117425c85eb0a9e137c271867d00662e3419180aa8cab17143698c1f17be16d42a78ae0894b195425281c10b2a144c65b44a596ae001487784a5176e01f402c80bf0caa004436986cf0dae1b4436a895b0e361cac1c189ff140a192434c8a008e57321c2898c7a8e3743bc36986cf0daa1b84502838316a51956002865503821caa32ac00521de12945db801100fa016405f86550e3e1f7c3c48747197e2d842878cbb08221c6a3a3c00521de12945db807d00b202fc38f87df0e6a1c743ee870d0caa12040088747070600060b6800100dd1d1e8778c870a1e1c843ec878121de2d7c5ca8c7e8cab129400286550e57099c652446195ca11843298ae88cab01f402c80bf0e3e1f7c39a84570b12146424080cf00221b4c36786d10daa19541c18a05226227740b5816d0dc2334c0c68101020a10545ea84db00a610dc09844a58a2e14542ca84a516b116560e081c3197d129603e80590b2a02fc252865505ba329232ac00521de129463a416583c216d42e281648b2b129424085110a2e001417490ef0d9e1b4438e80b50fba17ac3c9867d0d0e14bc6568511090231d465284b180221b4c36786d517e60e0c2c78a04894b099c002422d98520b7460f41658da61b3c36886d513f62c1c5808287077a31da05ac7210fb21e0438f87df0e6a277c5ed80b519750016003800509ee05941168aa50ec61292116cb612252142485f416589ee13ec81f8786800b059411686d5000a0bac00386cf07ce40d400886d30da240fc2e284b1183631ac2da8b07160221d418d8681160619245b044b1a06a165436a82eb000e1b3c1f386d109622d841948680845b08b40b2c0050daa0bac00386cf02c908b60028007206a195411681b7199a1652116c655000a08b45b086d505d6001c36783e707ea317c36a82eb000e1b3c1f383f509621d8c65344b18e6e40d42e2872b09611cde00386cf05d61b541f383f5206a3092395c07d00b20b8c00886d30d9e1b442da8b071602194c44c4655800a001c36782eb0daa)))) (q (q (ReplayFast.packedGroup 6 0x16417280bf0e4a1ea43e787230f9a1e9c38f87df0f121c743ee870d00221b842c9865d0a4e149423341f7800a021c4af8c5b05ca0704008807d00b21b4c36786d10daa036c28982a3193e084c370900f02832c5c3238b1a801b00cc002800d028202d41aa81f68283001401c89ed00fa016428b851518ca337416a81c312b202fc8288c7a8073325428a89ec801b00cc002800d016a14545ac400d806600e400386d30d9e0504116803300720504002801100fa016436986cf0da2003465b8c611f76284c16a8cbb18ee02fc10c871f202a1f7c342867b0e6a1e2406680c70d0e400415282a9054e2e8c624804d0156029c26f818d097a0a140b5400d800a1b5c350807d00b200cc01c82d7017e1c7c3ef87890e6a1c743ee870d0282004436986cf0da21b5433d840f070600040b68a01001a002c291901509720c12207c6cf006600e40a086d10d020bcc20784991911050603e80590d9e1b4436a80cf01b6145c28a859518ca32dc17080bf0e421f643a681410bd619f43439001054a0a7c8048c7a8283319402c854d13f100e6002807d0d9e1b5c3688c91192a070428a8a13148631cc62d8a1b04324054350867a8067001400886d30d561a8c36786d70da2115c01c869d00661f245b086070962094c62d85f3012b203c58740338066001c36986cf045a00e404a90ef176e004400286d70d3a0b64019848100fa016436986d1017e1c7438f87dd0fbe1e4c3c4814116c231dc346874710fe14ac5e48cba828300e404a90ef176e01f402c80bf0e3e1f7c39a871d0fba1e4c3868011000a1b5c34e82d9006612040038141070600020a0c6d30d9e32343468b1b0a5e1b842d885ab190d025600286d700721a740198457002201f402c86ab0d4622f43038095017e07045b084b11921025622b86a30d56181c45e86d70d3a120400386d30d9e1c7439087dd0fb21c343a685af012a0504258c68d04a5050602c814118dd025622b86a30d56181c36986cf1922316c6518c9f0dc217cc58940398066001436786d70da202540028033016a001c36986cf045a00e205ac6cf0dae1b4481b40398902001403e80590072451405f871d0e3e1c843ee87df0fb21c3439a874d00020e0c8048c608073001401c80b514360b5463040b58066120403e80590d9e1b4405f840f11820bcc89080b4881f01f402c80bf0e421f643a6871d0fba1c3462c814180de000c1274039800a324463988c105e621da019c00500221b4c36b86d1006643bc01c87c90d3a0b640a081c10b2a2d8463b850f0d1a0c3e65d860f162905060088005006643bc01c87c9176e120403e8059017e1c7438f87210fba1f7c3ec870d0e6a1e040a0840f0003004403e805900010b6636986cf0da21b548788ca313fe2814117c6491401050636b869d0da61b3c3688c7718e632343468b1b162a1b843298c8713be143c63f40398066145c01c859506b641fa01cc5110a2e00cc87780db09020014008800700b21b4c36786d10daa00e41f383e906aa0d6c117814105a60a34572828713e10506240800500fa016405f87210fb21e043968141051a32b4187910e851b327c2a78be0845f115c6438c7f17be1044847854f0e66441422e40398a22036c002807d00b21b3c36b86d10072451440640398a2200cc87780db000a01f402c86cf0dae1b4463b8c7305ae2032019c48108ae001400886ab0d461b5c019869d0c0e02f401c81c116c2094c346822f1921094e36986cf0da22c6c58a8653162108be02c8c5b04a617cc3834039800a00cc04c8005006602f401c807d00b202fc22b86a30d56181c36b869d09020b641178c6b18c231bc2878383051a42a44f342d9800a02f4008822f18c21184637422f80fa24a42f98b60817b0b645b040398dae1b6400286d101b6033c36a8159090200cc05e829f05460874167802f08ae01f402c80bf0e3a1f743868793007212c428c822f199d12c624084570da61b4426d84df09d614ac3468c62817b115c35186ab0c0e1b5c34e8795191900e662d904119460854627403381b61204002800700b21b3c36886d50a2e00cc05d81c30b2a31ac64f83e707d200e43978c868073036c06786d10daa0a8c14f8213054a4112019c517000a01f402c8033007231ac64f82d5017e41442584039800a00e414080bd0df3438416d8c5a817b00e400386cf01b61b5401983e707d21444240800500fa016405f87210fb21e043a680bd198a0c3e03e8059017e1c843ec87810e3e1f7c3c4871d0fba1e4c24080110d9e1b4420889df097e17ac33e90a50d0e0a1429785b10e5502f602c8c9708221174647854f06ae2f8201cc6d501b6001c367803307ce0fa428880cf0902001403e80590da202f4151829f0056087415284b10df20b546338c41007201bc38687110fba1f643be876113be0c3c2f591148df3036c06a8005000e016464b9041082200e4037870d0fba1df422e854f028a2f82258c6d101b6033c36a8481000e1b3c1f383e9017a0a7c1528059017e1c843ec874d2006094e067907318b502f602c86cf0da231cc62c82d5017e24a4129871c8067145c240807d006631ac65f82e10df224a2019c51101b6033c240800500fa016436886d5096200cc151821d10ee31846488c4905aa02f243bc00500fa016436786d70da2286c406c0bf016a195e2f5850b8d42) (q (ReplayFast.packedGroup 6 0x1b4406786d3000e00440c5802b05461cc408590950002145c06f877f0bd60932398d1450e6231ca126c73319f232046738c9b00fe09323bfc6cf0dae1b44285477d8a0e01645e08bdf190200dc8ba407182921f2a008c0010a2e037c283851509ee032406d80cf000e016436786d117fe302c6078c13180e0b5c04080710022120405f84df09c2138c2f5871d180a2e3c33e87dd009e02ac3438793054a14bc84690a50b622fdc1f4820e89631b6436986d509611d8600090de8e8f2f7c5768c1e8e87036c06780010622001c36986d10daa33cc2878c0f19ce062c307802b0546320239bd09506d51cce24080ed09ee036c06780590022119c5f58bcd00fe00dc0a488448e0343b4380472fa12a20ea38dc1c517ea2fac388c60f17bd1c2661f904717691c060008b4c8a33000460b8bfb0be6115c35186ab0c0e0b9407684f700b21b3c06f851918261b8444b80bf0e3a1c843ee87d90f261e044fa43bd8da61b5c042808301122e3c27883bd181519762a7916e8c970b8462c45ab8be23052258c085205e062c00f810b09620372283c001000e03a407080ed18662eb48238c0e89b3153c8b78bd0897b00dc0a4806a896303e407f81b2894b40e4386430b8002001c36986d10daa300c63b80850615119e00080070da61b4436a8c0b18fe0c2e855818a81bf07140e48bf1212a304a038c0810902016436786d1002202fc2f5871d0cfa1f743438b4a80230164040870913bd000600080eb01da326c008800101d21cda019cc6116c21b4c35586a30da2181c65b85f3161d00460038011000203ac07080ed00661b4c35586a30d9e1b4436a8c9b197a33f4813838308c227fc5028cf70c1e194c67389fd1f76143c3bf86068067000407680e101d6037c00880070da61b5464d8cbd175a409c1768383010620cc06e800504ce32aa002c51506161b4c35586a30daa31a4038860313f90006002800100660262207c059189500ce002803300021b4436784f705f208b64ed868080030004116430f87d627420a0c5af197d00060a080330002001c36986d1197a0c3c66c8fbb19ce140c85f430f800a00cc27b80b5000214042838ce7199633da0a0c141045908be36986d1212d08b601980010da61b4467e85090a0a33647dd8ce68387427c65141418066001404a8fa115ea140c4ab8c86812b13dc5094033800a00cc04c803302820004002809505a6070c03e8c6906b602d45f7830b02ca041c0df864a8387050404a82d3000e1b3c01986d505f20f9c1f4800100fa016436890090ea21d243d487dd0e4a1d7405f830d03861a1c0b28680812b00cc17c81410002001c36786d507ce0fa402c86d11902021c4af9017054631a4152821305aa4112019c001197a00cc04a8001000a00441c186cf0daa1b4c50286d113fe1b5c34e822f19f907de3458b1a806700cc877800119010256000822d00fa01640a08005006643bc39880bf0e3e1f7c3aa87350e0232f40008005002201f436986d5070620d40b6816b001604140c68289054a0aa41538bd1175a314405a80510192029a019c001197a02540fb800500221b5c1878c6f189a00cc635430f800208b403e805903ee22f400280110da61b3c36b86d10d3a33f444c85eb2166094a04ac00103ee00140088094860b0a841529000812b1a8c35584570c0e1b4c36786d70da231a434e8cfd0be6025458841f7800208b403e8059000a07dc8a280bf0e421f643a6900918d108b60e08cbc83ef000436886d518d2320465e82e1010e0bcc15181c10426404a0a0c001000a326a019c6e10d361b4c36786d1162e1aac3518b1b0c8e00362ff8b128003000427d84ff09f21e1c4ab896680071b4c368909c800300140068099000a1b5c006869d0066004400386d30d9e0504182800321de0c3c00082d909b10006006800321de2edc03e8059002200cc00286d70d3a050418781c1017e1c7c3ef87890eaa1cd438e87dd0e1a056436986d50001000e18280070da61b3c116800d117a050400286d70d3a00cc008807d00b21b4436a800316c23184187868d0962021c2f59001201e0a945a04003801a22f403e8059017e1c743ee875d0282001436b869d00221b4c36786d500061a3458d8a0107760c32001c00d117a01f402c80bf0e3a1f7438680110066001436b869d028207dc033830518de000c0378473091a1d0c66940038006404a182c141000a1b5c006869d0066004418290ef176e0c3c0e0840e861f1b4c3688b61196e31dc3468fbb061d103e03e8059017e1c7c3ef87890eaa1cd438e87dd0e1a43bc00286d7001a1a74019801102b21b4c36a840f0a26129438d8000881f1b4c36a8ce318f61a341c18a00860b050400286d7001a1a74019801103ee144c2ca86d10da60044019800d000a1b5c34e814103ee3eec45e80db019e01f402c86d5060a2d8465d868d162a400430782a5053e31da182c0110066003400286d70d3a07dc28980db019e1b4436a83050546084c8098c6f05b231aa182c07d00b202fc38f87df0f121d5439a871d0fba1c3400286d7001a1a74019801102b21b4c36a84a505b200064b38c8d222212dc0008a010a4612e216cc6d30d9e1a343708b1a83ef1aac3518ce30c0e12c20a0c0050dae003434e803300221b4c36786d11922325465182d91f76325c0fb8f81193e1b840a081c100fa) (ReplayFast.packedGroup 6 0x404015902f031a425400180590d9e1b441f3823105460fa40c3874700fe02fc38e87210fba1f643a0872d03e204f45ec4011801200045ff8c0b17f6004427c8c0e8023000460580810006016405f89590e42413c5fe40098006000400386af0d461b3c36a82eb07ce0fd437d83668007000400380590da61b4436a87010006300c6488753010a42540c580b1005600b4080810b001232ec7dd84dd09b632dc06d84f70a22143c26f830b05462edc5b08cbf00fe071c20580be80130004001875318061b4c36a8085000e062c0858bc702921c0405890fb062202040048c6121de31dc398860f16c200448a381c7197e01c628b80b4802313dc2808a43196d0026040800100061d4c60186d30daa0214003818b02162f1c0a4902f031a1c0405890fb0f961c3c3ef8717001206e46148cbd208e2e8c271809080131c040018c9100021d4c60186d30daa0214003818b02162f1c0a480b10f961c343ee871d05aa020402c86cf017e13dc281814080071c0400080070da61b3c008800900ca43bc398830500e21b443698fbb011212bc000800700b21b3c36b86d503be259c0018c0715ea03ac0c5807f005a137426d84f70a1e137c05f8cd90d3a08bc38e868d05b21b843ee8af90f26162c29641df8da21b4c044800700b21b54196828b205e062c058802d0202042c26e84db09ee143c26f81df051a102c05f807f00f62f7c6438b99208e21ba205c0590e3a1c843ee87d90f261cb42058bef09b233da205c4810d1a14aa146c059191a2fd45ea8cfd00fe00dc0a4889c83bf063400083110d9e327c5f0828d178631cc6518c9b0dc2077c01b814900fe12041429085129602945ce428b8002001c02c86d30d9e2ffc5eb9077182e03ac28480bf0e3a1c8439287dd0fb21ea43c987810f9e0a2c491840b082a301423d845d0a9e16bc609432d8002001c02c909517fe41dc60b80eb0a1202fc38e87210e4a1f743ec87a90f261e043e7828b124600b40a2428b8002305c2848bff01d61b5c2878c0f0d3a304c14582d8860b144405a40098da6004400080070d9e0024038d03b01bd00263808a1b0da21b4c0088fbb011212bc00080070daa00240018c0718ca03ac84a818b02161cca004c70100221abc351873714360584257800100b2305c5ff8bfb218e1424075913b00e2248c20a8c0508f624a4383800904a101c60008c170a1212bc8638bfb0da21b4c7dd86a30d56181c2878071181e146443c41618da21b4c7dd8001000e016428888c1124600b420a8fef180a2ffc6038bfb17fa00ec23d80eb00de1c343ee87490b561532008c001062200440b090ef0ec2425438d801102c243bc3b086d30daa0214003818b02161c04058909520fa0164367830517d62f3463f8037029201fc81480bf09ee44a42d78cea860b00440b090ef0ec21b4c36a8085000e062c08587010162425483e80590d9e020418280bf09ee140c2829006860b000418890ef0e22016438e87dd0e1a0c1430784bd17810c1638e87dd0e1a016425e8bd482c3004445e870102c21cbc0008007182e1d845ff8c0b180e2fec0408505060a1d8c06f430581d6021c000831100b21b4436a80bf0e421f643a68899049e191c109830482c300443808001062205848778761212a02c4126871b0ec21b4c36a8085000e062c085909520fa115c8668059065a11a463f8beb179a01fc01b8149017e1c743ee870d1efe01b2234c6d3000e1b3c2d7907d00b2020405f871d0fba1d0438680010622425438886d30daa0214003818b021640bc0c687430efa1bf430790e70e120fac0f8432d8ec21b4c36a8085000e062c0858101212a115c8668001062201641968081017e1c843ec872d0e221974307846922de2f5232ec0591782197464347118e222fd2196c05918fe2fac5e68ceb00fe05242a78a10849b325c639860f194505860088701117a1cbc22b86a30d56181c86680010d9e1b5c60b8bff18162fec2f981610d3a303c4f3868d077e2cea0b0c5f3010200045ff80eb127e3052038c0870002016436886d501b60a8c109900f04a2037c38384810e8500463808011016a00440b08011000e1b4c36785af0e0200441268085212a001c05886d30daa062c085895d05e6286c02c807118b244cc5ee8bbf18d601fc0a4907120cd01c6380801100e209340429095000e02c436986d50316007c085895d05e600b450d832d0e6611c43a7821900fe01642f590150a9a140c3a88bf117a61ea40a487128e672fa43998bca865b2f043998bde849b286c00080070da61b3c6058bfb0b5e00045098bfd01022ffc075805901be304c87b905280e3004438080b500220cb484a81610e0202c436986d5010a001c0c5810b14360934179807118ce1d3e5f58bcd0e67052480f41618002001c36986cf0b5e037a058c00701d203ac853874e80e314040408a1b0da61b5404280070316042c080909500b202fc38e87210fba1f64386872d0e9a01c40b08bdd177e02c48b740718da61b5404280070316042c84a8bc117be01c462c432d80221c040008c0b016a1c040008bff000e1b4c36785af00022fec04082d701be304c1968c14849b115c87240118e02000400380590da61b4436a80cf01b613dc28b85150a0e037c0089095031600ac08582a30e62093466a8be91796020401b814920cd093638086d501b6))) (q (ReplayFast.packedGroup 6 0x2e0c5b883830e55001600080048007000c000800a8007000c0008160800701f400386d500061b4404382e7053e0a943c190d7038202ec0008b7d00022e242828b6f00ba04e2003c001000e000c0a08515000202c40b0c0bb16ed050636a86d1010e0b9c15180210d9e3ecc34040b180fa02c43688003010e0b9c36a829f054a1e0c86b8c9316b602ec0008b7d027300045b78b7f16da2d8c170803f09c6039c019d0db0125000e35586a30da21b5400180b121be07042ca8cbb18c231dc5b087630c1e181c65b80330be6058c50740b18272300c05880de82731654058c763016100160028b7680071abc351800306d500161398ca48007000c00290de802300446834101862e037205bc31901b900462e280b719f9001600180110176001205bc6d30daa0e0c23089fb0b6a30fa002c0010da61aac35186d10daa2dbc5bb8b7d17120e0c30789ff1ef61d8c303892116f5000e008806300020bb400180ff000a2a9406e876301762da400086d30daa3dec09c8b76800b0004002800781762da2002c5170002001c00280bb1705001e00080bb16f900160018011000e41dc00287df0e9602ec05b40bd8c0619f205dc6af0d4609cc1b140b78a2a324c000900916dd00162b785150a2e13dc06780ff0f1202cc0028cbd196e104425c84df09c613845d18cb5008602ac7c4831d0b82083a002c4f70a2e02cc3c487550e6a15bc07f8383096e0014004816b09720a940c684e321aa2d22059c001168d000e1768063000e000436b80b30622302c5b48c0f17ee03f40788003154a03743b18083077a171460984f1096616d443140b385da004400390770d9e1b440598aa50d0a1d8c2f580b718d633ac61c8cf700ba086427c80f1201d02de3b185c508ae0bb403180010daa02dc7bd83c30ade03f41c18ce7185e20dc06e40b78ec61714176806300021b4c395838316ee32f461480fd0b6a21d406e40b38022001c28b8003016602e405b8c3901e2059205ccce701e230ba05bc3830b8a15bc39540b3997a03c4614403980022dac0788b7e802300045b8827318e9001e00382dd05b63182003c64b18ed000e28a8c930a2e13dc83b80bf000e000a005cb6904e63002003c4f70a2a324c05f87210fb21d3406782ed000e23c45fd40078d5e1a8c003836280130024144400789ee145464980bf0e421f643a6871f0fbe1cd428b8001000e0e0c0048273049e2dba004c00b043205b4633856f18d5001e000827316ed000e38f87df0e6a31dc63f8bfd190e15bc62940018d9e1b5400380030022002417a83e707d20d6c0008039206a2cd405b850f096100e60008009017a000a000c00300723f9c004800300021f240038039010a0bd4032902f0daa1b3c1f386d906aa10240ff80dd0a2e0d6c0088be1038e327a000c0390006002400386cf0daa0bd41ad83e707d243bc81a84b1000202dc28b8b608073000c004835b21de004459a90810ec240d403840098006001c36986cf0da21b540048089007242540c5802d09ba036c28783e704620fa405b4039807200260598009000602e404c4001802200041888b290c1e2d4205cc003000e425436986cf0daa0be41f3823107d20c1c05bc6d30daa0214003818b020240bc0c69095002202dc57681c7187102de5ec81bd17e102ce0048011016602ec0018001000e016436786d10daa2fec5ff80b7010e405c17882a3054a0f9c1099054816f00046058011016602ec00180070d9e1b4436a876117fa0be41f383e9081e02e434387510d0219f43d485150bd61e1460789df180d02c628b8aa48023000c0088507016e02c405ec3050f9102c600180110a0e02dc00386cf0daa0bd41ad83e707d243bc04486d3206a02c4817818b03e212c40c681010a221d1c16f8b608163000c28380b1016f004404480070da61b4436a8009016e062c01684dd01b613dc28880bd028102de00880398012000c0008bfb17fe0b540b080988023141c0018011000e1b3c36a82f506b60d541f390ef0db2077c117902f209a06340c387c90812411c1438fe7016e000c0008311178631cc5ce8039193600dc0a4828309024212143cbe105a62f7a0c3c6d30daa08bc042800703160404817818d0006413436783e707d2000418886d9206a12c40c3874703660b7c143828316c222e44568517014a0c8c2e288b7117e253c45d422f8daa000c00386cf07ce000418886d10ec22ff4169828705062ffc81a822f0d020c6c1918808845f303c5fb8bd70daa145c28a8c130b8a450460341df8006004400386cf0daa0bd41aa83e700ca016436c86d303be0214817818b209a04040f8840903fe037427b822f017e01fc0408466845f000c1aa80590e421f64396822f177a04f2117c00306aa000438241f18da61b54042800703160404817818d0006413436782f506b60f9c1f490ef00ca016481a84b1030e1d1c06484f700fe40c405f8bbb006e40a20efc003002202c61aa80011801004600186af0d4600440ef90950162415c1fa836683bf03ac0748003000225b45fb40118006001c36986af0d461b3c36886d500220b441f383e903be021484a902f031608c41b3818d005604041fa82a30df21d1a0efc6d50006001c36782d107ce00045fd82d512a22ffa008c0090006026400884f7000600244f640118006004487a81418da61b5404280070316) (q (ReplayFast.packedGroup 6 0x1b3c2b786e1148e23940f781ed0b2602fc40887a680671b640018405000a286c0e0807d0d561a8c36b82fb0066025405e806102c2020c07a80dd09ee144c34e8c930c0e05ac1c18163037a1c7c3ef8755030e086410b8c6e830f1b54147860f187e0fac3b689d482d7323460f8c8107d605963468a5282c3000c00286d9080a00cc36b86d505962d4c1178003000a00cc5a980950da61b3c2d7821900ba0e0c50d81c100fa13dc28981610fbe1c7c0b28163924a33620b0c38300fa1d5410b828905522ed205ec0010da21b545c48b7116d6183c1c18fea812b000c00286d9080a00240b58007143605840088c6a8067286c36786d10daa093462d8c7321e2070c651883914321b8410b8c9f0fbe1d2c3b1893b1929001600186d90dae1b4436a8005010e0bcc14f82a300420874167803301ee025401986af0d46058a04ac0dd0a2a1aac35186cf0dae1b4435080bc8067001436a82f30da2021c14f82a50006286c0e0807d0066319c64b8c2f00ba0fac0778095200500ce00186d1000a0bcc367803301b208b2019c6d70db21b4404382f30daa0a7c151821d059e084c01082a51436070403e8001012a00cc28b80dd01ea0a0c5b940338db2101450d81c100fa1b4c0c5828301ea037428a85c51926061c6348c1b006631aa0c3c07d0382286c0c387210fb21d3436786d70da2195c128428380022dbc5b5830300ba0fac801418b8da61b3c36a8c23193e15bc2e28c9b0b6a28ec4fd83bb160d001636886cf000a036406b818b0d0108c60ed836a845f306c4268b968317000c4ed40098db2000c20280b0800b000c50d81c100fa000436c86d7000a2df46338c7f00ba08641c1822f0462002428b818b058e09c465440098706319c02e8c971436070403e8ceb00121f7c38f8ce702cf03cc27e80be801300045be80fb00fa1cd43aa8009054a4354874818d02ce2f32118cc7f192e00045be86d90dae1b541658ba90552039414487550fbe1c7c05f8ce709e213ec49b8cd50a36139c49a849f199108be63f8383192e1b6436986cf080a30bc1f5830703e31b4c36a89d10d9e275c4e78cea83bf1c8c05f416b8db21b5c36a82cb035e05ac1c181df03e215bc61c884d176107c636986d513a224e41f582a91725077e36986d518462e7464f81910ade24020b5c6d318e62e6460f8c8703220fac2b78904800f000436986d516e22dcc5b58f7b07060c3a002c0030db21b5c002800718b20e0c0b581df0a2e07c40c582c704e2317a0f8cc5b18b231a436c86d70daa0b2c2788b9709c60aa449b41df98b20e0c0ef8c6a82d7001c62c83830006316c36c86d30d9e1b542028c1b07d627442b7830718d5001e0018005000e196c0b541bd89f219620c5c043010603ec03086ab0d461b3c36b86d1015613b403b849f0d42180c33d416b80ba286c0e0816b03160e0c10c81df19ee13e40de41df82d6010c04180fb0db21b5c2b781b504e20b1c05584ed1f12170439541bd81f601f464f80f3017e1c7c3ef87350eaa0a2415290d521d206345e98167820a059a0c5c043010603ec0308a1b038201f436c86d718e6321c64080f30a0602fc0da871d04e21f7403b82c70f2611cc0558c8909be1a3c295416b8db21b4c36b86d5059613c40b58383037a062c64d8cf7055215bc49c41bd8db21b5c16586d30daa2e745d8856f1272224c13881b58d5e1a8c1b1418b8da61b54271893713ca0aa42b78c9e82d71b6436b82cb0da61abc3518c731732321c640856f09c62514449827106c5001e001800514361b6436986cf080a001c183816181ea01740e0807d01620e0c10c81870e3e1f7c39a875505120a9486a8161031a05ac0b381071831061e0b28c9b186633dc077911e82cb13e405f80f301e2308a0b0c0f500c21b6486a9099035902c62e286d318e6307c6438c8100670fac2b785b51475001e36c8003080a1b4c36786d709e206bc18386d90dae0b2c36986d50b8a001c1c180b10ade24044f289fb13a224e404681eb1725001e2e28c731732307c6438c8109c60fac2da8a2a800b286c0e0807d00022dbc5bf8b7116e6017407984f90706086405f871f0fbe1cd43aa8289054a0aa41538b6316da020c026800521d203dc5b280a7020a06340b3400587061b4c36783070015000e35786a30da21b5400180cb01ae06d40028c0318162fec040805d05c2001c86f8c1721ae1e0c14f850517f22e3c152803f02c200cc0718bf702c707341b5416189c6303a003cbfb05c201746058081036a036406b80cb0d9e1b4436a8685181e17ac27c80070f060a8c5c7821302c5001e6058c0f09f2035c06c86cf0da21a142f58aa517f600045b481b5018a034406586af0d561ab400380e701e22e3c5fb804302c207340b2400785c2017489d4005800e00120b2c1a500ee09bc08d8465045200c20b0c0d90da21b3c06b81610d01058e073900e800f1abc351800706d502ee67e8bb509c62a8a003c00303b6073400380bb02c500462b784610021058e2e280010da61b3c5c48f7b17062dfc5b586e10b6a2c1a003c6af0d46001c1b54161863e44da0a0c5c70b4904e602e8898800f000c06c86d10d9e035c34080cb0daa282400340b18daa2ec461c8cf70322138c47f400b8b8a000436986d51ef62e0c5bf8b6b0b6a27ea003c00303b607342e286af0d460d8c13980011ef6) (ReplayFast.packedGroup 6 0x1a8c364800916a60e0c0e0873120ee097401c40b18db21b5c16386a30d92002c83b86ab219a17f405c803901ea020c36986cf0dae02ac27680770942050201cc6ab0dae178c27880bb0072183c2064011816200441c18c9f18720fac0c54039807202f461180e5172502f607780e3173902e602f8ca6807302fc38e87dd0e2a00e46118c45173a064401f82ab011d00e6449900080171b4c36b86d10daa011402190b900922ee42798901120612cc47f400980060bdc00286cf0dae1b4412e850a800f43bc0008b73000e01c405e40058006000406f80030002002c002800321de41dc13481c121de2edc00086d10daa2e245b885050c1e0e0c41c82170fbe1c7c01c80be800b000c00080df00060ba436786d1000a145c3408687001243bc83b86d30382057463f8ce70172335467682dd00be13ec23f80bf1fea1c720aec1c100060ba436786d1000a145c34285eb001243bc83b826900022dc401c8b7f16f62e1c16e84f900be104423f90bc800b000c000800501bf09a45bb400b84d22df2002c00321de09a400240098a2a290a002c00116e20e0c00540038dae000c0028c0318162ffc50d80810012037c60784f901e6059460b869d0d1a300460b8bfb00ba00045b486ab0d461b3c1388bf90bfe305410a85ef1676403c1df89e681bf00240028bfb00ba302c04080031806286c06f8c1302ba305c3708c0b01022ffc0008b6906221b3c36b869d181e0b6407981670d1a12cc38e8aab0fba13c4276879300863e247c585b31821057660990f71806037c5fd805d14362ffc0008b690d9e1b5c3688c0f01e6059c38e87dd0f260574600827117f21a8460a82150d1e403c0b585eb01ae19f20aecc0301be2ffc02e8c1302ce1c743ee875d01e60fa40c3830c801300145fd805d181602040018c0314362ffc18886d10daa2fdc0dd83eb01de06d400490df182e021c28280bf0e3a1f743ae9003225a0a94323815d054100260778c0307d62fec02e80090a02301c12a87628013020400480ef037601747ff41bd810e3dca0dac003000a300c36c840517f6286c5ff8bf701de302c04081bb00ba304c87b80bf0e3a1f743c983eb18262fdc0778c0b06221b4c60785c50b6a28ec2598f8b030f1a3c60a416583a2196a002c00516ad003617986848013145c36986cf0da21a1c34080d70b5d001603e80030002070450d8005001200340e8816516fa319c64b8cef19ce017427f80f30d1a02fc38e87dd0eba1e4c0c3816b81f60184103820f217216c40b54187929a325a0b2c003000a002400681d10d9e05940c38b550a0a1b5c34e8a1b038201f400086d5038606d45b790c118d2018407d868d040e083c85c85b100ee11cc29787990ede1c9c0de883f0776228a0dac003000a0024367800d0dae1a740b281d1030e2d540e186ab0d4617fc4b18763219206d20e1c6ab0d4617fc4b18a52830f286c0e0807d194631bc67e805d09f203cc05f871d0fba1e4c0798001171203ec0308207041e342c85c85b10d1e05ae03b84730a5d05a600086d10daa2dc45bf83830c1e255204ac5130c0d00360028003001a33bc67586e119de325c63386ab0d461b3c36b8186801b05ac0048005000605a4006809518d61aac35186cf0dae1a6c2ff8d030d1617bc52981b593ce0eec59d40958d561a8c36b809482d3286c0e0807d00021abc3518b8918de341c030805d0ade06d4138836b18ae07347c98215031a093c3a887a90e762e940b441878d3617fc676868b0bde2cea0b5c00302cb1b6444f40958d3617fc36986cf0da215bc3708253162e191c589400d9946327c2b786e11946316c36986ab0d461b3c851800c80670a9c49c4009800a000c50d86d90d5e1a8c20280330012319c64b8c2f00ba0fac0778187046233aa004c0330d5e1a8c11886d900061014002800902d6316c61181c31946327c02e809480131b640018405000a00241c1818b02ca30fc8a88c3882cb0fac0b2418b8da61b4436a89d113a615bc3078d0682cb1b4436a824d0386328c64f8839012900ce36c8003080a001450d81c100fa1b4c367803318ce325c617805d07d603bc0b2818719d616bc27b818a830f30bc67781c100fa1b4c36786d522521b8405f8a4713ae1c740af87dd0e8207d42da8ce682cb325c61783eb19de1b6420286cf0dae1b4436a8c7f0706274c4eb81618c921a744ea40338db2000c20280051436070403e86d30d9e00cc0b0816b02ca306c61f85af00ba452404386d10daa036c14f8c33054a03cc4f0416594361b4c36783eb030e16bc63786ab0d461b5c289869d18d2181c0b2418781de0fac0e0807d0da61b3c0c385050b5e062e02e80870da21b5406d829f054a400a0c3c3eb038201f436986cf0b5e017404386d10daa036c679829f054a3fea0b5c6d90006101400286d302d6062c1f5818718de1c0c635856f108602520c5c6d30d9e1b5c61f8c390ade1b8434d81f71879061e0c380ef00ba141436c8405012a141402e81c100fa0f120c3c0ef00ba286c0e0807d1a0e44a405f81b50e421f643a68271049e085462b416b80021b4c3678b8916d63dec5c183eb0dc2291a0b0c6d9080a286c0e0807d0da61b3c62d8c230386328c02e8095193e05842d7416380ba09420b0c05d1846021c36886d501b6144c1518c9b192a084c0788a06812b286c0e0807d0da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18423bec3e7071e142a3bcc2c10eef03e4055476f878e0ce4109476d814a06ca3b5c5171ef91d8e3f186e28ec30cb43f5475d863a10223adc23b06951d5635e86c8826f042c0c14133826e005c099439987321eb23a9c6bd0d8d1d4635885e08e9f14c47f1474d8a62150a3a5c62f0db91d2620d824c8e8f0df436644558c6e1a82225c44b003611523a1c6ab0db91d0635985e68e7b14c42a2473b86663ec239bc5310a911cd622185488e6710f42a54731874e09041a9472f8d62178c2f08055082e1132396c23500611cae1d386dc8e530cc41a747278886179a392c29707351c8e2e5822c8e43080c201471f8996093a38ec7ad0b6d1c6e0bc82828e33173c01847178db61a62389c32908111c4617883e68e1f07bc2de470d82521522384c5cf0b9a00c2192c531049d0c5618a83248e0f19b433587008e0b19b406e47038d820a1a380c5c50dff08040fd80dc8dfb04ac1a846fb87121b7237cc24106951bde2ae86f5887a150a379c29705b11bc61cf86dc8dc3198434c4697843a0a72346c31d08011976288867e861b0c3439f465b8db613b232cc413093a3e92252c2b90d96105427a43c58822121c1e284a500dd195e2e8822c8c97074c08881828c5b15ec0fb462b8d6e3e6401885cd049518a608581cb0336060a25ec6310979189e0c1902d0232093a2f9c0ff0be642c2312c1d90289038e2ec80e28c0f1a5c19745f3a1d20b041fe45b585d60cba2d9c6c1051116ae31c832e883b107c20e86b68b2b0ebc1a543fd87fa1b722c9c1a90db9161e33582888b0b1a94364458386620d2a2c0c70d09fa0e5a2bfc06303b20372036c035091a139c03687190121153631982548a5b19d4144451b8b96178228cc62f0cc208c2285c3e7074a1412284c0d7040d141e31c86dc8a0b0ce47d845038796037226ac1dd09a913fe0988137021a0d2a26ec6830d02136e2e8825489b3198c06e416388ba1142077c035032203ba007c163001e0f12258c5170961135e28980b289ab0be47c744bf8a2607b225ec5cb04a912e63178254896f22440f944b18dde11c2083c035020d11c617c868288df104c059446da036095a235c81500dd0b2628a841304990b1616486db058911a621b84ec8587013407b82c308cf06a405344618c661b7222fc6350595117620c84170d6d041e035901d020d115e19685b6881f04240a2436988e615aa05ec04b01790d861b086a906d110360dc906882b70b840ad4105820a1ca2205c6d51f79002e0dc800a800300047bd43f5892e3e9a037c05900dd01ae02c806a80db0164036409380f6024a0b6c07d02d90f1602f845e811f01ec047413f80b604fa1e1c0810971024603d8090877f020425f43bd8fb61eda1cec7db0f350e663f0873c872f1f748a743958ef21dda1aac7790ed50cb63d987b086371ecc3d143118fae1f0a187c7d70f710c363eb879086171f943de40ef81d20164077425780ba095a083c10700b64122182c0871f8d0c0e0438fc285f7021c7e242f581121352057c083015d02ae04180aa85d3022426b42df8112136a16cc6d10c4d0a8e04382a28537021c14d429d810e0a7214fc087053d0b460438f708543021c150428f8d9e1bda146c6cf0de50a2e36a839685131b3c37842878d9e1bd2141c6d30b010956368862a84a71b4c2c142518da61612127c6d30afd0936033846a80ef018403b40a9810602a2053c083014d02b604180ac828b018c0a242318da218a2117c6d10c5908b6368862484331b541ce42178daa0e62109c6d5072907de0428f6a830b02140c24183810a060a0c4c085031107d6369858683e3019c23641ed80ce11ba003c087000d070e35d86c68383106c7cb41bb80022e0a0dac0011701062e0008b7e830f00045be416b80022dea0b4c00116f1059e0008b7282cb00045b8416180022d9a0aec00116c505060008b86817b069405e413d8c7a1b72077d0cb00d5038e2eb803081bf1f5c3ad40bf81d61f2a05ec0f7010602a40538207017a19041d482c6817b03dc04180a9014e190416186dc817702ec0c8818f1b3d02ee6da81931c0102e60e885bf041102ce0338470816307442d740718b7e07442d640399f5216b2019c1c5203d00463b7878e8007000c8838003212a1abc35180b304d60daa005c103028e04f2004c02d08a5001e36886d5165d00160008b7480070004001800516d209ac6004005800600040038005000643bc36c86d70012002c1c1801104d609941638ca900661a8403880390dae1a840e886a30d561d8c2fe8cb3195624b44f340398da21b54650824d1946326c3448a1480670e0c36986d5191e32b42b78939054e311a008c00b0706002400190ef0002004401c803304c62dd2019c00116e61b6436986d70daa2db41638032807300040388f7a802300045b98b7d0dae2e2434e816880173fc40014009800609a4000826716e9001600280030002001e5bb826b1949001636c8005080a000c87786cf0dae1b4436a8007192e30bc63f83eb0706275c4e981f100e2058467740078012000c00286d9080a001c0e090ef0e62019436b801116a60e0c005826b04ca0b1c05880bb007203d405c40bb89f2141467e40b98dae020c05586ff09d900e600190ef16a60e0c36986d70da21b542788039106220e4259882e80731b6400190ef000a1014003826504d6) (ReplayFast.packedGroup 6 0x1b740b686410c7e113c15e416d89fa019403380611a8e034c061871502da0b5417082e31ab21e4c3038d8482db20c4032806700c2351c06980570042077c8618739224a23dc12b8d4f05360a741c0861d0c3635ec6c2816d05ca34bc1c88d6c9063034c0338061004201fc0408d4f1af6187414e471581a6030c03380610026039c0798d131ab202ac31c83ff065d0246032806700c2351c06980d10186015c01083fb040e06a41d283b11a260a6c03d80e7141a353a01ec06100ce35f42df8d8109fa01946a3816b08e6034c06880c300ae008c00980210abe0af44f2844d0dba137c1fd8207031a06a41d283b11a260a6c03d803d01ce02446a788310e291fde2f987ff0abe1fda005c06100ce018c69381b900ae27440f987452112002a4e8c06700c2065468980d10186019c030801f002606340c789ff014d259e35885488feb110c302c7510a9117ce030806708e61fd44ac8d7e868f18141a382bd80ce018415e8d731afa122c6c142bd80c20af40b08d78857b11e423a89d0817b17cc87482bd017921ae2458d7c82c311fc4e940018b120354068806300c2008c00f86d302c2248c7f7854f000221aa25bc14d096e01aa302c9ed09261234302896693db18141a3806713cf279c79249d58c6e213248bc0671e551816243848108f63cc41a3c951090611cc011801f002618142a089f508a204d41a385e30d56245a302c9ed13aa18140308d1a93db2754030848108fe34724eac06700c22754033806102d6120c239891692a30184504895113da358a4a8ca0909022542504c06100ce35844f4c9e91df1281e033806102d61b72502c54f10e1276e4ed8f2709363caa4edc49113b5278623d8487090a3cd2241c06700c227841fa8483140235f2241c483090a362a4f0c9e1140a28024f0c06700c22782502c48709023d5a500c06713ad27fe69783a3030527f66c184771af127ee6bf8d7708f236424fcc3a9059d245e2a0891713eb15044f249f382f20ce414549f181a216ba4f6c4871e1527a624c8efc93cf126479549e58046004c228863d089926f62408487137927867db8d9093bf35fc79389db89263d1a4ebc9d7092e12647a349d79e7a126c7a049d59a32384c24c8e1493a711e46ba49d180c2362a4e7c5c90bc5245e00f8013026a245c09849bd890a3d5a4b6c47b1e61259e0338f408c0b121c70b46018c0a1a94300496381a2030c107495d92ba39040c98db292bb06540c78daa86d3257424c849706d211cc49980670ad63d1a4afc4cb04592576499895d0aaa21c24aec06706d201846bf847312b1256e32080a509e92566499856a86d324cc1b449578046004c31c8637089d0da6030847f090211f41b48d9092ab03540118954878710441e149558c7218bc174495180ce01846b0847f1ad1253e033806300c234b423f8d26929b18dc2f0493f80c6018449f486d8c7e3eb242bc63f0db9214e35e837112051fd63fa885710da156c42948578aae156442b47f58ff61fd42aa87f8929735940a78d22927f24f449f8d1700c601844a2c1471a4524fe031893d00c234da49ec93d029a054c6f7493d9bf6052470e493b829a39b249cc0d10186083c1d58208926f1d8c3d5493588ae1b9a499c3770ea9115e22b87ea925b0fb4494c3950fd91db61d8876c924b2404228492187421b7248bc3af0db92416033806300c238946b0814d1cd11ff63fe87f508b21fe23a0c63f048a1d041a5490380ca018c19883669203019c03288ff8b92180a478c2a3053a0ce4460c3a3051522fe0e9814488d714a407ac46b0f2d010e02180f500ed22f628a824c9177174411748b9882a0bd245bc6c1051915ee2bd8fec915b0e9436e416d8ade05b2172c1c905ca422a451c4230d6d227622480510bcd2266288861f08460ba244bc6150f430c443d04893828a0daa3b7c39f0edd2246031909a8de31b5437848858d7e0a22441c5611fc521fe36083d3050d21f60e7878890f3184480886e290ef1b3c3688b6105f219f243ac77f108921be36d81af035a012c0554863899613ca426c5c90bc121162c68570908710bc22080308013005c004483f809e02ba26dc089010e136a41dc083010e18fc12282cc907308ec16248379d76375c1548ed2906b0ab46df483381120214129483185b60e5a0dbc6b90d9103be0db80ee905f1aec36448158fc61b92408c6370db9203e12a822f0c5e1a0a406cdfb1be606446cc47e58c721f723f0c55d0a851f7e11e82c48fb30eac04180850fb11f76044808309e11f6e04480850b32094a3ecc203035d1f5e25985708f9b022404287cc8f9f020c04281ae8f9b14c412847cb850a39123e4c7eb065a16ea3b3c285070e184c1888766878b00d428083c48f7b08ec16647b98f7a1ee46fe81931b611ef63de8e3e8ebb0ea43ae47c38cc21a723decdf5032a36a23dcc18f0322366a3dbc04f01551ece11282270d6d1ec62c587a98ebe1eb42dc47a783aa0e440c147a381fe073c06e479f81fe074406e479b8a2a07b23ccc2e7056a1e5610e829a8f270ffc1fb8ed68f23011c03b478f8f1203740428fb08ae71e7c2b94789810e0bc406e47878c660b623abc7571fd11e1602a80308f07174c3a4c6c30d6d0c26830830889d314343a4430d86620ebc1a64199811a13a418681988f03184c1da828104251dfe3d083110c92)) (q (ReplayFast.packedGroup 6 0xc404e844509e91da63b4838693ff07541f3403380660fc238ec75f0e39008e01189fe93c327244f089b6940304d40d849ff81aa1b2a4fac3dd051d27b610781ae93cb108c4f242ef85ce0bba45fc227117d26f64c689bd132927a621c884c93cf0d940e981110309279620a85e0937b26f44cd49e1935e21d44e649db88721fc24ebc5c90bf9274e3df87d30d211e9e18e87a693a3193437149bd932e21d44c7495592aa2b524acc3a30daa1b722fec6bb0bf9255e52a864d14a125563268acc92a319243298a84929f19243298ace927316342c78aae83bf1ae42c341c583be07123cec79d0f5524963238ad2922f11642fa45518776282a1cec39d0aa1230e18e82ce83e707cc54448bf843a178a443c31110a31fa4372483b888e20c612385e6902f10e425347fd8c9a1b923fdc1cb01b91fe622384f48fef08f42f347f38016205a3f8c23d0bd11fbe11e85e28f4f08f416747a383ce230a3c9c00b10a1065e0f5819685df0bcc34d422384460bbc15147798d720a1a3bac1eb14b51d5e2b286c68e8b0c7c3504291852205fc06e474185e61a02235c0ed08d502f636b80bc82c3121c0b0473993c2276a398c2eb0f45054e31c86a080db039c036410582a6041201bc1d7006d07360e681448e47044445f41bb86f21cc20b5c6d30daa062401686d1205a036436581d500050006068806100ce05ac36980d50d9e00042d781ba86070ccc181471b8c621c8a0cec1d703391c561d6883a8c5b075c31643058c420c12168c2ef05a11b162c08659015519f615c82e90a6210542a4467b85720ba401784210e360a82139c2730d3d196600c801b0c3b0a7406d82e88c0f0a2414786a707220a0a2f9c17904a516ce36d85ab82f2164e14186b51f61160606380c9053a00bc174457b8a2e0bcc06e451f8a26196228ec5250b6d12de2ae85c08907080c2e2446782f2056a206c33906c50fd635d8fd886d315842a186a70d8d0d1e1e988b686070e8410942ff81ee119a172c6b30c050b8e2e586310bc50b6e35a836685830ccc1d0828a857b144417986230cfd0ade3048b2a84af1204078421583e62a1c3238a8c83e719343248a8283bf06e47db41c58372362c1fa8d90837326f44eb419d823215ea0b6c0450421056e2988282828f075c09b413f8d6e11742ea80308277088c181411f8b660f9a081c3ad0e8103ae31985d7099208b2035c67b01b619f202bc04f014d00f62ab8ac28017018c030803d0016253c694400b801600f40318481090e38ca01ec00b00ae11ec2408487007a3cc202bc2bd007b00f4241800b068e015c035814908e624cc0308d3d0ad616fc5028d88817f0a0c365406b92661ffa02bc48308e6015c2d8895880af0d1c0a3848312a2002c239802300261fec02b86c50abe24943fe4057868e051c3ff403d80160184240847f170900de2be818480670cb43ba400b8016019c4f480331402002a019c347001600dc035806700ca00f40a487ef00660fdc4b185bf00ae12647528edf1e7e0b5407581c7203d015e0a4806700ca015c7538f411dc23d2416a80ed017e071c2c04033807a019c03281031d4e3d047708f1d05aa03b4019410380ce019424c8ea51dbe3c6c16a80eb006500f60338063007903a618083f080d701ac1ff847300ce03a4078c9e7091a124c7a040e981a6030c011801312ae0cbc320863f089d02e62a286b1012309b42f1406b80d60ffc033806102d6034c06880c300c6008410386dd074a0ec414d826d017212647178e911bba024476240b980ce018c7188e931d8e3784048c14905561fca035c3ff00ce01840b5806b0122034c06182c10b55024606880c30b26081a035c0c3002602a43bc80ab0762281a01bc00b006e019c73a8067093239da01ece2f093238c201bc06b01e2002c24c8091068e03a401b803d017103c62d883688173019c0318e3080d70244005834700c6019c717810302a603a401b811f00d50246005834702a603a406880c300ce0194031801f002606340ca818f01223a947178ddd1ca206e40538183054a0e0405c887b056e3a447628af1042a0b6c3ab40b980c6019c717806501e23a92048c00b00ce018c24c8e310016126403380651d4e0d1c0c6800b093202e40ca80671bc2034400f818500160d1c06180130152029c09d887b056e1264246806702b605b4275813f1d263b1c040809082db1264246891682b7019c27e84f9027e13ac2be8f28827f019c79c413b8372054c07480f1a03e019c00f82d505c20b6c76b87a71d5d02e60c780671ca5024616d840c807b06e425b400b80ce01841a38d61012200f469d85f31afa16c4030806700c6349c0dc8103028e04fc844874502d6030c00980f103e6002c0c681951a2602a47b780a6807b019c030813b1afe018c6938103007a35f44b1806100ce018c69383f71ada07140328d4707fe356416a80b901e605b417f815b00f634bc0ce8d1282db24e4030806702d6147427c851f1af6221c4aa86dc807b018403380631a4e04ec6bf85bf1b02071c01e88708173019403380611a8e018c69380d1018602e41038d8107fe071c6ac8d7d05aa03cc27e87f105fd04ee030806700c6349c0a587f8812301840338d7d01220fd46bf409180c2019c6be85f3068e018c69381031ac205ac239802300261fdc0a3813b1a7616fc6c084fd0122) (q (ReplayFast.packedGroup 6 0x1bec7bc806100ce129a40cc3a516d60a2c0e781ac8df727144d7898b0966278208cc5a5074a18dc4ea81190bc217a435886b30b9e17342a4840b05be048c094812b010a00c47cd80d3103e20ac40c88251042208c342858d0ca612cc7a94605815606ca08cc637074a181437d813f0e4e0ccc11c82490256102c08c854896ef0a2c10b808716dd2dd60428087042d1f3e06080cb041e1f3a5b9c3a516de00c45b8c175140d2d861d28a0d02ea0e945068b6102e205125b7c33f068200c25b6c085010606c25b5c1ad036203dc10749f58a4a12cc5aa4893874a1b5419c83dd0d822834109817113ea0a743d9889314a127d61ee83390426036c17985a713e90fb618083ec96d30b9c14e4b67848617925b2c2f305192d8e212803096c30ce41ee86c116520daa449c5350d6a1a9c1d283dd141a084c0eb88929693084c18286b68e5b0f34143470d874a18f439685490e1a2d24279470d8c7a1c325afc5310f9a119c0bc82510a1e2c542d64b5d88862d6e20a82e896b31b5419f85cf0d6d2d5e259887496ab162c38e8f6696a7016c7cf4a898a4a148454447818ca61e043724b51874a1b544084b4f8a423d3a5a6c6c304ba17242ff4b4b89662bb2302c6370c092d260d08ad4925b24b4372460589e60e9456a81a10c092b562f08ad50bd1181631e8604968f180c2ff85151f492c5606b81dd1f9927a631e89e894b3172452c4b01874a2c023bfc5910efe15c2580c6070df71ac437d4a5993ae180c28882f70d01285631e8443109928460bc8a0d86720f741454a0586720f74109487d8c7a22b230ec5c90bc916ae2d5861d0c7a21f2500c58f1fbd220e20a82de8e5b18f43a8470d8bc21bee22185490c7a008c35985cf0846281c365810b01b21c340c246b98096029a303c44303bf18f42f0413f926604fc4e241978ad6150a09fc13f0c0e065c0ef8b0084e7163450a41df804618e44568a590d9600bc016801b0842281209fc1970c0e14c4141813f0d72077c31c86fa827f181c23381970a620a0c508813f148e0ba428882730d761804396869e84e7181c0cb813f148e119c298828314220ba428888830ac21b3413984aa9107181c0cb84670a620a0c09f888314220ba42888b03168e113a441c53114220ba42888b03141904fe30385310506065c36a86390dba0e2c4418a5308ce022450086bb162a11143f9813e941b28345a3c01915062bfa500c4c314012c5631c8b151419280636a86390dba280438b4197832e18ac4dd48938276224a5a0c6c30baa1ada59dc04b166b03e40534b2f8b2216345774b298276084a52ec5cf0bc128ae19c8a2b02163ec2386c0890e1a00c420a84f503421522503cfb105160bc414e47c1a0ca13d23c9c6b304251cfe27a9065094d17d606c8a06832f065c378863713750ef63e083bd0be90a4629885430e7a1054029844e832f26ec52e89bb0c6e181c298828302b2294c2338089095e131c26184430a92275408e882712de23f44e08291165226dc0cb873f0622196430889cd0c8a1e4a18ac5cf046a178a148c63702fe0e8c14883148df71b5437d82869653171487484f494bb18dc52e4b1b8b9e08dc2f14b178d8609741b54b158a922c4e02584f4940f03245034b118c762562587c05500a21522583c63713c9221e32988870cb12c0e31b869896030b7c210842315ff1b5419c86bd0d6d264e4c6899b131e264c2c68aec95f318dc4f282de93230ce410c46078c0e18ac4c84aed8cb240445764af58c721a62315c6370c552bc6137869e95db194c3714aeb8b222baa521c0f7014d28ae19c8fb1145606123bccae31485141638b85048c57279452c86ca8c0f18ac31b89908b6716cc33d85110c0d077e36a86b90ef2077c14482e911321084141838f0d6d2ba6194869e955f163c37148fb8d4e0a1a3c9c6d5051e0a2435386fb05051d1619586a08c5718ac45688fa8e5b099c364462b932202243a28aaf14a618ac26387930e320634350887b0e5a13d238cc5e90bc6111c38c4ae586521002571d1010d412b8634c8a01a2321a8243ec3a514a6130c0bc85ab05061ac435a840b0516179c17884eb088e0a740d78a01004221f2315c6d5087218ac2f085e9074a05e456ac6b30815205e36183668c5710e427a85e120ca1acc40b80670c551cb6223872c95a71724542c6c3150918ae21c84f50bc217a435886a5009a18aa456c6d511592b3e195869e9403026c5004acd9266271205bc32b016d1b1e2b186c6955f29744c84aab809a02ba0e1c553038516ae1d285aa954b0ba4451c421114529764f28a5c8cb3194c308461d8c3a196436283a502f2280254fc51101b92a761cf8339078e0a2a177c2ef05391876015802d0c392a1e02680a8950b09743014a838846176a52ec2e914b3144434c4a5593ca0ba2529c53903020a0a44fc3c7113d29461ee8702948f106c28682e8948714443424a3b847a0b1a3fbc4150fed14160c2850494570ce450dc3db04250c5618a8a1b046e0b1a50dc3150062028c165432386461a8208cc42102323e6c3654a1983d6079447348c38752230a502c089140a00c23d1c7a3120d28562c78ae2942715ac2a24a05882a2812508c01b082a2832386c4450e19283e1b98360941b1524504c10b025d281e10385c490bb0bcc34f400b80162172502c12f0a910a460c082930522) (ReplayFast.packedGroup 6 0x130627884a509823e520d2c74f0349233655a88d70ab229aa0d2c4371fc6152c29985c70b82069443acf9509dd214e0bc82509057104c0f8482584fa1e4413b481b86f21c4a40cc7810695205632389168ff324a437247a18d761b1a2b9c5910ae61b8a3c7c0c90b5d1dfe383828887bf0f7c5b2821286a31e847b640239266008c1a889ba8cf724cc4dd43519266008c19983a50efe04ac1a8867b111a223c3c745758c221e842ba44698c7211a23e8cb4100611ebe21885488f530f74360840c8f1f08fc11987811ed215242a2842d0ad51e06119823f0061174e361825d0ba61194301477f9266008c565476382f22a723abc63909e91c7633386988e1b18e445646fb902a1f42206c3391652103237cc5910ae61b9a33dc3a500562dc2315c5570f523d9a1b8c6bd06e21b222d9c649126e16e22d5c58d0b1e23622c0c51111461b2a23cc7a10c210fde1be81b6867f162c2dc421f8d4209bc25341c3883a02ca033c6d51691008e011817900ce070c40d85b3043d070e1d28333004605e45038021067e11e40e1433f874a0ccc0118179140e008423c80230df2019c19f421f843e0fda0e1c3a5066605e42058f9d1f620b0436a81c30dba1604412899d1312083a2c0c2530cf61b142c080d913d90cfe2b3817905820f841d2806706663ec4178813b140e00bc010840b1056178c4b1833f0b421bb4377878f0bfe01d405984aa87ef0fdc40c439d873a09421fbc0670b56260c36a83a50dba05e441285ad019e036c064850f1f9a21bc12883f70d4e1b222d9c179074a283219fc1790b66094a0e1c17907960fdc378886f019216042d685f280472d8401141758d7e0a32011c0231266019c56b40238046019c55f80670df22632011c02302ea019c561417580ce1be44c7402390fa019c0118adf00ce0e9419f899a8047008c03381c313062a6443384b310ea05d456d41c38b1a019c37c8981038612cc31585a519d11be61d2833f86661be20bac3a506661c3438e87f90c6e0cfc4a681750bc51be61be86f882eb05d4875402390fa008a23cc3a5066618f43d781750e3a1c343fc85e10bc610cc7bc40238046019c5618067074a008c4c1833312c6056456f8abf15ae29ac54c858d0966148401e8478838726044c68995096626f2011c0670386028431e87dd004610cc37d898f1fb6070c050863d0daa0e9440887dd004610cc37d8067125e26544b98997133626344b585270c920c042c687630d291bee31e877f074a0ccc7d881750df60dc47ce46fb90a63de20e1c1c300ce2a5c03381c315362a5452f858d119a16942b28cfe8387019c2d2856503862ac45628ab911a229942c8855919fd070e26f83a500ce070c199896302b21b543ab87810a42233446786fb09662aca467c8cd08f21bec49c8ab6919b15542ad88cc8f03299c53684b310ea20445344757874a019c7ed81c3066628d455e8a631582233c0f785210ab616f43d687ab0f7e1f8c3c0875715751c76093824906a1070e4c7898d132a25cc4cd84b30a42264c0e1871c934f163c4e849a3809e06c240cc179074a260c033882b0672206457f489390861782011c0a10c7a008c44949a18d521b223abc6bb00ce1d5a349c64706021a4a4cfc4410bc9206629c8a070032206210fc63d074a2b5422387dd043d1d8e3b187d0933b0e94412886f131303242d649878a1e0ba22d5c1790b56094a4c1c06713310cfe31b87af15aa0cfc1a0884292fb19ac34c497b84ca12a24bac21d16d125c631b89ce908b18dc2f4471d8b1a1c7442249639056102c5038019005e11342f248b3835a06c407b80aa8e9317243a448b1848617a2449c5e10ff3173c2e68b72843f0e94415863d0bc2178c219821f16e5028631e80a10ff120ae35985cf140d206609a8818904b032c58a4823898613b2410c085003a2dda40fcb6f042500f646b803d15691dfe45f881f16e51c360428027140d08e60a283608047008c27640679266019c224843d086a0e94386833302562db41a8823900162dca386c067088610f436a83a51046204421a82df136e15ac3bf870d10423d344e2898b096626ba411c53108ce05e4128850f16b92086292852712e11ebe50388bf1f611dfe4bf855513491c364d18989135a270c4be84b30a422d5237dd05f0b161c72033c3a500ce284444980668c0b191c30944798b6e1e742ba4067874a2d7c033439d8a1e16b21b4c6091381019e1d280670e1a0da4199812b069a15245b6835106f614cc29a82491ef2030c4b1860486d3019c38686d5074a204437d839d06d211e4458855712e911e62ad855511650e7603383691046019c36a83a510221c3437d88210b4a20941ce877f0a4e33d21cec821130e25ec4d08a891e5e16dc23c839d0f5d2096410882b104a1aec7dd8a58904b26244d689c312fa12cc5a7482380ce1b541d288110e1a1bec41085a5104615847af48238daa0e94408870d0df620842d28823104a3d6c293877e904320844d8858b134d20ae4d18989135a270c4e589bf0b162d2a412c98713562684544858b1eb5208e4d18989135a272c4be85910a423d6a410c58f0b1a26723bfc97112ea27d44bb470d96023f0237dc9a9133e260c4d989b9136a0466259877e80cf019c09581190e1a1bea40fc0d30539019e2a5856b0a9214d429986b1074a2db438681190bca)))) (q (q (ReplayFast.packedGroup 6 0x268602a8031086a26825c7c07f00fa369248dc5dd13412426016844e9153246c45481ef12112e3602281348a1b143420d80b29717108c12882830bca2e2620a8986965318c45944b87808609d25c2c6db0d412e0e26582509703166414144bb8b2e17021e4c39f07920c0c25d84008a5713e429549a180aa092a2c2c37d048226841a586db0b0a178a5bfc2410b922df61a586db0bc52dee095830c88471ac414182510846261a5bcc50f05e92dce7b4854296e30f442034b6b861e1fa25afc3a716bd2d9e1d3824116bd2d96269824e96c30db47eb4b5f86da160a5a8c0f309fa400a4e9c9d30c212d3e02a8a1c9693073c819429f853e0a6c113822c9653172c16c4b1b8cc20b6258ac14d1c41041e0708106960b24a44de48499266212249dce291276359a57cc15f20bd2ab6499882694cf10f44a64a358d4a0d9a444c933111127ee359836a8de718d437949f7887a21323d3c3a90f4d27b631789ec90370e9c40d49f18d9e204241dc64110751fc631f87f08e4f18f439348638c66218a4dcc63f163526361d08a34864304240e6431386420c4c06e493780a63efc098492f847a273a496c04500ed1d6e1d6875a9203178418a88428f3f167c2e247058cd61c121ebc2ed0f3d0f561eb83d501b922ce2cc85c48ba70cf419d86c3120217242e9884316ce24e20a4ce0d1aca052471346e581ae036434040018c6e00041d782410899034e1dd892c800300043a18637062a1b94386899908860f142f485e10d621acc3528549024613cc018806301a2034c1f3877089e7020c04484f29043021404482508fe71ce44fd4771a2120d923a1c637088e22c2386c6371fc91b9638680008b870e940428087019603342858820800318dc00083b1047a11363a185e287e31b0c12e8b46878b173421a85e083c30eac1018712834f17a42f185cd0899068e07083c4800318dc00086a082df18dc22488b0800318dc00089cf04c227544cc84350b921b0c5a3400196a21fcc17380010b9e08d412c833b04510006195863716a20ca418c892f0f6e26644598449086a1fcc0b781230a8214fc7cd8a670002069c0d185c304a220a44f8803080031b740009035000505be31b8b5106520c6449788b306561edc4cc8449086a1fcc0f889371372009400f89ab03c21bfc0b741e195f20cac31b832901b23e4438b85c50c8a078417382fd07e22a4c59e8aad16862c7457d898d0966116476143f192de0fc43b887e30dca1b8c1dd89f70b22280a4dccf9b160924de31b86dd0da62be449b492f8bd21784130826d125d22ce5a887f305ce0c641948999086a112458a8b050f9e22cc0918827127226e40184b15889210d406780d5127226e406a84350892033c2b588e4960b1a1438b4b0186c209842f189e18d661a941b248b388920cac19488b29373173c11a8259045122ce05588b30366072c10747f386320cac4cc8b510c6e172c2f085e3086a11243db823513c226e426887f30f9a239450e80dd0a82164c0bb81d103552b9e06585ac8bf317e435b4adf8756080c0d94ad583ba0f9a562c6c30c052b063578362925f1acc352892e957b072c7f64ab380a604d242ec79910ba0a8a4cec2b900050926124899c928b0ebc0d981af02422aca3c1c3310f050abe14282ae927b3a346eb82ab1d75221e49e8d37128a345a3c6c4b3110d059e0b3878d02b92ae622184f4956f10d4299854893db197c16c49e1937227b44f0821d13e92ace0428030956302140438fb0953718dc2f148359d5620d47404a1d8112287254bc1dd05152a265448eb51b920aac7434a959dce0aa46f44a8995120a9c1568dc4951336ec1548e8294db1a9c5a3459382ee164a173c2e7053d29a62d6825294cf2c1c1744a6585ce0bb416c4a6385ce0a6a1c2c2850709297e4b1869a8f1b405c3c682a902c9296610e82a0946b0ccc1a6492383aa3fb2000c001035e06cc0428923021641340298003143b10540184a1185be173420a85e693eb036c14d49ed8b9618dc16c82550cc6278658382f4931f263c4984923805e00ac3698fed2046036449180029397108417a49c58a921a9c35a85351ed2086c312c3670c4a0d8a4e1cb2f15ce163c582478f818a1e3a4cec3af133926fe17c8684931b26344b249bd87760fba4dcc5cb0c6e1c6c12a821d130126d6269871a936739ec78f83eb1dc926c66ad8edd08f63b7a4d5c53902ee26ac4d6c98704a126ae127828305d205dc7cd417382e60a0a4cecf79066e26724d4c6c312721ada4cec12106990c2e185861293370d9c4cbc1150d6d265606380c507cd264e7688e8b054e3ae24c7c969050a27124c6cb43050a28724c1c47f093235824c0c2550cca0a6a4b5c12100610cde19a8337006124e619d893892c7031c064868492730cf4018492f86c624bc1b34937800640d482b81ac925f07641f3416f81ba05bc0d548e59ed200c4091854491c3029427848db9dde3b441f58e6a8b5716ac470859111b5237e472858b11bd245e029844d026a0cc422e410f83b60d82086c10d021e1ada3fbc33d06c51fbe2e586350fdd164e29c82828a070ec42e58635052e0b6446c850302f2164c10b82f90dde077428545038a0618d414b83b1014a08f41664503852e172c31a825505b214443fb82f487930f2428148d98c6a1b447d548d1809a02aa467c53705d1) (q (ReplayFast.packedGroup 6 0x21c4f6889b114a033c065808910e604e444085af0966164467441398f9a21a203cc139102617bc03c4139810e01e43b7884104c601a406780cd0196030409c83b505fa064c44d830b0bf622445074193914a1f6440388a1019e03340418025002a021c042860d050a19243408e491b8e057c0c988811c061f3409842fd8fb2201c043876f1082022404283470fb621fc322866f1102162444d815f050a391c2ba8c0110ca18f4447413980f21f6440380870ede2104131808502720d1c3ed83d30cde220444d815f0f9504e603c80870ede210409c82b18562226a09cc8a1114a033c06680870c1a0a143248681191501e606680cb00f204e460f83e682730ac444d884b114203340608089010e304442081390eb20abe38a888e82731f6c4408c1110820ac444d82af1096228406680c1010e204c1978301050a31c203cc06904c60ac444d884b0d8622842f580cd0182020c03c8087010a264442082fd0fb60a3444085fb0c020ee41db869b055e12d4409832f06020a147598dbd1d2a039c09c475990260cbc18082851d611a6e044808518120224043838318f918063ed8881011218041578cb88c03212c45080cd0182021c409832f182d0bf644d88a1019e033445286810c920eec66142b197ee223a157cc0109661904432426380d2033c5f540698bda0dc403485ed10962d9c44740698bda1cec13182af07d20dc4420836f06621d6c409889500d2223c5fb8241113609fc2ca828505fa306c40382b10fca023443242af8bda0abc1bec37d105d0abe2f6826300d20aba185c089010e22ea157c73b10820dbc198825d0eb61804562827d04f6204c32285d105fa08ac44d82af050a0c2c3ac45ef81060c744fc888e8bdb24cc41442b18106021c1588dc10eb217b418542ad89ba08c2078c48701e10a9e31e87dc84c724cc5ff85ef0fbe2fdc44d8813055a212c1318bbd180a22545ff8bf7113617bc0678087010a264419c8c11137e3ec445286db0ca61a6c60a83011141098e156884b17fe17bc3ef8813180a22545fb889b019e0334041808704c619fc450864706023adc6e68d5f05560994744426397fe17bc3ef881317ee226c60286370d3621041428835054e098c60348358106021c13588348d37033c0438085132230444df869a855b2ffc2f787df10262fdc44d8087010a2a741b98841050a35345ff85ef0fbe204c5fb889b010a2a744208285180a225406780cd0106021c605826508aa19fc45086471d6e371c1568e8498172ffc2f787df10262fdc44d8085153a2ef6420828508aa301444a8bff17ee226c06780cd010e19fc4508647177a3b222f7cc0517fe2fdc06780cd010e02142f78fdb153a0ca418e889b112a210433f88a110260a143238d551d9209a45dec5f11d3517be6098bff1266301460d831f102622545fb889b019e0224043808504c209bc5de82851082264460889bf114a17bc3298c0b0be23612609cbff1266301460d831f10262fdc44d8637112a178c358882111021f9443284b318260a14611c841183f1cec4144c138112021c6a882691825306e49980cd01820cbc38ac715105130660c98dac980b2b4c5ff4bbd9a9e17c46a2495d92ba2ef2153c083010e301460c8d0d054e344260cc2a90556350260bc301050a3ab23efc083010e1f7a60ace9d0be23b8a172c6a905c920d61328834982702240438ec30be23a62608c087010a0f744c8480f819e03340448087101d302e6a2860f1a912b9e0678ae6980f021c6a6468d87521a3239dc087010a0e8439d4c059a1e34fc1568d4a98070e0c4204c018112020c3ed8881096613c44324bff9266223a38cc63d0e312df635286a916f92ff631d86dc92cf110c4b3872697f700b429b8b9384a22e4c1274bf98d9e1b725fbc087011212f2418c63f089220c25fac2cd01f202a25f9c3ad04760b1a5f8c3bb0ff226f2238c51108e12fbe07d879097d700a405948ed8632096c13e48df87ae1a622d5c5ab11be23b25f4c6c306d515d6259857487270de45724067872618b40334be787ba2834391836a97cb0f940a24421884215e43654be38af2169a5efc25d0cde17445ef4be186c60d9c0ec899b02892f7e35f85fe97bb0cc43ad414784a2051c1274bdb809602ba1f8c5c90c7a178421989e907e127e611e863f13f12f6611e8bd78c7e178a5eac4430a850f5e28b83d68be7132c2f94a9783ae2a5a40ac60910292f4e229855d089d016602c805b00be349a5e8c6db035d2f3636986dc9773014c2a1492f8c7e24ba5dbc517176927b62e889ec832b06545db8bb8979718f42f4458386de160a32fc65f0cad06560ca8bb8979306540c78da293bb3bb42f88e9e93b30d3436c86b681c30a144ec84b313b901be070806e978f01ac33f8517050d2f0e17982a290a32144188861097830dcc5dfc25d04ed17be2f78ea30bda3aa22f7c5f10bde3cea5decbbd1b392eee5dd8d96977b37fc0c88df6977737c40c88df8977336bc0c78da6976f064c71e4bb585f21a024a5c94b02ae05347134bb39766055c0a68e2297672ed46904b159766055c58a4bb5829e35725d9cd43029e347a5d8c02b025d2eb6014844e975304340974ba7875606ba5d2c7b305352e8e0ea83910c4d2e8620c844e973b1ecc17d4b9986f61b325cbc55f1fa12e560c18909802e24225c9c1d70305) (ReplayFast.packedGroup 6 0x2cdc59e4c2f8d4213c407c8056985b0dbc1864c2b86f20782614c6b50a6614d43c086fc97f72374539855b15dd015e278805709d90d460af8350976f032406c8206975b1b042cc828685c314d41704b8f97aa1ac43934b498872146a5a0c01517592c7628882f493730c7c22a46578ce6195a449c9b9112526f615b8f108d1707ac4de46898d1239843458e788d131a3c3448e6696371acc19e889294db07ac5f849db8db6179c3de842285c3028c09742dd85c20b7474b477596461dd449547a1847a2112357c6a90d5e1ad43d049ab93862c72300c47f0c01246e2638bfa8a0300ac4d543f38d6229b20d2c55d03490f0e28083c287130fcc1c446ef8c82276a0b3d04302cd08863778bb680df088448d4035806a01ba175c2eb16912a7e3178b1a94f7066c54f451b8c62146a32fc62f0cbd29de03d8b8e83a7074c80549178da21b3c35186ab00d6180c28a86d31f762ed4001485d9f7e245a10ec21d10b9266e19e899a930318bc4c049ab802e26aa536c53714d929be19d8b4093bf29bc53d858f14ed11ee0288fd286130fcc36e408f81ca0c2404742db8d4e0b6a23bc9df08f6121423e84771ae9277e4ef8c29092212246be4c299e4a125c6b943898712412a612c64d1a09308e2c789348ea715843a94c1f86e62ef2256c3ab064e07fc20444ab895a11bc2554c1b8ac21d3a01cc1d100712ff61d88bfc9253097c11446e787763ed449486e6982f096c12e867e93cf1b04506833907ba279a60ac5c90e4d283e12e8a0e982719044ac4c0b83aa40b25a1c3e3116d2cfe07c84c0947718fc1d4831d14752ce675e8dd905523b5259bcb371672194c59f4b378c92193459b4b3d967a2d143238b4297cb1b041b18be506cd30262e580010872253246fc4cb028e14e409880530096218a37dc255045a0bcc34146118df61a421ccc8df0d410cfe7ee8399067d0d4625983510c211ba632686e8980f0f4c4704bbd977a0a1a396c3cd177a1cb23dec6310f7930163e786b1170530061dd91128973038c25c47d5864e1022374c7d50dd12d8e094854116c526fe3778517096219944df4bff829a053c68a4bf3914a176c7e58019025d19e635f859d0cf20a225f5c43917952ef6201840107ae0a32460c50f11812e860c1818903ae093a5c5c41d1f492db600c802b02611426063850896c303dc0564163809e058a574c1af009606b2558c0c1019608323e8c2850c09003600689bf04251e0e19887830fa106160858184953f042c0e581848153012c0544a69883a07c23cec79d0ae127e64e18b24856f2a0415b8b3082e7166c0b9495f8c66257a4f6c02f05360a8417980ea933f132c28c49978bb21f3a480c7090bc922c6330828c8ccb1b443a5463b92020c54384884311610c8e31d832289b3199426c4445888a15224a5c5c9133d25161d38b5f00a22d821c1cef11d760e0c72648f7875a08ec2c148e1874e0cc45af836d21fa1002460c4150d9522ee2cf83e5050d2296016801b025d0bde044806505ee2a7a315c58b0c55055636d840082970e7c20141498292052c6f781551a45052e0a8814b1a2d1c861d58720912301ec16982a92001222e317871b174208b21f5c94b07d520f636a86cf21ea0f9a41ac4370a951bf61d786fc901b0b8c5c547df8c6a0a5c12a47cf899615323e5c1e50602397c733860f1cb913f632088e0872f1acc3528362839313f40e483968f2f190427a42d580d61a0c288825481e71314076c6330cad00ee01d848d01d9003e16a84fb08fe17c40798797217623dc00747bd8b96179a3dcc62f0d4117e615188c1053917de2fb85f88f4f230409d82188f431ecc15147858a2a02ca3acc3ad1fad044e08989968e67018407e80dc8a5f11743c240f381e61a3c29744218a1e108223dc47b1aee1204796447b88ea11ec6c3471d86963f5c02881308aa318ec18f8bf2832b0654406452b8aa2293a1f5ce6b1a6e054470e439b87460e6a07ac7b901ea06546fd40f587d6065470240ed81da03d429545878b3a161a229c05508a514ae270852a8e2b075408d45b982fe0b021cdc39b03aa084a08bc117030500ce0f780330b711a6e07e804900ed180624084751af117be194827e8b8704ac2e145ed84ba09f22e1c3af16d915d6044808709711416120858288bf18f422f44b5850a02240418087010a02346e18da50966057c41e44798aba171a22fc44309e50ee62ae8732876f18fc3d3430b8aba1512158c26104710abe1d38b6080d324cc0348139110100763e6801d010600a40128015004e04c44a281348177162443f4069926602ec40380690bda0ebc1578b61025621a2157c3af0f9d098e041808708bd02ee49982b112662004034888b03ce032c060818d041202ec0418087010a12cc43282631c7620a439d8841050a204c1d686410f79098e0af8c22817706340448083004a00540428e4302be02ec420873b025d064e25984790ae101e606780cb01120214534406980d2033c01480791f4a1e84059407984c601e4157881303262ba418583b71102208435a871715610ede1318079055e204c0c98ae90616021c0658029004a00542b68c110b861412185c7e510ca021c4f6889b10820a1409c888109660c2c38e8637111d0c2e420884b019a032c0448087114a0f9c1dd8ebe85fb0e7c558419380f2098c33387e510ca))) (q (ReplayFast.packedGroup 6 0x18e43bc8c2e8e7f143439f4c919312015a647c32917092bf600b80aa95d72bac57e4bf382b6143c6444ba997e62ea2574cae901562e9a14fc29f04612e5639b8b9502b532365c28400991314c40a34c8786ae0d9a642c3d108052626062898899031b4c29886b68bef2de44d440b5816a1a7a1ecc3d907b6037205ac0b50bed0d5e1988357028a04241a64c7f8c7230ba636c12d18d931ee2d681d704a131e604d80dc82c713b40b184f0967f18e459f815297732ee42a24c778216062263ac87f0a2e0d1a639cffd04f931be20e84a898db04940184c6b840a0dcc193840691e30ce41ee8a5106d6167c3918145043200ac478414b878e052a634c5af0b89120e2cb848297cf0ce41d28be698cf048c60f42938d820f7414989e698cb1e045af4c63840a1f52630c10b0261317e5bc806098b70ccc1bc875a87270e9c1c94a7193be16342c88a7098b302940d74b8797f61512461c31d170e230a339c6710ce603723d9ce2d1ade053473847a78f660a823b4c33903b6075c3d3836a8cdb07ac315c08d17210f364848c1e81a3198431780d11161019e1e6839f0d8221fc1a380670edd15de259815f0ed215da28cc4b30c55103633688b681a314640684293852610321bbc377036e2a0262bc01306c10dde1bb8a8081270c04049428f851e073c08f4b15962a315c72d81511c31315e58a8d32833b067462b44e589ca316427184e11b9d316677984e71ba513966ea8f0109ca3bd262bcc57050d018e03181b098af0c944914c5587560bfa626cfed174d30fe4998a808a5b0ec42964c3d84f630f413b469b84f61a6c13b4c3d81fa01da616c12b185930a605384ee82030c9c080447b81f202b2005c00b08f5307e0058c3e871f002c1c747fb80161fea603c00b187914de00585368e5b002c3964bfb801630a21ebc00b07ad224e00588929637002c58d4bbd80162ef21ccc00b073102de00580b68973002c25c4b6380162d8a480c00b12011e0e005878289b3002c26c452f801614ba5a7c00b169d26a600589a88e13002c3844101801604024d0c00b13412dce0058b72903f002c40f431380160c4a1eac00b07a90f2600583c88e0b002c382463b801618ea50ec00b1439271600589c48493002c12448e58016239219bc00b066d24e600589388f03002c3c04b6f80162dba5bbc00b16ed1c6600587189087002c421478980161e22398c00b0e611bfe00586fe8e0f002c38344d5801613525e1c00b1f212e8e0058f7881bb002c06e4031801600c25bcc00b1ed12d962cc8a50967b0e8c14b8a04933f166438f48cf8b322e04467825285e318e433084cb133e257c14f86a505e222c255ec59910fd1dfe2cc87db00161b043bf4a9f8d8219ba313c62704a50bfe36082fe939719047d5488585462f0c178828c85ff002c1e98c1e809f013c17f47018d82301a296c641014a0b3228cc2f10d9e0a7c2968b9c81a314640688a9e8af3002c35f88850cf20a1c17c87008a5b1a9c4e585790a592ab60058b8303021c7c265862f072212e411884d5012f025c2784793852e1e4c3ef489d889222742a449f3815e20fc025854892d702bc41f804d0f79214e35a8852927f24fc1c88b82927f18cc26587cf0462174425845f38e3e17cc358888c920b145c2d6488d89961f3c5d182529033002c29b8b650061187e2cc86b10d4a093c30f866e81c7002c07147ff8b321702337c59905110efe00588188527002c11987810bae30f2089c301006503462eb8b7881872cf45fd401180220efa032c66f1109018e55e81b280c310c42a140218016049c4b5401f80560a4c55e401382260512005c933111a030c009800b003e018c09a837900ca0184068400b8ffe002c6268c531559002e0618373001610f448280c3063a01940308013004227cc06187ff02560aba3ffc013003e3154097806381860dcc3ff890501860194031893f07f20d8262ac0c316ce22324f9c24b04f524160328061189a09f2481c6330e5522261d590ac8dfb04ac37e86b50a8921c631a82d890cf34d470d81511cc521261d289f28187313406148278d6a1522376c63f1eed153e12082e28a9704ac2a5420f8c8e2b3206ac3b1014a190416740d1848209ea061c0c30eaa1ffa061c0c30eaa209a061c75510ce315406880c300c6018406a820f040e1574095814881ab31543aa884901aa0344032806300c20fac482855d111207bc70e88710a9e24ec1b089030dda16b262ac7550015314e09583af18a31524627c6b5069931361b78aac989710f428d49a38742141a4b6c05313451cb61cf83cd16ea1cb212bc2571b1625b47a04ba5966e3c8a300c22d04aa0bcc5d2425784ae18046c147f58c7a1fd2624c1c10e35311e21c81de988b1a9c2b086f488f7043429f847a9887173c10d85e296a70f7445847fb810a1fea4e3cf451eaa11fc7af407d80fa2d4a2bcc5790a1e272a428c15f0df114a6065873b07cd13e63248850812739946e581911c9501fe27c84e30a52271c049407b80fe01ec0408dc2988315742a54c3f9ed2152261ec6d30d6e14de29c8537006130e62e381d10b812d465e388b696431f7c28886f2852315ac14841c7838e2d422bdc2d1201a0d8a1c7c0870af5045e0ea838f022d2bae5758b2094eb16342c58a749867175c269822e87af0a341eb8286967b29f42ab88c6966f) (q (ReplayFast.packedGroup 6 0x156c0614223844609c2627cfdb0ad52e2e53f840684af0ddc061806b1ec607ce12b81f2966b1d34561855b16692b0e1bb80c3128e16947af4547866e2b0a1b6cc4f0a8d09c61d382710da20de41b68b8b1f720d4c35486b3008a331a5c5c36d06f20e9c405c26f17de10221b6c2710da20e9c3a58c8706f209fc7ed836d04820de44058b8a86db09c42e886d106d9321e5af826104820ca41bc8fdb14ea15a45c5c8cd13792d8e3cd822e95230b5416c49df928e3c3a179c2f30535216e4278f7d05aa175c7cd484f85b208c404480e284e30e9c5488271109e206c1bc8855a19e0d4a427c271152217be1bc85ee89333cd479684991aed09c654883a7109e09c45f78712909f0de44058b99119a06d454883a707260ca4120823f04fa0abc38e85ed06ba3f2c663482d8bf61e6a405cfdb0ad1201642d884f105a202c40284b510a90db61b689de966b3cd46c8848d1ead2a36016801b026129fe06380d7041101b66c78f551bce3ccc64e806c92eb0ad44ba4a75874e0cc4361836307a229c619886c3190d27f620e8f9b1715277e1d38a8c928f29c44ef8a7514fd11d66ab84751ab1095e10a894681e303c412b47398e7227f22acc8010ab221ca58cc643166a13ba57bcaf7163216445a24aef8f2201dc09683529307260c67146118c92184246ec43116c5156e577855b0aaa2372577c8eb0ab22bba676c3a71792150c2a28431024a111622283be99c735a478584811df92b0e636834c95232a442a98b9911992a461bc87011fb615a44a884fe951b0abc38e86c3021925461d383310d8623841e8825d190d235e48888d71586079c61a494792a22a42489c8dd15de079c4894905856e3c62372c285128d0d2e372890484231484554405186960d34028821092330bb433f44ff966e2462122c9830155040e081824509fe0d4a0f9c1f31519330621e8cc096cb11240948736833b14d40ce48cf91761b045b285990cde189c28882e9119e00b40c148a7886e229a66cc4c10b81333e29889ad082a0942654c339123624e262dc73d19c61cda617d0e90b8d2ff664b8544973b1c2454d469d816e1a725bac0c909552cfe59f8bc296c711141a649ad8a6226b40ad48758d9e20d43a78fe3086e229c36e85330b8230e42e380bd10e929267ca813e943304a4091870889fb256c50e84fc92cf30bc098491980d63c4a483c24117d517e62fc8218920718dc2d448a78fc2196c21084b691231b3c5fe47af88862f2a3d1c4591d8d1da6393845f1952259a0ddc1bb14321e8c52444458d6a11122bcc7db0af11c661ed876883bf077c38c41618d5205823c9c6d1120514061d18792859f00b428041df8b9a077a166c5330f5d001e36c86d7059e001c166481f8a7a2d8a072c0e511211c76198871c87931cec1e44759a02e2e72357cb75103d09261248cd88377241c45381ef123102ae77b8efd08ea3c2a047c12b0376170c1bc808f185602aa27fc05309fd088e1bc8759025a316c18e86af0446333a675c5af0b8120e60e084ec8d5f1d6c11d8275008601dc41c80c70d5d2fce64482e901b204dc5f941618d6a05845c04b9581b22e52667c23b199e20e25fdc6b50a6a14cc3c0834e811f2fec3d7808e99d310fc3f040b59f52082407d80b504f9339e173827699c710dc2b54529819a14a266fc3310d860dbc12e836306ce07641d3835699bb08fc0298352970f170c5c34445866a31b42228336983300f42b38f1097930de41d386b50a6a14cc1df443f887e10b46368b7906152eee11e831d04fd2e9e1018adf02162e9a3bbc649155d15e62cc857881570ebc1bc820311121c84047831d064e00b400d864301561cac81181ae857f0afc3bb4aeb8aba1d343a784bb19a610b417447518c7a1d422dec1e70b790f8621e87f0868310f44224273886e13d20fac27315d505ee1a083e102f608620bec5390b4605f40fa4acf97762f2460c8e3892c7258c567473f8c7210dc39f8468822f045c0ea813706992e1e0958b8699ab166c05b408f99b208fc1198cd4807f00fc0474cd9875e16541a98127066d33561d78021066e0d3234bc1fd193d084e19983a11f3a1a5c10942cb85960b1a4f8c9f10001334e644873c82c316640b0486b8f1e17120b0c117050d03c6078816110d635ca4c1c9831ac6121c77c4ccf808609fa65fc069197d333629b817d04a1239621a88e4968f172403483c50bc22d1c12f8ca4992f177464b4ccb8e8a1c1434c4cc98b0e32fa3c2c78509ae0a220efc43303bd331e0868130880b02742784313862608141d48404998b172447f8413168d330e1958454997f02dc22a440d87c61032652c4351949179621e855d00d2179465f8542998315743f085e5197f14cc65ec535196932ee29b824e99730dcc18e8888996f18fc7d54cb5848608d40184cb3939e0c54121803099570f3c1b045e58bca1ac42a14ca98b9a173c63648938c7e224a653c36104721c8c19080c510dd32962e484490bed328e28b85f499430ff42e24c9f8b361712083c3eb0b56379c6c78e35020e395264ecde71caa064473d4c9b8f0a1a62474c49f04ca23fa454c8a903ca07ac4744c978a761ada543c987027d0b2e54382ca992b01a42f485e308921c223a8c4430ea22f52649c8230b5923c63608a05027623c2617cfcb021922ee36088ba93471b544d1477995ea) (ReplayFast.packedGroup 6 0x14f405a81170d4a06242d280ef00d2319410e89ed04ae01ac169425789921532077c5a501de0f3c17d81f300d60bda0fac21d1a0906263e6891b18c903be2d2821d03ea0d8413082d104b6055416a8a9101dd045e1bc8b5f068a08ec1d3803b03360f4408b8145054e0d9c132825700d231940c4841b0ca9095e2d28379043a3c5205ac03b0ac214f42a08553024a0de44a88b5f047e090411d83a7015e02d412b83d1022e0a9c2d28aa3043a254c5d7808d123d095e35281f506c20984168825b080e055454882d504ae00e417bc21d05a72cdc68241f58642100a077cb371ec902d65af823b047e02bc1bc8951068a09041d3803b07d2066c1da83d1022e051415383670b4a098413281670d6e0b4c07780691666038c10e8b37016a07d4035868f1dd10b4e7d481c3094d03be2d2814d0b5637ac6c98e7f01de395a0cdc19b06420d92164c4a104f90a9e1ce8282831306242774271843a3c3a12bc6290072056a0fac5a503ea24ec49a88e68493101c181806d007229fc40c829c80db01b4203422382e2088a0a6cd691cde0534715422387960b0210ec9c313f226ac10dc58b15f507fe3c88077008a0d4a0f9c6331521073616481c48373132425e41b589da13bc3208633163243fa0cdc36304c2101a05ec0f1017a07120b4c1691bc902f62a08936811f02f4047849b091e12546ba415d91721bea093c48d09023b6a05ec08f017a12442448d8a817b35e424b8f3080832fbc42a403b80820de401d83a710160d4a020c379007601041d38127219e1f5403b403b9fb600ec020837916f615a201dcb99008202f40ae8379007610cc153824880770e9c02080bd02ba0de40cd8fcf018606d45af805500761144014802d082e1e0c4de419b8b8604ac46e415d817a01045b38b87089503866d08bff1b7102f6020854b119a29ac047c499011e122c2468d90811f361c2498f5680b32a3c530852514f900ee01d8041017a0164047837b01c102f65cc803b00820e9c4f880bd02561bf40dc8544817b0e9c02089f10076233422581b50c721caa01dc03b008201641bd8c53011f30ac2b24059874e19940208569011e15aa01dc37900760ca44a8879b0d3d00ee02083791f9e2e6462988cd036a1cac19183a70cca008c2f7821d13e21a1c3f98377055e206c194895111da09f40fc81ff033602f4190869f05ee016434284f70a2e057412989471e663d4401d8f54838f3d447b0860f1d9501061bc804083731ab429980550a0e113a036ca7b0581010613883a700822bbc19380fb081101061d380410da21d2c5af806d008209040dc8793168106e61d3827100da08cc0e381b904fa33740208547005a1b441d38331039a14ba0e3ccdd011210542a341b9862e09841198241074e01b466e8fdb008209c4157870114ea062c092854110560adc3cc8c8910b618cc5a080e3045e1dac2e081c5158501b65af80410da209c41d3823f046601b413e81b9055e0cc40e381250112038c5e486b7039b0d7420041c784fa146c0e3802903e203c442c41c7855e049419886d1074e2f242a380e3084a1adc416835d02aa08b20dcc5ed00db01040dc83a704e208cc11f80890a8e133c1938fdb04c20c5c06e895109a600b443d82af03160f443cc836100da0c8488b85c483730984119823f008209c41d382af0e0229d4092818b0f3206e41908c85028906e6198836705b61a944078165084a151a0c5ca9d078e061e391836082d3125c2408dde802300441e0416583822d8a072c1c10f361c6a070c3a70d921b343548541069901060208b5e816b23e457b893a81632c342c88af28083010413880b504460e9c1578945066204940c480b10a7e150407080e5089e0e4c194841902ce1adc1ae827c82bb34c46a98d151aba01fc69540e5902210d40a080691745038631c8bcd19b102c602083a704460abc0c4875704e2049419889450162150c3a687470d4e1ab435888e117c20f1c10d8bc913fa038440240b1808202d41d38223055e06243ab82710abe206c1948c6312a207f413e869f0f360bdc07884e514c101fe0df80e48083010413882af024a01fc2ef843517461cac034814080ff09c402082af0a7e04941118701016a01540ae8747046601fc5a7876f1726254415b81410e56190c21885c70b823e6c058415d8a820aba020c271016a01042a186a70a661ac4356874d074e31441a28125025a1c045f088e104360f447cd8cea81c315643f9407f853a0a8406380d701b60f22020c271074e02d46288223031209042af83a718a204942d881b9038213bc32186f10e562f3452c814102d2062c0ae8165030e2cb4020848b01ce038403f41b98e0216c41d380f1037229d415b806b03e63d747a58f371bda365427384fb008211aa0dcc3e904c204ec12e84090ede0adc03581f30b7e07343148f5d1bda3b3c7758f6500b238dc53b82d30552071a0cbc94912c9062643d90fe816b2d7c13883a703723f6c2b58241047e08cc40d8393065229fc7d481cf041203045e485470312104c34f81c506ee151434283450169062613881b910360e4c0e7820901822f247ed819680db09c41d3856b06da04940618701145616940c4825703da03647d4814507d616ac03642578b4a11dc4ef41b984e2156c6278fdb0186090415b8b351b22095c41581b88ab717b41308a748187))))) (q (q (q (ReplayFast.packedGroup 6 0x95c26c814305b60d841c4811a830b061c1454107881e0614083453f86921b721e5c249079612842a24345889e242450e834485ef14dc17b43db87b616e229ec2591879041e2d2810684eb0cc42ca8367223a09d214cc729024a04b407183310b2a3e740018531028231b412c8229053212fc11c836103b6192c0ad42fb8112030402b425781c6095c018416d85a20bec531816d06c112fe4ff8ad5050512e625f8574872300c426984b883370e440cd452f819614a4407814513c11116092812d00621174222450d866213945bc81250a8909d6198836300061ca47ce8ffd04e909de12c827705cf04841738ffd072e08a2254c6c107c6096c1b1412b846614dc095878085a7154c3ff803c8537154c132873909520dda13ac36702db05b413a42138da2038c01888a3045a095433b829a82a30cc41d08f9d046605441698212882f1f0420b44318db21b6c21885db00621adc29f84f289f7157425b844b8f1e112a1e0c5830db61ca40968b7b04ae31b412c8c3d086e0f0413b446b97f6307c4ec8fcb08d513de2988c8109ee2a0c0a344f78f9a320439b8fcb0a5d13a639481250b061b043678331086231b412c8be4886310c4451865a89cf2dec29884b10996051c62d44e58d821b3c07186b717c209645bc44cf8a2e1bea149cf9d07421cec198829289932eb445d8599153e0f8c32e8626897f1ac441040d18cc2034414444b18b32187c4cf888d11f512ae1d08208894707bc0f2891c85530aa414e81ef1239126e5968aa316562ccc3c68b0c8933157422544958b8a0c945db8aa4892713a425f83248923281c0a88184853b2314154890a82af0c942cb80b70d3d054606b829d1435053e0a88157029e34920a8cd3902a2387a0b9c17301b9123e2168c6c891b04dc0ad4223844622aa244c1eb11d505a60b48d14890b1e6c34c448189b21a720c4c4e9031200bc1a2447d89e6106223bc24115361acc1a7446b8a5e0d3a024c04908c31d1403b436d969e045c1b6445180ea1284225cc39040e171a082ce111ce6393c0828d708837106c2a48233047e092208bc5d9022d11160968b72887f105446085f50d9510ae43580768837209c1a7441997f6152220bc3c104fd102606b850918d10fa62e886570f2a0952142ca0b050a254a1e5c2490a910f262278909143a175c1b643c1967613d208bc0e3022e021c427423b91062e245ca867c83ff0c0437441c3883a3e6c0e1404183fe010443541978476065c79043a795ae1b944f7433f867e253c4aa439d8d4e1a94212439384821ef21bcc5d704af27b412b436d8df6036c0104353818e0324341411780d6038c3108617019a045a1a2c5d702cd0cfe56e892515b10c86190847d092e3612190cd8d090a3d0a17bc4d308490b1e5fa82c685e70adc5d242c98c661534179822c8563204c142884080b32a8402c42af8c6613d2129c20b04a50aa60f381e51495094e0dd8c26849b2de467442498d62203c5bc423b9d823b641548dda844723ac0f588c48333148c0cc42098da211820f9c431088906d63218bcc8313093445e84e901b60a7a0b3c62f130208b20b2ca1d1302222a0a0c02d0257134c5c9412181ae031419740ef83da27d40b240038e02000a057cb1f1416247c579833f1619016e5b4813b04f9014659b8f1680430a6c548400380760de402d8003065211547c38189159500264888abf13de0d4454c4003855e0e9c1bc805b18c600ec5af823304760d1400181210e42222410187d900420f1c1e883cf04c209bc0a280dd06ce118c2e286a3094e19542cb8f750f6e248c5e84003800603bc5af400380b62d7c1198009047e090411d83a700760de40578cdf011201a4001872b0c8610dc0da40038282000a004c05b0f262d7c1a28241074e0de4631803b02ce062438e8051004a002409583d1079e037425185130b81062602d8b5f1fb60904119888f015d059e5af824100b600ec7ed855d159504ae200826106c102be01d843f17921f8202dc05b055d01fe2b382c9183d01b618b8b8a80b72d7c11d8233074e00ec1bc8fdb00da1a1c194871315ca43a41e383d1079e0bec31480af041204840958567007a0514788806901ba1a7c27b85110a2e094c10e8ecb1c6a39546f38ee500b601fa057c0750f7217b44b1406d96be0de4057812102ce0f1c4248223056201b20b3c0af0256048401d8fdb16be08fc120823b04660de44a88567007a09240348c6503120f441e782fb02ce254c0f982f70a6e066c153806b166e190c0d08ecd06122a5217bc03d0ace09c62d2827083130de44a881211fb60d1411d823305ee062427f42f781ae0b4e12d823883130a6c0c44249815e0de47ed812b183107ce21584a30a1a118c63c84ee833730cc25888188313066c3528a9103e6329c130815482cf1b4459b887682831b44035809904de050208bc5d7109e3e6c34140af96be02bc077cfdb016b090456540af815e0f1c39d812516be08fc11d823306f2062c1308248815f0de44a88b5f068a00ec05a80af086e3f8c67686a70d5a1ac429980cf17c202cc4bd40af807602d47e8812516be08fc120823b046602bc07786a70a8610b4447803081df0de44a88b5f068a00ec0cd83d1028a0d9c130826502ce03bc06784aa81df08cc01d8c650a5e31ba05ac12506f225445af823b04660e9c01d85410ac2) (q (ReplayFast.packedGroup 6 0x1ca41428549048208ec4848b92801324cc0c480b500820124001810506de01242c186db0312010447b80bd02ca000c19880090c7616a4015810916fa05b41b28275132a096c1f380d90d0a1c5c08185b508a209fa004c5830db606240b28009034e240a004c0490312010400440f58bce1a9407a4009966e002456b4189808201240018189048204120c4c165025a0494020804911ee02f40018189173a04120c4c36f009205940208003020a000c2c186db025a049447b80bd17b60cc431d87090bce150424782c904b208a410e85a50416030c20482e7201a26ca0b2c93306de012402087290482000c082c16f093503c615b8d0881df328c34140418082153c03ac933159501061b7804911ee000c198804101de2f6c092812d0a5e038c07886bd00ea08742d2820b015610242518c3681df0104239836f009223dc2a7833100063f5c39486db046608fc499841b04920f2c216830b043a169410580ef11da1c5c3dc866304c20cac17a81670d4a0e5c1b385290afd03be1b680ef11e6221c325814302ba0d6c0b7810482bb31cc1cb40ef8042036c0ae404186de0124368800306620a14092812d0a5e038c020862f01e214fc07740f18da22f8435b8259049103be1b7804911ee153c02089330c5e0624142812d0006049429780e30d4e14f40b285430ad603bc54087b904d203c20b7c52b166503be13d90cf085501060248285025a000c1b781250a5e038c47b854f0da20cc4169823301de092435b86bd056e010410e85a50ad6030c4e38ac280830dbc02486bd056e0d2447b812d024a2f6c0018041047209841af828d029a05bc540423984fa04847fe8238865f0a7401080c714ca2092169c8f70b061b6c61e829d84b2096c010428586de23dc2a78fd70e521b6c119823f08360d141e442458db6276c2f380850e11084e5518b2d1416247c5868577038b0a1459641398d62175c22785488127095411686770f2901261fb80490126233c36783310d8204e40c18567007a000c47b8bdb0156082c20484a31869060e5f988a3191104e600180490126233c10586c106621b3c1b787290466090411f84f7071209840db82d30ace28e409c88db180e0f942118fcb030502ae105851880930dbc0db86c1012623dc1b783310af6012405581038ace00f41d38c828157024c47b80bd0156000c360836f066201243678125025a2f9412c81c318da2de4451845d084a173408141bb8d820d9488b8286820723cc52784a3092902f644d88071082204c43284b5110102ae1b7833109521b0400180490416024c3948241071209940db88f3110e0d6c45b828716a219ac7d7404986de06dc0248acb0092024c367836f000616ac055807506ee040c19886c1071212a445d858714d206ec13280bc83770964198812d0b061b6c23081bb111e03720ddc0c118da117412241038092000c03a837706de024c36783310e521b041c48233047e11ac5348265168203c203ac59500ea1262055c36f17ba024c024836f0b561b3c321810317f204940968343111e1b041c48259038600c4126845d06ee0adc055416f9f4602f2081c04901261b3c1b7800306621ca436088bb046608fc52c846b011206ea024c36f009205bc1d6810282df024c2c2804915ae2afc54c89ef12220e9c2bb40f58a0a1b6c42e85a8809309042c286cf06de000c10980f508ee18dc54d884502de0d040248485024a1c242a081c510bd084e1d6885681eb09042c280930d9e0dbc001850506621ca436088bb0db604942bd8a1117ca096407a844503770304103844a81eb15042d4409386620dbc0db80930a9e2b2a049c09306de1f3407a8125025a139207ac54f01260dbc1a686db0dc214c439b873d02820dbc1a7823f089e12840db8bd30006082c3e688f3110e192c07a40d192260a7422c88a881270dbc049854f01a1024e049836f024a04b42a784e5036e223a049c36f069e090404980d1836e2b2a049c36f036e0dbc1a686c103aa1d6c06884a90db60d3c555823f048208cc00185c3041603d40608069100e212c40988a1065e024a07ac00306de1d6c1a78233048208fc555834d0db612a42e186c10832084c2dc850d121206ec48f8a4f041617bc130835b01e917be105849d12ba2b3c2f88b2a8b871b0400188bb0b860304403881311420cbc10380690126212a2e1c3cd042516e61a686db069e08fc119875b17f6046c10945ab8abe3e12225c0c1019a0cbc22545198a3223121e6cb7919d20f322cac4990aba2dd2024c4510091146645788cb115619b4475440984161022284c7750c5506ee10581bb187512565518b0d15e62cb428c8b1e851b23e445788c5119622ac180808d173506f60de900d0519112e06680cf100e200442588131136228433f87ca881325044858a33053a18aa0ead02d03aa075c14341a780a6069a164c44b0b81041e0298569119a2db446f82c9004213ac26280c701ae14242048077020d123e21a8c6c82af228c24a89bf02ad118e119873b12c6123c1ec84cd08c60c9425384d515e115d64ca83628acb02dc0a94561825a317c636455b97f615122acc12d024a10c22a6c8bb0e09152e07c8a5e87131b043678be51f962f82186c5290a6e12fa12bc52f04ad0b6e16d811b18160d82145c3490a0d061e11f82330c5e0cc41868fd7170a1c5c17d832b04c2) (ReplayFast.packedGroup 6 0x23dc3bc40ab808223dc02980090e7e0dbc00180ab024a04b412b82330a7902ae004805300820cc41b788f70e5208cc11f8249015e132c5c181670156192c51a40af80820dbc3948233047e002447b80530c72000c1988257004a1a6433180ab05b6050c2b240ab84c2054a029c0ab15960104055805306de002448388cd0ad213fa055c0ab06de002409680b104660d24057891b0f9a151a057c04100a6000c05784fb166e01ac05a40af801202bc0208053166e01ac1b7890481630024055805300820cc41b788f7000602c448d87cd04ee31b2058c0410b0602ac0298b3700d6002463b80b1114e02d62d281f4816301042c186db001202bc096812500a62cdc035833106de23dc15b8c3d1cb209641688431082e3b3c1ae854105e6300c2b040af84821da2055c36f0e520904565805300820dbc3948241166e01ac00480bd086e03c2029c04100a602ac565804100a602ac004863306de23dc00189070726172c08340ab801218cc1b788f700060494096852f022e095c11983c080a7014c1b780b50e51014e020836f0e5208fc11980090c6623dc12480bd086e014c5c1832f0c961a940b2405380820dbc3948233001218cc11f88f7017a0db412084370492151419880030ad60cbc35280370256096c1688261015603bc11884c509d6014a055c1430e2a1dc2029c2b707ce16bc0b78196808300241b780410c72014c3ad8551063e1aa419a87c31109014e057836f0d82002402086cf015602c406886c10c721b3c4b3805316250346367836f00821b040578009015602c400486390e8a1d0c360833102620094084869906ca0f9438240b1866200242838125069218943b482590ab102be1b783310d820024020872908ee08cc11f80af0c720bc448d85db05f6301a057c0410d820cc400486cf01562bd42c08c7e815718e4370404990f61a82020c8f7009209045658049048208cc360833106de1b3c004804109ce13da020c04906de0cc43608009000609040558041017a04943128265047e08cc36781c30692047410581bb149e247c1f28357015e01a415b8655006102be132829b029a12240574041886e20ac15b80408157012412083310d821b3c00480b103aa0ddc15b8a69015502f67eb86db08f902ae505891f16562c34579815f08b2394a024c04915960dbc004888f09d101260018009120e1da4024820b015501261b785830d82002436780490e521da448385690db613242e08c2f0981010610583770ad6030c02080d11e8d02c62ae8835086e157443a8c2f055d012612087690726172c5fb8433088e331c024834e815715a446688d6809318f43598337088e179a020c56b018639f201bc2650aea01da006c3af0a0a2b2a004c00d00120ebc1b7850501790036616800980120e841b78f9d06661d6c058840b047e2634630836f00123e7439d804907420ccc3ad80b1081606043c0824100820f6c4c68aab0006103c0a8800d041600dc499846301560a442b583eb064a2624577403780120dbc0248f9d07420ccc3ad824103690036058836f00123e74199875b00920e842058181008205441ed898d0e761e04120823f04662aac36a8003049a124c0718933006e12ec2e3800d219e2ccc4a98aa3165a247c5958a81011a194c1908168806f1b5424981810a82055c1ce835d099a00dc2e280b7219e09f2071c6430db902c6058836f00123e7412080bd8eaa2b2a058c00907421994024836f00123e7411f873b046614dc1d0854709a609444c681251032445c1998a970eb602c400180411556066c181818504ca098405e820b015626242048103094605341c78688817b0024024836f1f3a08cc11f898d024a1cec29b83a10a8e134c12880b102b20ccc3ad824101c60474126849305ee109c5988aa3123e254c0cc8a8080830dbc0db80410179040e4958aa90a12258205ec36f001202d47ce404992660122058c73b024a2de40718afe809300241b78f9d016a01241b7800906661d6c7ce8003074208cc555823f0e76093410580ab13ce169410e8409094639b2024c00906de3e741208acb00820dbc00483331f3a08cc3ad898d0742124412080030cca0adc02483330eb63e74555898d0742000c16081850e4629ec1328261029a0a32024c665056e0ed44a98b31149e2cac59980b103fd0106004833306de3e7411f875b131a049414940099266057400486d30662040c024818300820904082404180121b4c081833102ba01240c180410b061b6c56585a90bc610bc35880bc809300240ae86a7020602f40248a8c817b051c174898701b204dc14140498092057400486a70206010400180bd15d605bc12984bf1faa035c246410386de01242a7800902ba040c56541658e5208fc119833100060d9c1b2825b061905761b780490e520904004804115961ca412080030a621f342ad854906161284216820b0f02057444388f282bb192c0a182a682571a941b3814302b9041611f8966820714c43e68141024a1e0414c40419266010207acab515a21164535404180822b2c02080090da60dbc19882410a0a0d3c36d893701e90106004836f009223dc249804117b6049409680bd02062fcc01782a11546247c4a98af316560714540808d08b23702081c7cd02560a6205ec12d024a0024120854f0a0a2fcc21a824480830024298836f0092))) (q (ReplayFast.packedGroup 6 0x96412d87630a6e0a9c15181770b960664018414b99820a6411a85cb0c62059c14e80210386031c412410f8aba12dc1198c39048a16ba006c8390019041e26a810f178503b6101814b07561c84499810701d90b0666082a19fb62662076c0ed166e21dc09e40d782820a6449981050c7a110c06b8a5d166e01ac150898f1915050637886310255035e31e844314ba050408285cb0f7a008415b824301ae103c4e241418de218cc09540ef991e03ba00bc6c101de0d1c1e98c750db618ec0a08189062a005c3fb8c070b96305a15fca530c750ade14e8cab00410a2636185d313ee09742e486d717c102fe3608661116202fc144871b07ca0f743ac850f17c50abe2e58a9085371b0c14d89d4809b0134521429b84ba3312129c5cb0c0d01b607786db02821b043968c55053201b20a0cc7510fe0f4c14d825280db0504036429983b20a6214dcf8d03b62c045b842998d8617245a6825d158a145414c83170d02331428d429984ba17243618b4d122e266c5628515177e32d4209851b0bc22ed40aa406180c22e3c65e8bd48527172c4af42918b1e16dc3b089d0828314c431885cb1902050444e8938851b10cc22389388453114c25341998c6a134c1148198851718bc26c8698850b1ec482f4277875203ba13ac15f135d095e45282cc84a731d42d3887e849b04a44b685488493169410e8059018615ac7aa42458c6603242628056820f236410183ab02960824076c8890e4212b418b83d1020e03b211fc6b10d6a2f82081c723020608fa04dc6330962026c26584f0842311e41cc84b680b301645918211151d090638f895f0f9e2e0c4c481d7071d08fe29882a6820b0d1c1e98c75117631ac2a6810501b907d636881f484771a6c13d8c3d008a1522031c09f00c5036606b80d90d0908e6015833b04b21892116c4371fc620d41708796840303fc3fd41a983f6080431981a909e2022426284808453133c11641998b2606620cecab309e905ce41180dc820f14c40b940ed825a041c7f640a38e9e157411440798ba218cc03c80a30996246c07687cf052a00c40ce84050ce508ce21b84b70aba1f8462085c7084243a4277407980f2065a051c0a30876218a0cbc4cb0fbe140435881968453132c3198531086e0c945c181d71925084e3178fe483ff16440c941f98d822d4a0fac5d1135107ce04684b31bc507661e9887f0d7e074a082c3d30d8221fc0e983470d9e0dcc33b825b020a315a0e9c37304ba283c3fb9116838f0f4c64641c586522f020e1c327062e1a5c06e41418a6205020cec017033906fe3678f7480a70cf402941178baa045a030c53300c106ee6228fe0836f27dc5a341b58da218020d3c123103d03060608312833b032c666406780ce2a720cdc6c117cd06664198818832f2ab449f85f280fb06fc03e418986762c6a0c3c7bf0c2505ce3ec848302e506163ef8b2105e9060e41f8b6117b602b439b886a82df1b4c3e685310e9a29bc652416d8da61f3429889a882d31b0445d8cc882cf165c268832482cb26e41d9415d8302333a0abc13f076505463588a190a91053600b82c6828f1124018414599a61cf43a6841517e504c62a28bb91411018e00b812900c5041e57e8106825b080c1d58ae882570ce41cf83c70ede04ec0c241278d822d42092c0bd0e6d045e19d892882231fdc88b836080db0f4c1a3806d178d041e1018ba7189904161b986a50d660f4c2548b508207076c0ad40f183f22dc2077c3d30d822ef2071c6a70339034641888e4817f198459440bd914a2fca05ac4cb12be1f7c37d851701b2189a058c4cb12be0d4c02b40af895e191438d40ab8aae2802029c6c100a501fe3848c0680ef27ac2598a0280a70f940a1836a808303641744037809a0afa009c4af097900262ae88748007002400183a106660dbc3618012800700241be80028027097440b8fd702121892001c00906de00dc001801304ba0cc440b86c306c607640a287230a720a9a009c36f0662002412e88170d7e0d8c0ec8b7f00061b4c01b80130e46103c2e8842318b62b2a001c03706de002400180410b4a087419886c304ba205c1b1862503a607642948ffd0056005c0168109022a20f400983e70e22174406d82f9017e014c2ad803d038e2b5a029c07f0ad501061b7800900a60cc4020405380121afc367803706de23dc198825d17ca30b45bf8be10056009400b81250ba2307c2ad856b086e084a01bc03700120cc41b7804196fe2b2a01bc36f0662002412e88170d860d8c0ec8003185a192c01b8c810a621f342ea8b810c4a33a44ca8ffd002e01dc2f64037985a000c00486c306620dbc12e8363102e076441e8b7f11ee2f843128a71081e1ac42ea85d1004a005c36d8729061615241e6843f00823ff401b85ec80831b0c12e8363102e12a433c857f09e203e483285ec80130dc4004400d9362049c23a4009808200244d1800c808300341d08505008230b45654041801200341d0858304660dbc7eb88f70666014c248823f0e7614dc205810b077e131c1278041166e01ac2828a8d03e602ac4c48c28815709344824053801a12ac00440418742160c11f836f11ee0ccc36083dd141a0a4c0888364801b01040068c2d00830104057805300121b44058828b01560b8c56540b18012014c020836f11ee061c39440ab808202ac057c0530012) (q (ReplayFast.packedGroup 6 0x18dc2e585e108de260c062863717ee046c08385c08237046c2af897282370b8c31b85cb0bc2015445f8bf70da215a41e286dd0a7615044d08b6f071a050c08d413f89e2015c83280f904f102861ec8990812f08940508639099612e460289970462068c0bf809709b1028611b82250da618e449084c3027e15f436e8227027e0224354821903ba0282113c6390da6248409f86dd0986022438c80a0844b18e4117823709960bbc11382250986021c11d8421048a08fc2cd8564848b18e436986990dd61ada11fc22f046e132c31c823b05de130c5708225045e04ec2d681dd03b62fa211dc6d3124204fa11bc63909e208bc31c88ad00ae18e436986dd01f22e12117c3a30c722f3210ac8531f6108063fe8b6b102907de2ab858f0b6507d6303844308be0542087c55d0e9e043a0d0c59d07a902c602180b0825f012c08581a1025d07c649988b4813f11541378637129a087c20f809e83db1ac42ee854883c31bfc2cc866f05f20a1a01ac46d0069077e0418140826b31ec2d2410988aa09bc54d4045925a15740848045000604d20e6c56d117106c61b98298833b0dec41740f593d2000205ec5ff0c0614543a040a1816e2e1200fc63d0d7a1b4c42689e90b92111c14686b7180e310c1f9401b800624bc4dc823d0dde24cc3d78bcb105615a4466801b01ea3d1a00dc19712fe182456d40078762001c62c80850eda042c11e81de800f1fbc003802f005a006c27e4007800608f400f802b014a0ec4003813c803f029431f84f101421f740e684c312b6110c1d880bd1f360674296801f036107361d8863f179a1292082c503020906e653282ca836712cc27c41af8cca267436e41a383020e420cbc0031381062e2ab8284811f07340474183927a204a0b3c58f08ae2aba09cc0031599006600c8bb0804f15b42d240258222008a00ac0030da2003c0b380030222005401287d917ee04bc0c181390426009a09cc3a904c5009e08881670fb22fdc00a8003004a04bc0c18027079e0f4c1b9824b031618cc0cb81391f0e223a09cc089010e08bc00a8025025e2fdc09c881c832f033c5e086828317033c044808709ba0a7a0c1c069010600540438027010a0f4c1b98003063a0bac1258195127a200a0b3c37300060444368800f010a021c0348fdb070621020a7cf0309c6375a0a5c63300ad0506001800e82230ce417e80030da2003a082c5cb10760e8c0cb82970de61f7c0dc86af16de11c4392839b03ee07d2076c7f907dd035e5828c0081ab24cc53940c99892275a05ec247046e00c205acb6f043102ce044863708aa1a645718511113225342f188b900aa02cc2be82010b8902ce66a8283046a14da058c1b3035e042c5c6409f9936129a039c0030cf501be31980b5016101b621c800080c330845b08b9a80b71aac5ec4051838220ac276404d883a1e1200bc14f0f65003e0598017001e0b041508373031610f414487f10a361c3404f8a5919cd003e059870d06e602cc00b823f00b601447ed899902ce01342d8818b053208ec3c8826f17de03241a9886b03da003c0a58b3680a33f6c2b580c30e1a3f6c1b9829900a201ba02dc6c107a6044443f405184e213fc2e58240809b0dcc0598017047e062c7ed8061020a059c13e827b06520c9c18b8243053203b405380d711fa0134452805103e202f40358b3705be35ac7508f191bb23bfc78285f10345013611f85490bbe0132028c5cb0c62008444e8bb0809b0c241fe83610e46065200bc0b304b20974026826500b601cc1508beb05c63f6c1b98cc1087a0d045bc8c1f1202005c028810b1019016e13282e304d209747ed837300860edc09d805b0ad223344c9893080b70dcc17183b71fb60184082870d00d62cdc59c8930809b02cc1b9804d00da2eec02d813305823f6c1228c550ace1c3406a405b86e62eec12e8259198210f428d812b00b61c3404fcfdb06e6005c0358b37131e3af2036c04d01663f6c1b9809f0ad223340998c551f9e000403680d586e63f3c12e8fdb04e213fc3b185cb0c620a7204fc373016601847ed810504ba0354194826105c6027a06ac0b301aa18dc5c286dc81ab0dcc030816702820b447ed810504ba096c04f8631055d027e0358b37196101867ed83730ad6030c030870d00df0164783404d854202cc026843d0e6e146c660825d1fb60dcc0378329002e0142037c25906e609fc1218c1e809b0134150406d813e0c7411e80d4809b0dcc059806d02ce041412e804d03c203b2026c373016601b40b3814105a2097455b81f1020a09647ed806f009a0d641ae827f04862de45fe8c1e80df0ca413087f505c6060c0358b371ad63c647478eff1bb23af424382ab128501361b980b300da059c0a082d104ba2adc0f8810504b609647ed8155080e09fc121804d16f2307c49c8545192e01bc1af845513060adc4e482d51286085459c406d9fb60dcc2b580c30e7a09c41b9870d00d9003e76a8ea11e323bfc0078f0c847f1a9c11f405180d6169410e805081673f6c4dd40958a2e0252014c0cf005202cc0348087112a21cc42f87a304ef0ac444d42458aa63f3c01e41c3848a070c3f04249887a05442f042458c7e173c11b85e683871ac44188b7883331b4c4e541678c7e08f451d88c321de3eaa078c58b0325027e11e863f125e09dc18e8a3b076e230c12480f1013e) (ReplayFast.packedGroup 6 0x1be42b983bb0c923f6c4ab40498dbe16c42d2868700ca007c4f48b4900d6163c612403b80ca007c4f48197134e1fac19680ab00b9007e03281a907761a1c2c786df0b62012429381650aaa03640b385b70c8a1eb43af8af9003e00ec0648acd052616941ba8f0881932b3414989ae803f191400f8a450526295a00fc6450192211c4ab801f1481032614980c9147d01260d483bb031a0e042c786df0b6201243f389a70dc61ddc322817f029e28940648a2282ff191401d817f0e3607044bf89d712f105fe7ed8a8a80931d7c57c806503520eec2c7817f0156079c0fb87ab0fc61b8c32281af007601244bb41af94420a4c51241a9a2261fac19680ab0352308c293817e8353444c3f5832d015615540bf40658352041c03241a9835e3f6c0d48c01145906a63f683950d1628b2032c1af036e06a40dc8a1f0a4e155406c816700ca28c20dcc3f5035106de0d781bb036e444c3f5832d015623220dbc1bb07763f6c51441af954606bc54c8c4b11962a9c0f381f6835f1a1c2d88a6100b2155461183bb146600ec4c541a9835224cc53041a98a4e05942aa8c23077628bc01d898482cb15540b241a38b9621c415783530371067e0bc821483270b3c1d9418384ae110c05084ec820b2cf4082417f9266231a0b4c4cb026a1c7a0b2c527052102860508a8682c310f40e140638762018a095c111025503ce33880f282a71b0c0db40c1818a03020a7ca7d1526278c4868a27020f07ac06b40018c6e092400040fb926626da07ac8970fad039e18e83a9113d019632280c8809b1664026867900ca24cc00180f501ee0c9407389ba81ef24cc04d40f58b3229440018599009a22cc2bc862902b604ca026c8b312662a7c36087db009a078405b809a81d7000c4dd409b80062662026c933153e166452888bb157a1b4c103862701fe03ec07b804d0136186436e409b8b3229442648153119d01362cc8a511176189c0b08003153e1b043ff8abd0fb61b4c5c283b3009a228c26482bd058a187c04d8c810d6e15a429c88930451039e5ae873681b319240b340b78b42144419240b3841e2722053c6370491028604b8a48813f172c533405d800607c202bc5fd01d63e92027c5631fa101261498acc803b015c027801d08aa171c45980a112e217244ea849d00921a9c13086028093013c02b84550b8a165c64f8821016d007602e8057009218dc053824f0b32007202ec63713ca027a00ec70d00ae18dc02480a7003a2f34369805d06721d24050c057009e02cc31b85c50b2e2b8200ec0a1003a24cc000401d803a02cc02b8049059e18dc31d401d80ae013c0428083003a06aa053c5310e5d02863bf8056813f012402780b3130e171203dc181135901de49389150966243a02bc057009e1712036c00312fd0176001816480af02cc31b869908aa330c28b82ed00ba1a144b8826104da015c065810680bb017431b8699198616242cf86eb0d8e036202ec05d009e171a02bc057019e16ba02ec9330c6e1a8419586990b120124059805d0b3e036202ec637062a1a8418f82ef0d32145c3868003060e000457081d703ba25c44ea81af04c2147c1d982e50431015e3c78bc280ab2b3432989cc8093013c02488b30f3e17143f280b30c6e2cfa024c9330092000403680f5013e2faa024c04912e202cc31b80550a96006c3a180a680ab012402785c5016618dc4b884f10a1e2b82024c04f0b8a1f94059863700ae1b6402484f10eae1054210850f0bba01544d48ae0809318dc0244057809e17140598637179a0124260404f829e18dc0bf86a101fe013c05986990b7e24cc001826d065226e4137800510220b0c02e80570eae1c1c036405d8c6e1a64059805d0a22295202ec04f048618dc18a814f02fe16fc65d86370d42013c136826f000a2044059897513720ca4001814f01fe2b8c02e83b300ee1fec05040778c6e1a841948bb680bb053c0b4804f02fe18dc350826d04de001440882c304c20ca405989750d322b8c2df89330d0e22b40fd819f0dfe142c00085150cd211cc03d8c5d00ba01dc0cb860b13ba17c43dd82dd1df6374477c80e70391053e31b817f0d4216fc02787e5106609b403480890106021478a8f0b1e0639340a7856f10c105fe02786370b820e643508087010601a4136826104de00d67858d691e22375c75d8c5d092e00d20abc0691026201c44d886503e6220203bc3831e0601dc50b404f9266013a02bc15700ad046e1d9881081b302cc32287050fca226c43281931101013e31b804f08aa0ffc0018b03016625c407f831901b2046c067866b02fd046e41486fe81b32edc10388bb0d09013e0018b030e1a115407f86370bc6211422680d9039e0c7c1038305009e22b47fe816900d2060a06cc63708aa1c3407f89710166046c06c80b5040e05fe0bf8000823718dc2f1831f060a1a9435982ed01fe02cc143866b07ae074465f87fb1d76086413b40b5819a033c34240b388aa0c7c08d80ff016618dc36883fd0b9608245fb8003129a1d0c58181a908660a2c63f83b3039e072c05a411b8b9602cc1048bf70c6e171422a8003063e25343a18b0306520cac21986e112660a2c26a8c0903ae31fc1d980b58c4602d2059c45501662fdc38d8663016e197c38d86370b960b8c12a82b517ee09bc13087990006024408d8f8702ff08444cc411b8cc6)))) (q (q (ReplayFast.packedGroup 6 0x273407d88fd12de25a402a8a6c8053079c0af818a801722440054017926600740058567017e00dc00b829b00521b0431b803b07ca1c0c0ed84551602099c4fd8090807718dc66540378d8202fc31b8c1114a20f7438c88b70e8a1c1200bc0170c6e25f4206800b10d2330c31d805301b9005e01b8057002d00de661863712fa103405f8003010e304401b8066802f002c00e803d198602fc09d863712fa1034360868710d201740c4863b01ba050c1f287030ee20d942d18f8d0bd22fac133826b00be005c3db80b515122c54070818d05ae00fa01bc63b02fa0372005c4550d8218dc1e2800b13ee10f41a08785043d002e06680bf0c6e0f144be82e912660074001800b006e14c412883250ad6012201bc00b00ee18dc066801d0d32199c32280bf1266028c2b5808f01fa24b2005c6370d821a6433383c5126602fc36788ad006e04a409180290e122a6c00585e0806f00ec31b80cd006e01fc0d54037806e03e43db85e880ff007405f80cd126618dc4be83c505d201dc45680e3142501de00180bf0e1a03344998637078a1b044be82e90076020c03b8531179a094439b80c107660e2c2248b5900fd01de31b80cd003a25f434c8933017e0f141748fa5007602e40418645014602fc0668637078a1b044be82e9003a11ec34c8ae300ee260c0ea826f02121ccc2f485cf060a05ec0a3408381061f34067403b8c6e0074360897d0d32199c49980bf0e1a00ec55888ad005102e649980b8819f02140d58156817318dc00e856b0171033638680bf0c6e000c367850703ea060c1d940a381460352060c15d032502fe00e80be80b7016c65b40bd8c7a2ae201ac5c90d8600d403480bd0182178436b825d133623fc2328cb48193221c02e40c18b922a1436180bd11d20014217803500d2110449c87490b9212740608cb4817b00d403485c90d862a6c30e89cf12962f5c171842f0dae1b6c49c89a915a6127424f80c11086097c08b8363201a1ea405e40358b922a145a68caf0b921b0c23285fb133600d43188bf7196500d665786c30b922d342fd899b08ca27a45238f031e16032424e849f04f617b401b8975006903264f4861d1dee32d4270882f10c9030608a810d0292017205acbb310cd02a63a88a15088600743d081f50e7e15aa02bc37300ad019e1ee86c10c6e00740fc870312fa1c642d340258152009403340ab800624cc4d740a991760d1c1e9887f18ea1b041cf876f02220ce41ef838f018223c2046c98b11fa023449840a394c229e454580f114f9021e58380a081030a5c08281a280c71ac429a85310a6601d40c280630061011e1b9812a803f084c04080870e1a0c8c0e280470d86007a043c081065217b202bc32306520f4c02b80ee81030ca40e383290d421a7c36b80b5001d01f60438089019a033c1564077832a01dc486890f123a1484780407984ea25a203ac02f0c6a176414a82d9163a0952032c2a90445017e00186cf0235015e0348083010e02141c1883710110126316813080771cc41eb40398006272200fc24b06e608e2008c01f09be149402486510c9e16c42c7803b0dbe015c2d2856d0072079c0f481e3002216b40eb81db181a01f45f640118a1e144c6728cd70102017c208801080731b7c2d88057003e14940c680391861015e00f85250b1e33d2024c58f0dbe16c455787eb065a16ec67a818d131233ec28b85ad03ae30340c78191179e02a45d5403b8d0e1b7c306864919ea0d2c67d401f8076015c024801f01921f9c3bb8b2c8077015c00f803b0eee1f9c3f5875f065a2be405588e2807700ec024801f00ca06745664065820e293202bc01f00ea007c075803b0092007c0328c1b187e149c2aa80d918460eec1fa8a4c8077015c01d81970092007c0328163183630fc593806f8a4e155406c40578076007c56340498076007c032818d00ae012403c814f0c661a1c36f85b10996028c03786b10e3e32440cc8a3680f3012402b803b003e019436f8c010fce052c0518ac68093041c02b80650c66136c2e8818d07021b7c2d88049099601e43e782d107d204fa024c04900ca174400f80f302be2be42b987a50c8a0d543c38281070d03ce7ed8a3c80af012409a816300ca03cc2e8801f187e149c2aa81670c8a015a0b1c03b003e053e0a587ad015623ba0a5c03b003e1d7c57c8b08826b01240328633003e1a1c0c686df0b62132c09a806f0d621c7c0b489890a2e052c278823105762f3209ac4cb0c661b442e886bb029e0902024c0650c661b4401d801f0dbe16c40cb85d1009204d426582410d4e053e35a853102c50126032801f009204d606487ad015623ca064c75f15f22c32024c6df01462b2a01dc01f00ca269c0b287e70fd630fc3af832d15f202ac01d88e30dbe028c469403b82ca269c3f3864d0fd60cb4055875f15f2007c61f85eb00ca1a1c0c683810b1e1b7c2d8806b00762bb468285a51236135c670845b07861e2c3bd842919a210dc469403b95922c2c60d8b2c803f019434386df0c7a007c21c89e900762d240dd806b188e1ac402480c9134e1fac19680ab11aa19342c786df0b6204d457640c9988e1ac434386df13d22d2403584390c7a163c2d880c9155e1fac19680ab11ea21e409ac4af1a0a208c09a40c98d0e1b7c4f48b4903760cfa024c01f007606ec0328b4913d21a1c0248abb02be) (q (ReplayFast.packedGroup 6 0xb402740b5807e24c2058c1d9009f013c18b832907a60054093404f807a013c05880b5007a026a05ac1970652000c2f2805f139102c6027803d065202c405a8015166d02d61b98f18816301ac3b586d10c623282027c0eb007b013c5cb837f000600f410183ab0fb202c40028140807b013c5cb83f506fe000c06481331c1e02d4703882b1c1200f470540b5816a382a064c0c901ed015e4e480571315035628780a881930324066c373003d032608e80d701aa2e5c1b980c90006037406680071392262c04680571ba903365cb80d50006033206ec37301ae010c00281de81932b7c10183ab008606b439180c881af2e5c08e83b901d503565cb80030d9e20a40a040b7972e02da069c0ab02cd034602a8544819f2cbc10d8b24819b001c49880bf0183005401f40bf8de218f407540b992621b5436886cf007f019c01f40b7800e1b3c65b80ea807b11fc01e40b5891600f2057c459007902ae2aa803c815315b415c40a7850602aa052c2510155028e26580aa8143134c055409d898e02aa04bc597015501e60c080aa80eb05e4055406f8da602aa02dc9330151012665c812c803f000c00f400192660002006c00d007900b636181d2802300444dd40138aa61c3c02e4011800e18fc1d18bf8800f26ec00889c9125e001a008cb110021001e00880070c7e27343438049032e04e4326898b105226940ff80ab00261fa44e88589133208f431f802d07c20c9464a803d095e148c4e940138c9a07fc055823d074618fc1878311102a1964302803d095e0a0431d819f029900464cc8013000e262c4e6805b01f601bc19189c90a4a00445b289a500ba155c1488167032e191403385c9136a05b2008c05b01f601bc19189c912d2273400888fc80df03ec00986d312d227344b786ed11fa07ac06b89a480b7004c3698969000e262c31f89cd105200740b08fab139200f44b78523077626943f78139040218440a98196802725a4003898b139a20a405589991372272400980fb02c200f4291805b0c7e32e47d588fd02d601e4607405b939a001c4c5896f077606cc3f78138800f273403789b900ce016c4b7800711fa01740f28bf1182625a2026c04d137601be1298998809b01344e481390c8e065c3228074809b0a944c78139139203ec4cc80eb001200f4293804d142a0da2026c691030e1f4a019c2a5131e04e44e4898b009a03ec292806f006602aa037c9c90c2a12cc3e287bf06361f4c2b886950b120c0443f896e809b1b0402680ab0c2a03d43e38589072a0a1c43f83b507da25ba01fc13912d201bc4b489c9139a00fc4b78035905200d4075407b8a4a262a03acb4d137500ce360860d0d9e14c43d389c901f625a44c7803300ea01ec3228b4d01d501ee2988a6f105203ac5b285c902de17dc2a985310c261d9c3e28159065a0a0c1288589098e14744c54075939220a430681970166322c05b891918e23154180896e8067183407580330ad6002421e812480df183403389cd139201ac658803f06e625ba031ca15032d00ce2988bd50289004e01988fd002625a4008c011134900ce01981390b9615b44148007131601d4292899900c62694037855302ce02bc5aa406f81a2150a019c0331331004e00980e712dd00ce5ab898b001200f403789a48027163447e83a30daa07ac7b7898b0a4a2d5c09c89bb052e004c0194053802e048400188fd011a25bc0f5847b00a636da039c08d175500b6016807a802f01cc4dc80168123148401e408f82ee02aa043c4670155020e0f2805c810324bc0cb407f90fa03aa033c9cd00ce272203ec5930155015629880aa80170e9402a40018016000203bc737015501960ad80aa80ab2fe450283dd033604ec30d88b6806f013405540338f3a16ea007c003001d00263a980030012003e62589ba801310dc03b84f30ea6000c03e800900aa00cc2d2821d006e0dcc656800e806f000c03e800900aa1d4c019821d0b4a01941058c368067000c03e800900aa1d4c019843700ee13cc369800f00fe1b0c01b819680ff000c03e800900aa10dc03b84f30e6e00cc03f87f104e6000c369800f020604bc025815b19522ea47ea8b1680ff000c03e800900aa10dc03b84f30da6003c105875300ca14c40198082801301f4019843700ee13cc3a980030d9e0024360800f00ca082c03f85310102020e3d387530066000c4c78c1c810301dc13984370fe21cdc36086cf00ee13cc001812f009602740ad8ca91752168c88d825d17d20f8c0b9407f800610dc03b84f30d9e003c004807d04ae1d4c055808100fe1fc44dd408188d225f4365407d886e01dc279875300060694040807d014e26ea040c00306e60eac17f800f0da6169410e8cac80fb1d4c21b807709e6000c03e87370246020203ec1a50ea6000c02e8077015601f40528272810318ec4dd403380ee25641198753006602ac00186d5086e01dc279800f0046095c03f80a108d101fe02e807d934a24c407d89c912de162c2ab811280671d4c00186d5086e01dc279800f00ba1d3c04b85530aba24c407d89c912de0c040198589057e26ea03bc0030ea618f44dd406d914a2ada033c6491599017e304803c80af148c01e4055821e1574116403586e600d40d8405381fe0832024c07d0746140c040403f8602034a01ec93300d900ee3938443048608d46338cb4806f) (ReplayFast.packedGroup 6 0x26c0758055002e000405a40118016026c02a8005115a02241d28011010e01d4023824d007e025c2df80a510de2f4401e80c7003d003600a800d005e006404483a500ea0ce450340198136005402a80eb001a10d400b85cd00021784004800b01d618c405a400d813603ac00a8055002e0004004800b001a034403b81ed0bbe22b400c802b011e01f405280a30a1e01c40d588d1018e02540104019813603ac00a8055002e32d2006c09b002a01540068017810a0122006c09b024632d4075400981360054075844308be00340a8803b01d6026c22f844302a2015439a8bd50c7a0024017809d142a01440d3400d802a03ac04d805517aa00242b580eb013602f4075809b002a015439a801900ba00dc0368017004618f422180990272117c004800500861ae459d812f0096031c03280a516de17e40068589095e28541da8197166e2bb402680a0802f01bc0758005076604f200ac0eb0136005c0168069002a000400580eb003a033c01389a5131627340468033175e20fc4ea4015802e002c00a80eb013626944c58031139900ce00580eb003a033c013819700662d2c09c403381d6065c04d809f01ca02bc66d402d802e002c00a80eb013626944c589cd005a00c64e481190272312c044805712d601ca016c9a5139a1644075801d004e340200bc023002e24c2011c0eb00b6026a00bc0150046272438580eb0136110c0168017045630543de81970d2604e2016c09b001200b4075402380462722016c05f00c5008e3b9807f004623f200bc30101d6026c06f82b3011602f200ac017002a273200bc93112d226941dd885111fa03ac04d89a51052164400086e70602272200ac00b002e000c00a8968801f27244c580fb139a026c4d2813900ce036408c800f0aa6015437a4005819a00140018034805301544d4808515ce0192007c9a5139a034c07d4005819a001404d800f001600242b580c30ea20dcc4de400f8006065c002800f005200b42a989c9134a273407d804f052100b60358b3700ba00b44d2855701f500b60278f588053026c004856b01361d44075400f8136003c014863101d500a601486d1008900a606680050ad6030c02c8cf0804b00c403c80a2802701540094023810603a200ac003005a03aa005c09b0006002c4d240138082028a005c013002a16c4005801700061b3c02e8557004a013c47e80290b7a079c02a87ad1376008c43686dd011a27cc5c883fb173d0096012886518aa004a012c02500ba00542ab8013002e000c4e480bb0a39009600981bf0f5a008e0018017001627243df876500260e04075886d0c6224c409c898f070a029c3094013802a000c04d80230066004c01287ad0ebe03ac4d2858b0fae312c09c4025802600540128023000626942c5807b0a39004e04d8033002a008c012800300261ed41ca80eb12de01740f780e907c224c2009c52500aa26ec4b7843d0026150a019c015000616c40128023134a02ac292856b19e1009600180171391005600b8039002a009403080eb0006262c36786ed0272020401b80030016191c1a888fc802b0094001805301f6000c01b8139131612cc0058381131e24c400b86c1117606f44cc8c7d0066005406a80931686047a053c3b50127191432380a8804b000c07d8bdf004a005c0018197105226ec4cc8161134a015c07280af19ad009601280538006001407d4025800603ec005838101d618c42e5803705c6146c04981cd01b6167433a828f0b89008e001898a8017009400188fd0046029c0054025802e000c4e48003014e24c402980231822009400180a7031a005c056896e80a7014c030c00301f5014e01280a70b62063400b8003126227244b7808d009e0c040f5805300c102b618089bb1332330402b80ad08f63262056c00300e5009601180a7004902a60ba8196814f029c011c00312d1004604480110045029e4998010814702944c380a6814324ac52d8b4503ca03b204cc0a309d9013618089648083042c5d08041026d00b64cc89310702013405c813d1052269404c83790b9600ec01683b2813300244e48139142a065c02f80af01660ef43e8409580aa1b4453786c30ba218c444e81b5014217da044c0eb0c6222b2027c04f01f501ee2ab805c809f01ec4e4404981120292023c0c503f605c4437403f80aa01940528543012e2d6a01ec3a50d8a3f2404e878916ed00460018010803f0e947d8821703ba1df200ac51101510016002887f007a000c00f8931002a0334023803e805b00f400a801f000600b40668931017e00fa016c00510fd007e01e8003016e2662002c373000a00b400f815508021b64022c7dd0281007e1e98005003e00b402289cb11b2088404c4045807a007c0238044805b0014016820518c61d74203839f007a007c1e9804580060304498402d800a222401e801f000600b441484d50342000c00380ad011a376400a8066805b2224001868d00910016001803d063a0c9c058800506e600b44e68045009302b40468b9e808b000c414832700921c840ac81d7076a040404b86f9134900b62e28003007a0dcc1fc804f105209743618ac10281001600281fd01960dcc1e881410db2100a002c04f0d86097400283f9007a0fc444781010b8a05043558094800b013c1938003007a0324414802d0b8a17041ff8141141e00140228bc4805b))) (q (ReplayFast.packedGroup 2 0x27cc4c580fb011a02445d5400f8136015400b80eb14ce027c1a085cf0b9a07b4587802500250036004804f0012026c00a8055001601bc075800d032e17240078631078a2274014400f81d60024005800e801b0024000800b134a272407d88fd139a163c0f587c9134d0006075800d05c6005400480110016) (q (ReplayFast.packedGroup 1 0x1c000c003000a25bc075809b002a0154004800d003a1bdc02b800900020234004809b002a015400089f31755003600a800900020034007809b00aa) (ReplayFast.packedGroup 0 0x24cc07580010006001400d800a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40122 : (runProg 6 (evenMask 217) (s40122,get4 s40122 0) p40122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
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
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 20] [57] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h84 h91 h104 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s40122 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4044 u60 60) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z799,Z5563,Z799,Z799⟩,⟨(R Z1654 u128 128),(R Z6256 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2662 u116 116),Z7076,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4644 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z5696 u50 50) u60 60),Z1023,Z1023⟩,⟨Z1825,(R Z6476 u104 104),Z1825,Z1825⟩,⟨Z2875,(R Z7502 u28 28),Z2875,Z2875⟩⟩,⟨⟨Z387,Z4971,Z387,Z387⟩,⟨Z1197,Z5819,Z1197,Z1197⟩,⟨(R u7 Z1990 7),(R (R u58 Z6701 58) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3321,(R (R Z7754 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z644,(R (R Z5363 u26 26) u42 42),Z644,Z644⟩,⟨Z1447,Z6016,Z1447,Z1447⟩,⟨(R Z2344 u110 110),Z6866,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4286 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z5590,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R u58 Z6305 58),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2758,Z7211,Z2758,Z2758⟩⟩,⟨⟨Z291,(R Z4724 u60 60),Z291,Z291⟩,⟨Z1074,(R Z5736 u60 60),Z1074,Z1074⟩,⟨Z1859,(R Z6528 u116 116),Z1859,Z1859⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7596 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z472,Z5047,Z472,Z472⟩,⟨Z1222,(R Z5842 u50 50),Z1222,Z1222⟩,⟨Z2041,Z6753,Z2041,Z2041⟩,⟨Z3385,(R Z7794 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z683,(R (R Z5386 u26 26) u107 107),Z683,Z683⟩,⟨(R u126 Z1533 126),(R Z6064 u28 28),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2441,Z6913,Z2441,Z2441⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4416 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z5628,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1754,Z6352,Z1754,Z1754⟩,⟨(R u126 Z2818 126),Z7300,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4825 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R Z5767 u42 42),Z1118,Z1118⟩,⟨Z1898,(R Z6596 u116 116),Z1898,Z1898⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7658 u116 116),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R Z519 u27 27),(R Z5245 u60 60),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1280 121),Z5870,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2177,Z6795,Z2177,Z2177⟩,⟨Z3469,(R (R Z7825 u104 104) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5410 u26 26) u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1577,Z6124,Z1577,Z1577⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6975,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4524,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),(R Z5661 u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1790,Z6416,Z1790,Z1790⟩,⟨Z2853,(R Z7439 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z335 7),(R Z4876 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5789 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1925,(R u58 Z6649 58),Z1925,Z1925⟩,⟨Z3231,(R Z7716 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z612,(R Z5310 u60 60),Z612,Z612⟩,⟨(R u91 Z1388 91),(R u58 Z5950 58),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2282,(R Z6841 u28 28),Z2282,Z2282⟩,⟨Z3547,Z7850,Z3547,Z3547⟩⟩,⟨⟨Z758,Z5527,Z758,Z758⟩,⟨Z1595,Z6192,Z1595,Z1595⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7020 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4200,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z806 u76 76),(R Z5573 u50 50),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1658 u128 128),(R u58 Z6269 58),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2672,(R Z7130 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4666 u60 60),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z5702,Z1044,Z1044⟩,⟨Z1829,(R Z6488 u116 116),Z1829,Z1829⟩,⟨Z2884,Z7521,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z415 65),Z4986,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),(R Z5823 u50 50),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1996 7),(R (R u58 Z6709 58) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3328,(R (R Z7760 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z650,(R Z5370 u26 26),Z650,Z650⟩,⟨Z1476,Z6028,Z1476,Z1476⟩,⟨Z2401,(R Z6875 u104 104),Z2401,Z2401⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4308 u26 26) u60 60),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z859,(R Z5598 u42 42),Z859,Z859⟩,⟨(R (R Z1733 u42 42) u50 50),Z6316,(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,⟨Z2769,(R Z7254 u28 28),Z2769,Z2769⟩⟩,⟨⟨Z295,(R Z4746 u76 76),Z295,Z295⟩,⟨Z1079,(R Z5750 u60 60),Z1079,Z1079⟩,⟨(R Z1868 u116 116),(R Z6548 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2957 121),Z7622,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z484,Z5053,Z484,Z484⟩,⟨(R u84 Z1226 84),(R Z5854 u50 50),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2052,(R Z6759 u104 104),Z2052,Z2052⟩,⟨Z3413,Z7800,Z3413,Z3413⟩⟩,⟨⟨Z692,(R Z5390 u26 26),Z692,Z692⟩,⟨(R u126 Z1541 126),Z6080,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2450 u107 107),Z6923,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4462 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,(R Z5632 u50 50),Z910,Z910⟩,⟨Z1758,Z6368,Z1758,Z1758⟩,⟨Z2827,Z7342,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4849 u42 42) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1125,(R (R Z5775 u42 42) u50 50),Z1125,Z1125⟩,⟨Z1903,Z6608,Z1903,Z1903⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7672,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z548,(R (R Z5283 u60 60) u107 107),Z548,Z548⟩,⟨Z1331,(R u58 Z5878 58),Z1331,Z1331⟩,⟨(R (R Z2187 u110 110) u122 122),Z6817,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3498,(R Z7830 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5415 u26 26) u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1581,Z6140,Z1581,Z1581⟩,⟨(R u121 Z2535 121),Z6988,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3818⟩⟩,⟨⟨⟨Z141,(R (R Z4584 u42 42) u60 60),Z141,Z141⟩,⟨(R u84 Z1002 84),(R Z5669 u42 42),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1813 u107 107),(R Z6432 u104 104),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2857,(R Z7446 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z339 7),(R Z4884 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R Z5795 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R u58 Z6661 58),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7731,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z621,(R (R Z5338 u26 26) u60 60),Z621,Z621⟩,⟨(R u91 Z1392 91),Z5968,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6846 u28 28) u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3595⟩,⟨⟨Z773,Z5538,Z773,Z773⟩,⟨Z1606,Z6208,Z1606,Z1606⟩,⟨(R (R Z2612 u116 116) u122 122),Z7033,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4240,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z810 u76 76),Z5578,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1672 1),Z6280,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z7142,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z269,Z4695,Z269,Z269⟩,⟨Z1051,Z5706,Z1051,Z1051⟩,⟨Z1833,Z6500,Z1833,Z1833⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7547 u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5019 u42 42) u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),Z5829,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2019 71),Z6720,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3353,(R (R Z7764 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z654,(R (R (R Z5376 u26 26) u42 42) u50 50),Z654,Z654⟩,⟨Z1487,(R u58 Z6041 58),Z1487,Z1487⟩,⟨Z2413,(R Z6879 u116 116),Z2413,Z2413⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4389,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z891 84),Z5604,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,(R (R u58 Z6329 58) u104 104),Z1743,Z1743⟩,⟨(R u126 Z2803 126),(R Z7276 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4787 u26 26) u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5754 u42 42) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1876,(R u58 (R Z6565 u28 28) 58),Z1876,Z1876⟩,⟨(R u121 Z2961 121),Z7637,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5206 u26 26) u60 60),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5860 u50 50) u60 60),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2115 121),Z6775,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3428,(R (R Z7810 u104 104) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z703 u110 110),(R Z5396 u26 26),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1546 126),Z6092,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,Z6937,Z2454,Z2454⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4474 u42 42),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z5643,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1762,(R Z6384 u104 104),Z1762,Z1762⟩,⟨Z2834,(R Z7378 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4861 u42 42) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1129,(R (R Z5781 u42 42) u60 60),Z1129,Z1129⟩,⟨Z1911,(R u58 Z6625 58),Z1911,Z1911⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7693 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z555,(R Z5299 u50 50),Z555,Z555⟩,⟨(R Z1339 u122 122),(R u58 Z5902 58),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2210 u41 41) u59 59),Z6823,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3505,Z7837,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z740 71),Z5513,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u91 Z1585 91),(R Z6152 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2544 121),(R Z6994 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3826⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4614 u60 60) u107 107),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1010 84),(R Z5673 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1817 u107 107),(R u58 Z6449 58),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2863,Z7457,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4890 u50 50) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z5801 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R u58 Z6673 58) u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z3258 u128 128),(R (R Z7739 u28 28) u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z628,(R Z5352 u26 26),Z628,Z628⟩,⟨(R u91 Z1424 91),Z5984,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z6853,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3614⟩,⟨⟨Z779,(R Z5551 u107 107),Z779,Z779⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6224,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2623,Z7055,Z2623,Z2623⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4270 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z5583,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z6296,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2748,Z7188,Z2748,Z2748⟩⟩,⟨⟨Z287,Z4709,Z287,Z287⟩,⟨Z1062,(R (R Z5715 u42 42) u60 60),Z1062,Z1062⟩,⟨Z1837,(R (R u58 Z6513 58) u104 104),Z1837,Z1837⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7572,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5036 u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),(R Z5835 u60 60),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2024 u104 104),Z6741,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3375,(R (R Z7768 u28 28) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5380 u26 26) u42 42) u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1497,Z6056,Z1497,Z1497⟩,⟨Z2430,(R Z6891 u28 28),Z2430,Z2430⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4405,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,(R (R Z5615 u42 42) u60 60),Z899,Z899⟩,⟨Z1750,Z6340,Z1750,Z1750⟩,⟨(R u126 Z2812 126),Z7294,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4818 u76 76),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1108,(R Z5761 u42 42),Z1108,Z1108⟩,⟨Z1893,(R u58 Z6577 58),Z1893,Z1893⟩,⟨(R u121 Z3045 121),(R Z7648 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z493,Z5227,Z493,Z493⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5866 u60 60),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2128 121),Z6784,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,(R Z7821 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z710 7),(R Z5402 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1556,Z6108,Z1556,Z1556⟩,⟨(R (R Z2477 u46 46) u64 64),Z6942,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4492 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5649,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1773,Z6404,Z1773,Z1773⟩,⟨Z2848,(R Z7397 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4868 u76 76) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R Z5785 u42 42),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1921,(R Z6636 u104 104),Z1921,Z1921⟩,⟨(R u126 Z3199 126),(R Z7703 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z599,Z5306,Z599,Z599⟩,⟨(R u91 Z1378 91),(R u58 Z5926 58),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2251,Z6832,Z2251,Z2251⟩,⟨Z3527,(R Z7845 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z748 71),Z5521,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u91 Z1590 91),Z6176,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2551 121),(R Z7000 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3854⟩⟩,⟨⟨⟨Z194,Z4631,Z194,Z194⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5685 u60 60),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1821,Z6464,Z1821,Z1821⟩,⟨Z2868,(R Z7482 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4901 u60 60) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z5815 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),(R (R Z6684 u104 104) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3317,(R (R Z7749 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z635,(R Z5358 u26 26),Z635,Z635⟩,⟨(R u84 Z1431 84),Z6000,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2332,(R Z6861 u116 116),Z2332,Z2332⟩,Z3620⟩,⟨⟨Z787,(R Z5558 u107 107),Z787,Z787⟩,⟨Z1640,Z6240,Z1640,Z1640⟩,⟨Z2657,Z7069,Z2657,Z2657⟩,(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4056,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z800,(R Z5564 u60 60),Z800,Z800⟩,⟨(R Z1655 u128 128),Z6260,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2663 u116 116),Z7117,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4646,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1027,Z5698,Z1027,Z1027⟩,⟨Z1826,(R u58 Z6477 58),Z1826,Z1826⟩,⟨Z2876,Z7508,Z2876,Z2876⟩⟩,⟨⟨(R u1 Z389 1),Z4975,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,Z5820,Z1198,Z1198⟩,⟨(R u7 Z1992 7),(R Z6704 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3322,(R (R Z7757 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z646,(R Z5366 u26 26),Z646,Z646⟩,⟨Z1461,Z6020,Z1461,Z1461⟩,⟨(R Z2345 u110 110),(R Z6867 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4294 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5593,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z6308,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2761,Z7244,Z2761,Z2761⟩⟩,⟨⟨Z292,Z4725,Z292,Z292⟩,⟨Z1075,(R (R Z5741 u50 50) u60 60),Z1075,Z1075⟩,⟨(R (R Z1865 u104 104) u116 116),Z6532,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2954 121),Z7612,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z473,Z5048,Z473,Z473⟩,⟨Z1223,(R Z5850 u60 60),Z1223,Z1223⟩,⟨Z2042,(R Z6754 u28 28),Z2042,Z2042⟩,⟨Z3386,(R Z7796 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z684,(R (R Z5387 u26 26) u107 107),Z684,Z684⟩,⟨(R u126 Z1535 126),Z6068,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2443,Z6919,Z2443,Z2443⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4437,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),Z5629,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1755,Z6356,Z1755,Z1755⟩,⟨Z2821,Z7301,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4832 u50 50) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,(R (R Z5772 u42 42) u60 60),Z1119,Z1119⟩,⟨Z1899,(R u58 Z6597 58),Z1899,Z1899⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7667,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u91 Z531 91),(R Z5256 u60 60),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1320,(R Z5871 u60 60),Z1320,Z1320⟩,⟨(R (R Z2183 u110 110) u122 122),Z6802,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3470,(R Z7826 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z720 7),(R Z5412 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1578 u27 27),Z6128,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6976,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4528,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),(R Z5664 u42 42),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1792,Z6420,Z1792,Z1792⟩,⟨Z2854,Z7440,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4877 u50 50) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R (R Z5790 u50 50) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1928,Z6652,Z1928,Z1928⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z7717,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z615,Z5311,Z615,Z615⟩,⟨(R u91 Z1389 91),Z5956,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2285,(R (R Z6843 u28 28) u104 104),Z2285,Z2285⟩,⟨Z3550,(R Z7851 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z762,(R Z5530 u60 60),Z762,Z762⟩,⟨(R u91 Z1597 91),(R Z6196 u28 28),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7025 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4208,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z807 u76 76),(R (R Z5575 u50 50) u60 60),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1659,Z6272,Z1659,Z1659⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R Z7132 u28 28) u104 104),(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩⟩,⟨⟨Z247,(R Z4668 u60 60),Z247,Z247⟩,⟨Z1046,(R Z5703 u60 60),Z1046,Z1046⟩,⟨Z1830,(R u58 Z6489 58),Z1830,Z1830⟩,⟨Z2885,(R Z7527 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),(R Z4989 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,(R Z5824 u50 50),Z1206,Z1206⟩,⟨(R u7 Z1997 7),(R Z6712 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3335,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z651,(R (R Z5371 u26 26) u60 60),Z651,Z651⟩,⟨Z1479,Z6032,Z1479,Z1479⟩,⟨Z2402,(R (R Z6876 u104 104) u116 116),Z2402,Z2402⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4310 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z5601,Z864,Z864⟩,⟨Z1739,Z6320,Z1739,Z1739⟩,⟨Z2770,(R (R Z7255 u28 28) u116 116),Z2770,Z2770⟩⟩,⟨⟨Z296,(R (R Z4749 u60 60) u76 76),Z296,Z296⟩,⟨Z1082,Z5751,Z1082,Z1082⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6552 u28 28) u104 104),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2958 121),(R Z7633 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z485,(R Z5054 u60 60),Z485,Z485⟩,⟨(R u84 Z1227 84),(R (R Z5855 u50 50) u60 60),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2053,Z6760,Z2053,Z2053⟩,⟨Z3422,(R Z7801 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z700 u110 110),(R Z5393 u26 26),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1542 126),(R (R u58 Z6081 58) u104 104),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2451,Z6925,Z2451,Z2451⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4464 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z915,(R Z5636 u60 60),Z915,Z915⟩,⟨Z1759,Z6372,Z1759,Z1759⟩,⟨Z2828,(R Z7351 u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4857 u60 60) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1126,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1126,Z1126⟩,⟨Z1905,(R Z6612 u104 104),Z1905,Z1905⟩,⟨(R (R Z3120 u122 122) u128 128),Z7682,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z550,(R Z5284 u107 107),Z550,Z550⟩,⟨(R Z1336 u122 122),(R u58 Z5886 58),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6818,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3500,(R Z7832 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),(R Z5416 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1582,Z6144,Z1582,Z1582⟩,⟨(R u121 Z2538 121),(R Z6990 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3821⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4590 u107 107),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),(R (R Z5670 u42 42) u60 60),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1814,Z6440,Z1814,Z1814⟩,⟨Z2859,(R Z7449 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4887 u60 60) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R (R Z5796 u50 50) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1957,Z6664,Z1957,Z1957⟩,⟨Z3254,(R Z7732 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z623,(R (R Z5342 u26 26) u42 42),Z623,Z623⟩,⟨(R u91 Z1393 91),Z5972,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6847 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3596⟩,⟨⟨Z774,(R Z5540 u60 60),Z774,Z774⟩,⟨Z1614,Z6212,Z1614,Z1614⟩,⟨Z2613,(R Z7034 u116 116),Z2613,Z2613⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4248 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z5580,Z811,Z811⟩,⟨(R u65 Z1689 65),Z6284,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),(R Z7153 u104 104),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z270,Z4699,Z270,Z270⟩,⟨Z1054,(R Z5707 u60 60),Z1054,Z1054⟩,⟨Z1834,Z6504,Z1834,Z1834⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7550 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5027 u60 60) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,Z5831,Z1210,Z1210⟩,⟨(R u71 Z2021 71),Z6724,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3357,(R Z7765 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z657,(R (R Z5377 u26 26) u42 42),Z657,Z657⟩,⟨Z1490,Z6044,Z1490,Z1490⟩,⟨Z2425,(R Z6881 u116 116),Z2425,Z2425⟩,Z3689⟩⟩,⟨⟨⟨Z35,Z4390,Z35,Z35⟩,⟨(R u84 Z892 84),(R Z5606 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,(R Z6332 u104 104),Z1744,Z1744⟩,⟨(R u126 Z2806 126),(R (R Z7285 u104 104) u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4790 u26 26) u76 76) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5757 u42 42) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1879,(R Z6568 u28 28),Z1879,Z1879⟩,⟨(R u121 Z2962 121),(R Z7638 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z489 u76 76),Z5222,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1268 121),(R (R Z5862 u50 50) u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),Z6779,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3430,Z7812,Z3430,Z3430⟩⟩,⟨⟨(R Z704 u110 110),(R Z5399 u26 26),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1547,(R Z6096 u116 116),Z1547,Z1547⟩,⟨Z2459,Z6939,Z2459,Z2459⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4478 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5644,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1763,Z6392,Z1763,Z1763⟩,⟨Z2836,(R Z7381 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4862 u42 42) u50 50) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),(R Z5782 u42 42),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1914,Z6628,Z1914,Z1914⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7695 u28 28) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z557,(R (R Z5301 u50 50) u60 60),Z557,Z557⟩,⟨(R Z1340 u122 122),(R u58 Z5906 58),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2242,Z6825,Z2242,Z2242⟩,⟨Z3517,Z7841,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z742 71),Z5517,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u91 Z1586 91),Z6160,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2547 121),(R Z6995 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3827⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4616 u60 60) u107 107),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1013 84),(R (R Z5678 u60 60) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1818,Z6452,Z1818,Z1818⟩,⟨Z2864,Z7458,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4892 u50 50) u60 60) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5805 u50 50) u60 60) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1975 u110 110),(R Z6676 u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3259 u128 128),(R Z7742 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z629,(R (R Z5353 u26 26) u42 42),Z629,Z629⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5988,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z6856,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3617⟩,⟨⟨Z780,(R Z5552 u107 107),Z780,Z780⟩,⟨Z1634,(R Z6228 u116 116),Z1634,Z1634⟩,⟨Z2632,(R Z7058 u28 28),Z2632,Z2632⟩,(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4274 u26 26) u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z5585,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z6300,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2749,Z7191,Z2749,Z2749⟩⟩,⟨⟨Z288,(R Z4716 u60 60),Z288,Z288⟩,⟨Z1070,(R Z5716 u42 42),Z1070,Z1070⟩,⟨Z1838,(R Z6516 u104 104),Z1838,Z1838⟩,⟨(R (R Z2926 u116 116) u128 128),Z7577,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z436,Z5037,Z436,Z436⟩,⟨Z1217,Z5836,Z1217,Z1217⟩,⟨Z2031,(R Z6743 u104 104),Z2031,Z2031⟩,⟨Z3380,(R Z7777 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z679,(R (R Z5381 u26 26) u42 42),Z679,Z679⟩,⟨Z1498,(R u58 Z6057 58),Z1498,Z1498⟩,⟨Z2431,Z6892,Z2431,Z2431⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4407,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),Z5625,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1751,(R (R u58 Z6341 58) u116 116),Z1751,Z1751⟩,⟨(R u126 Z2813 126),Z7295,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4819 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1110,(R Z5763 u42 42),Z1110,Z1110⟩,⟨Z1894,Z6580,Z1894,Z1894⟩,⟨(R u121 Z3046 121),(R (R Z7650 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z500,Z5230,Z500,Z500⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5867,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2164,Z6786,Z2164,Z2164⟩,⟨Z3447,Z7822,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1557,Z6112,Z1557,Z1557⟩,⟨(R (R Z2478 u46 46) u64 64),Z6955,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4500,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5650 u60 60),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1779,Z6408,Z1779,Z1779⟩,⟨Z2849,Z7407,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4869 u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R (R Z5786 u42 42) u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1922,(R u58 Z6641 58),Z1922,Z1922⟩,⟨(R u126 Z3208 126),Z7705,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z605,Z5307,Z605,Z605⟩,⟨(R u91 Z1384 91),(R u58 Z5930 58),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2260,(R Z6834 u104 104),Z2260,Z2260⟩,⟨Z3531,(R (R Z7846 u104 104) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),(R Z5523 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u91 Z1591 91),Z6180,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2556,(R Z7007 u116 116),Z2556,Z2556⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4633,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5686,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1822,Z6468,Z1822,Z1822⟩,⟨Z2872,Z7483,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4942 u26 26) u42 42),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1177,(R (R Z5816 u60 60) u107 107),Z1177,Z1177⟩,⟨(R u7 Z1984 7),(R (R u58 Z6685 58) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3318,(R Z7751 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z637,(R Z5359 u26 26),Z637,Z637⟩,⟨Z1433,Z6004,Z1433,Z1433⟩,⟨Z2334,Z6863,Z2334,Z2334⟩,Z3635⟩,⟨⟨Z788,Z5559,Z788,Z788⟩,⟨Z1644,Z6244,Z1644,Z1644⟩,⟨Z2658,(R Z7072 u28 28),Z2658,Z2658⟩,(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4076,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z804,Z5565,Z804,Z804⟩,⟨(R Z1656 u128 128),Z6264,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2664 u116 116),(R Z7118 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4648,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,Z5699,Z1032,Z1032⟩,⟨Z1827,Z6480,Z1827,Z1827⟩,⟨Z2877,Z7511,Z2877,Z2877⟩⟩,⟨⟨(R u1 Z392 1),Z4983,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1202,(R Z5821 u60 60),Z1202,Z1202⟩,⟨(R u7 Z1993 7),(R u58 Z6705 58),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3324,(R Z7758 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z647,(R Z5368 u26 26),Z647,Z647⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R u58 Z6021 58) u116 116),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R Z2346 u110 110),Z6868,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4298 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z5594,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z6312 u28 28),Z1706,Z1706⟩,⟨Z2766,(R Z7250 u28 28),Z2766,Z2766⟩⟩,⟨⟨Z293,(R Z4732 u60 60),Z293,Z293⟩,⟨Z1076,Z5744,Z1076,Z1076⟩,⟨(R Z1866 u104 104),(R Z6536 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2955 121),(R Z7613 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z476,Z5050,Z476,Z476⟩,⟨Z1224,(R Z5852 u60 60),Z1224,Z1224⟩,⟨Z2044,Z6755,Z2044,Z2044⟩,⟨Z3388,(R Z7798 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z689,(R (R (R Z5388 u26 26) u60 60) u107 107),Z689,Z689⟩,⟨(R u126 Z1536 126),Z6072,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2448 u107 107),Z6920,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4455,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R Z5630 u60 60),Z908,Z908⟩,⟨Z1756,Z6360,Z1756,Z1756⟩,⟨Z2825,Z7334,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4836 u60 60) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1123,(R Z5773 u42 42),Z1123,Z1123⟩,⟨Z1900,Z6600,Z1900,Z1900⟩,⟨Z3107,(R Z7668 u104 104),Z3107,Z3107⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5260,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1322,(R Z5872 u60 60),Z1322,Z1322⟩,⟨(R (R Z2185 u110 110) u122 122),Z6806,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3471,Z7827,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5413 u26 26) u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1579 u27 27),(R Z6132 u28 28),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6978,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4548 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),(R Z5665 u42 42),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1794,Z6424,Z1794,Z1794⟩,⟨Z2855,(R Z7442 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z337 7),(R Z4882 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5792 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1931,(R (R u58 Z6653 58) u104 104),Z1931,Z1931⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z7727,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z618,(R Z5312 u60 60),Z618,Z618⟩,⟨(R u91 Z1390 91),Z5960,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6844 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3591,(R Z7852 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z770,Z5534,Z770,Z770⟩,⟨(R u91 Z1598 91),Z6200,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7027 u104 104),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4224,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,(R Z5576 u50 50),Z808,Z808⟩,⟨(R u1 Z1663 1),(R (R u58 Z6273 58) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2719,(R Z7133 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z267,(R (R Z4686 u50 50) u60 60),Z267,Z267⟩,⟨Z1047,Z5704,Z1047,Z1047⟩,⟨Z1831,Z6492,Z1831,Z1831⟩,⟨Z2888,(R (R Z7529 u28 28) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u65 Z421 65),(R Z5000 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),(R (R Z5826 u50 50) u60 60),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2016 71),Z6717,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3351,(R (R Z7762 u28 28) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z652,(R (R Z5374 u26 26) u42 42),Z652,Z652⟩,⟨Z1481,Z6036,Z1481,Z1481⟩,⟨Z2404,(R Z6877 u104 104),Z2404,Z2404⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5602 u50 50),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1740,Z6324,Z1740,Z1740⟩,⟨Z2771,Z7261,Z2771,Z2771⟩⟩,⟨⟨Z297,(R Z4770 u76 76),Z297,Z297⟩,⟨Z1088,(R Z5752 u60 60),Z1088,Z1088⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6560 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2959 121),Z7634,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z486,Z5055,Z486,Z486⟩,⟨Z1228,(R (R Z5858 u50 50) u60 60),Z1228,Z1228⟩,⟨Z2054,(R Z6762 u116 116),Z2054,Z2054⟩,⟨Z3425,(R Z7808 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R Z701 u110 110),(R Z5394 u26 26),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1544 126),(R Z6084 u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2452 u107 107),Z6933,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4467,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z5639 u50 50),Z917,Z917⟩,⟨Z1760,Z6376,Z1760,Z1760⟩,⟨Z2830,(R (R Z7360 u28 28) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4859 u42 42) u76 76) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1127,(R Z5779 u42 42),Z1127,Z1127⟩,⟨Z1908,Z6616,Z1908,Z1908⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7684,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z551,Z5287,Z551,Z551⟩,⟨(R Z1337 u122 122),(R u58 Z5890 58),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2194,(R Z6819 u28 28),Z2194,Z2194⟩,⟨Z3501,(R Z7833 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5417 u26 26) u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1583,Z6148,Z1583,Z1583⟩,⟨(R u121 Z2541 121),Z6991,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3823⟩⟩,⟨⟨⟨Z163,(R Z4594 u107 107),Z163,Z163⟩,⟨(R u84 Z1007 84),(R Z5671 u42 42),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1815 u107 107),(R Z6444 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2860,(R Z7450 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z341 7),(R Z4888 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z5798 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6668 u116 116),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3256,(R Z7734 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z625,(R Z5348 u26 26),Z625,Z625⟩,⟨(R u91 Z1421 91),Z5976,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2295,Z6849,Z2295,Z2295⟩,Z3610⟩,⟨⟨Z775,Z5541,Z775,Z775⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u58 Z6213 58) u104 104),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2619,(R Z7036 u116 116),Z2619,Z2619⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4252,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z5581,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z6288 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7156 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z271,(R Z4704 u60 60),Z271,Z271⟩,⟨Z1056,(R Z5709 u42 42),Z1056,Z1056⟩,⟨Z1835,Z6508,Z1835,Z1835⟩,⟨(R (R Z2902 u54 54) u64 64),Z7567,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5034 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z5832,Z1212,Z1212⟩,⟨(R u71 Z2022 71),Z6727,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R (R Z7766 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z663,(R (R Z5378 u26 26) u42 42),Z663,Z663⟩,⟨Z1495,Z6048,Z1495,Z1495⟩,⟨Z2427,(R Z6883 u116 116),Z2427,Z2427⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4392,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),(R Z5609 u42 42),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,(R u58 Z6333 58),Z1746,Z1746⟩,⟨(R u126 Z2807 126),Z7287,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4797 u26 26) u60 60) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R (R (R Z5759 u42 42) u60 60) u107 107),Z1103,Z1103⟩,⟨Z1885,Z6572,Z1885,Z1885⟩,⟨(R u121 Z2963 121),Z7639,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z490 u76 76),Z5223,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1270 121),Z5863,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),Z6782,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,(R Z7813 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z705,(R Z5400 u26 26),Z705,Z705⟩,⟨Z1553,Z6100,Z1553,Z1553⟩,⟨Z2463,Z6940,Z2463,Z2463⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4484,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5647,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1764,(R Z6396 u116 116),Z1764,Z1764⟩,⟨Z2839,Z7392,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4864 u42 42) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),(R Z5783 u42 42),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1919,Z6632,Z1919,Z1919⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7696 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z561,Z5303,Z561,Z561⟩,⟨(R u91 Z1372 91),(R u58 Z5910 58),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2247,Z6828,Z2247,Z2247⟩,⟨Z3519,(R Z7843 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),Z5518,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1588,Z6168,Z1588,Z1588⟩,⟨(R u121 Z2548 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3829⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4624,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1017 84),(R Z5679 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1819,(R Z6456 u28 28),Z1819,Z1819⟩,⟨Z2865,(R Z7469 u104 104),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z361 71),(R Z4894 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R Z5807 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R u58 Z6677 58) u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z3260 u128 128),(R (R Z7743 u28 28) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z631,(R (R Z5354 u26 26) u107 107),Z631,Z631⟩,⟨(R u91 Z1427 91),(R Z5992 u28 28),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6858 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3618⟩,⟨⟨Z782,(R Z5555 u107 107),Z782,Z782⟩,⟨Z1637,Z6232,Z1637,Z1637⟩,⟨(R (R Z2634 u49 49) u59 59),Z7059,(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4276 u26 26) u42 42),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z5586 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R u58 Z6301 58),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2755,(R Z7192 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z289,Z4719,Z289,Z289⟩,⟨Z1072,Z5725,Z1072,Z1072⟩,⟨Z1846,Z6520,Z1846,Z1846⟩,⟨(R (R Z2928 u104 104) u128 128),Z7587,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z440,(R Z5040 u60 60),Z440,Z440⟩,⟨(R u84 Z1219 84),(R Z5837 u60 60),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2035,(R Z6746 u116 116),Z2035,Z2035⟩,⟨Z3382,(R Z7780 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z680,(R (R Z5382 u26 26) u107 107),Z680,Z680⟩,⟨Z1499,Z6060,Z1499,Z1499⟩,⟨Z2435,Z6894,Z2435,Z2435⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4408,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R Z5626 u50 50),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1752,(R Z6344 u116 116),Z1752,Z1752⟩,⟨(R u126 Z2815 126),(R Z7297 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4822 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1112,(R Z5764 u42 42),Z1112,Z1112⟩,⟨Z1895,(R Z6584 u104 104),Z1895,Z1895⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7651 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R Z514 u27 27),Z5231,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5868 u60 60),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2166,(R Z6788 u104 104),Z2166,Z2166⟩,⟨Z3452,(R Z7823 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z714 7),(R Z5408 u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1568,Z6116,Z1568,Z1568⟩,⟨(R (R Z2480 u46 46) u64 64),Z6971,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4506 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5651,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1787,(R u58 (R Z6409 u28 28) 58),Z1787,Z1787⟩,⟨Z2850,Z7423,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4874 u60 60) u76 76) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1143 7),(R Z5787 u42 42),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1923,Z6644,Z1923,Z1923⟩,⟨(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128),(R Z7707 u104 104),(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨Z606,(R Z5308 u60 60),Z606,Z606⟩,⟨(R u91 Z1385 91),(R (R u58 Z5934 58) u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2279,Z6835,Z2279,Z2279⟩,⟨Z3545,(R (R Z7848 u104 104) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),Z5524,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u91 Z1592 91),Z6184,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2596,(R Z7017 u104 104),Z2596,Z2596⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4636,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5691 u60 60),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1823,(R u58 Z6469 58),Z1823,Z1823⟩,⟨Z2873,(R Z7484 u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4950 u26 26) u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z5817 u50 50),Z1182,Z1182⟩,⟨(R u7 Z1986 7),(R Z6688 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3319,(R (R Z7752 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z638,(R Z5360 u26 26),Z638,Z638⟩,⟨(R u84 Z1435 84),Z6008,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,(R Z6864 u104 104),Z2336,Z2336⟩,Z3642⟩,⟨⟨Z794,Z5561,Z794,Z794⟩,⟨Z1646,Z6248,Z1646,Z1646⟩,⟨(R Z2660 u116 116),Z7073,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4116 u60 60),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z805 u76 76),Z5571,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1657 u128 128),Z6268,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2665,(R Z7129 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4662,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,Z5701,Z1038,Z1038⟩,⟨Z1828,Z6484,Z1828,Z1828⟩,⟨Z2878,Z7518,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z398 1),(R Z4985 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1203 u20 20),Z5822,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),Z6708,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3326,(R (R Z7759 u28 28) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z649,(R Z5369 u26 26),Z649,Z649⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z6024 u116 116),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2347,(R Z6874 u104 104),Z2347,Z2347⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4306 u26 26) u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z5596 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R u58 Z6313 58),Z1712,Z1712⟩,⟨Z2767,(R Z7253 u28 28),Z2767,Z2767⟩⟩,⟨⟨Z294,(R (R Z4745 u50 50) u76 76),Z294,Z294⟩,⟨Z1077,(R Z5748 u60 60),Z1077,Z1077⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6544 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2956 121),(R Z7616 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z483,(R Z5052 u60 60),Z483,Z483⟩,⟨(R u84 Z1225 84),(R Z5853 u50 50),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2047,Z6757,Z2047,Z2047⟩,⟨Z3390,Z7799,Z3390,Z3390⟩⟩,⟨⟨Z690,(R (R Z5389 u26 26) u107 107),Z690,Z690⟩,⟨(R u126 Z1539 126),Z6076,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2449 u107 107),(R Z6922 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4456,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,Z5631,Z909,Z909⟩,⟨Z1757,(R Z6364 u28 28),Z1757,Z1757⟩,⟨Z2826,Z7337,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4847 u60 60) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1124,(R (R Z5774 u42 42) u50 50),Z1124,Z1124⟩,⟨Z1902,Z6604,Z1902,Z1902⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7671 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z547,(R (R Z5275 u42 42) u60 60),Z547,Z547⟩,⟨Z1328,(R u58 Z5874 58),Z1328,Z1328⟩,⟨(R Z2186 u122 122),Z6811,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3488,(R Z7828 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z723 7),(R Z5414 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u91 Z1580 91),Z6136,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6981,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4582 u42 42) u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5668 u42 42),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1797,Z6428,Z1797,Z1797⟩,⟨Z2856,Z7443,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4883 u50 50) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R (R Z5794 u60 60) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1937,(R Z6656 u104 104),Z1937,Z1937⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z7729,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z620,(R Z5336 u26 26),Z620,Z620⟩,⟨(R u91 Z1391 91),Z5964,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6845 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3594⟩,⟨⟨Z771,Z5537,Z771,Z771⟩,⟨Z1603,Z6204,Z1603,Z1603⟩,⟨(R Z2611 u122 122),Z7031,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4236,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z809 u76 76),Z5577,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1666 1),(R Z6276 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,(R (R Z7135 u28 28) u116 116),Z2735,Z2735⟩⟩,⟨⟨Z268,(R (R Z4688 u50 50) u60 60),Z268,Z268⟩,⟨Z1049,(R Z5705 u60 60),Z1049,Z1049⟩,⟨Z1832,(R Z6496 u28 28),Z1832,Z1832⟩,⟨Z2897,(R Z7530 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z422 65),(R Z5010 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1208 u20 20),Z5828,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2018 71),Z6719,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3352,(R Z7763 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z653,(R (R Z5375 u26 26) u42 42),Z653,Z653⟩,⟨Z1485,Z6040,Z1485,Z1485⟩,⟨Z2407,Z6878,Z2407,Z2407⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4377,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z5603,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1741,Z6328,Z1741,Z1741⟩,⟨(R u126 Z2800 126),(R Z7273 u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z298,(R (R Z4782 u60 60) u76 76),Z298,Z298⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5753 u42 42) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1871,(R (R Z6564 u28 28) u116 116),Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z7636,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5198 u26 26) u42 42),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1232,(R Z5859 u50 50),Z1232,Z1232⟩,⟨Z2055,Z6772,Z2055,Z2055⟩,⟨Z3427,(R Z7809 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5395 u26 26) u60 60),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1545 126),(R u58 Z6089 58),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2453 u107 107),(R Z6936 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4472,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5641 u50 50) u60 60),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1761,Z6380,Z1761,Z1761⟩,⟨Z2833,Z7367,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4860 u42 42) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1128,(R Z5780 u42 42),Z1128,Z1128⟩,⟨Z1909,Z6620,Z1909,Z1909⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7687 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z553,(R Z5290 u60 60),Z553,Z553⟩,⟨(R Z1338 u122 122),(R u58 Z5898 58),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2207,Z6822,Z2207,Z2207⟩,⟨Z3503,(R Z7834 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),(R Z5512 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u91 Z1584 91),(R (R u58 Z6149 58) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2542 121),(R Z6993 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3824⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4595 u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),(R Z5672 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1816 u107 107),Z6448,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2862,(R (R Z7451 u28 28) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4889 u50 50) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R Z5800 u60 60) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6672,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3257,(R Z7737 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z626,(R (R Z5350 u26 26) u60 60),Z626,Z626⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5980,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2310,Z6852,Z2310,Z2310⟩,Z3613⟩,⟨⟨Z777,(R (R Z5549 u42 42) u60 60),Z777,Z777⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6216 u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z7043 u28 28),Z2620,Z2620⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4266 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z5582 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z6292,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2746,(R (R Z7165 u104 104) u116 116),Z2746,Z2746⟩⟩,⟨⟨Z286,Z4707,Z286,Z286⟩,⟨Z1058,(R Z5710 u42 42),Z1058,Z1058⟩,⟨Z1836,Z6512,Z1836,Z1836⟩,⟨Z2908,(R Z7568 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),Z5035,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),Z5834,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2023 71),(R Z6738 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R Z7767 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5379 u26 26) u42 42),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1496,Z6052,Z1496,Z1496⟩,⟨Z2429,Z6888,Z2429,Z2429⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4396,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z5612 u42 42),Z897,Z897⟩,⟨Z1749,(R u58 Z6337 58),Z1749,Z1749⟩,⟨(R u126 Z2809 126),(R Z7292 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4815 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,(R (R Z5760 u42 42) u107 107),Z1105,Z1105⟩,⟨Z1888,Z6576,Z1888,Z1888⟩,⟨(R (R u121 Z2964 121) u122 122),Z7642,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z492 u76 76),Z5224,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 Z1271 121),(R Z5864 u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z6783 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,(R Z7817 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5401 u26 26) u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1555,Z6104,Z1555,Z1555⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6941 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3787⟩⟩,⟨⟨⟨Z88,Z4486,Z88,Z88⟩,⟨(R Z943 u27 27),(R Z5648 u60 60),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1765,Z6400,Z1765,Z1765⟩,⟨Z2840,(R Z7395 u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4866 u42 42) u60 60) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R (R Z5784 u42 42) u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1920,(R (R u58 Z6633 58) u104 104),Z1920,Z1920⟩,⟨(R u126 Z3197 126),Z7698,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z564,Z5304,Z564,Z564⟩,⟨(R u91 Z1373 91),(R u58 Z5918 58),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2249,Z6831,Z2249,Z2249⟩,⟨Z3521,(R (R Z7844 u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),Z5520,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1589,Z6172,Z1589,Z1589⟩,⟨(R u121 Z2550 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3830⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4630,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5680,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1820,Z6460,Z1820,Z1820⟩,⟨Z2866,(R Z7472 u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z362 71),(R Z4895 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R (R Z5814 u60 60) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,(R Z6680 u104 104),Z1977,Z1977⟩,⟨(R Z3261 u128 128),(R (R Z7746 u28 28) u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z632,(R Z5355 u26 26),Z632,Z632⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5996,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),Z6859,(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,Z3619⟩,⟨⟨Z783,(R (R Z5557 u60 60) u107 107),Z783,Z783⟩,⟨Z1638,Z6236,Z1638,Z1638⟩,⟨Z2652,Z7061,Z2652,Z2652⟩,(R (R Z4010 u42 42) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4282 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z5587,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z6304,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2757,Z7193,Z2757,Z2757⟩⟩,⟨⟨Z290,Z4720,Z290,Z290⟩,⟨Z1073,Z5731,Z1073,Z1073⟩,⟨Z1848,Z6524,Z1848,Z1848⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7588 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z5045 u50 50) u60 60),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u84 Z1221 84),(R (R Z5841 u50 50) u60 60),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2036,Z6750,Z2036,Z2036⟩,⟨Z3384,Z7791,Z3384,Z3384⟩⟩,⟨⟨Z681,(R (R Z5383 u26 26) u107 107),Z681,Z681⟩,⟨(R u126 Z1530 126),(R u58 (R Z6061 u28 28) 58),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2437,Z6895,Z2437,Z2437⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4409,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z5627,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1753,Z6348,Z1753,Z1753⟩,⟨(R u126 Z2816 126),Z7298,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4823 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z5766 u42 42) u60 60),Z1114,Z1114⟩,⟨Z1897,Z6592,Z1897,Z1897⟩,⟨(R u121 Z3055 121),Z7654,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z515,Z5243,Z515,Z515⟩,⟨(R u121 Z1279 121),(R Z5869 u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2171,Z6794,Z2171,Z2171⟩,⟨Z3455,(R Z7824 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z716 7),(R Z5409 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1569,Z6120,Z1569,Z1569⟩,⟨Z2487,(R Z6972 u28 28),Z2487,Z2487⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4508 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z958 91),(R Z5653 u42 42),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1788,(R Z6412 u28 28),Z1788,Z1788⟩,⟨Z2852,Z7438,Z2852,Z2852⟩⟩,⟨⟨Z334,(R (R Z4875 u76 76) u107 107),Z334,Z334⟩,⟨(R u7 Z1145 7),(R (R Z5788 u42 42) u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1924,(R Z6648 u116 116),Z1924,Z1924⟩,⟨Z3211,(R Z7713 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z609,Z5309,Z609,Z609⟩,⟨(R u91 Z1387 91),(R u58 Z5942 58),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2280,Z6838,Z2280,Z2280⟩,⟨Z3546,(R Z7849 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z754,(R Z5526 u50 50),Z754,Z754⟩,⟨Z1594,Z6188,Z1594,Z1594⟩,⟨Z2605,Z7018,Z2605,Z2605⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4640,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5692,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1824,Z6472,Z1824,Z1824⟩,⟨Z2874,(R Z7486 u116 116),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z368 71),Z4968,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,Z5818,Z1196,Z1196⟩,⟨(R u7 Z1987 7),(R u58 Z6689 58),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3320,(R Z7753 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z641,(R (R Z5361 u26 26) u60 60),Z641,Z641⟩,⟨(R u84 Z1438 84),(R Z6012 u104 104),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2342 u110 110),Z6865,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3644⟩,⟨⟨Z798,Z5562,Z798,Z798⟩,⟨Z1649,Z6252,Z1649,Z1649⟩,⟨(R Z2661 u116 116),Z7075,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4042 u60 60) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40122 ok40122)
