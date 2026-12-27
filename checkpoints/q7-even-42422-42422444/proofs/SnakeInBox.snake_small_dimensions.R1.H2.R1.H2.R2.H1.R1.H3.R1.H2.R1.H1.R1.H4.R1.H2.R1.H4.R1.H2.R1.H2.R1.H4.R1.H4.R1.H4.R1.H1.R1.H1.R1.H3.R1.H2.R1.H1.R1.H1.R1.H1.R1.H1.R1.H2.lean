import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25483 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 90117) (lf 90117)) (node (lf 53330676293657) (lf 954875276826345500) (lf 53330676293657) (lf 53330676293657)) (node (lf 1613893) (lf 8043744296414825070664) (lf 1613893) (lf 1613893)) (node (lf 1071984270166999206) (lf 122058542137406) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1269899) (lf 1116992772475125814) (lf 1269899) (lf 1269899)) (node (lf 12282290339) (lf 116559775957036) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 126458870415456) (lf 44535388921869) (lf 44535388921869)) (lf 8523800679)) (node (node (lf 10403111059) (lf 15704580202) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 12080627764) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 127552744914956) (lf 14295916739) (lf 14295916739)) (lf 3326223)) (node (node (lf 88520954912905) (lf 8265123213309972791320) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653868811560468630) (lf 963882476215304250) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 104463939911706) (lf 69825364451407) (lf 69825364451407)) (lf 3440961))) (node (node (node (lf 1335431) (lf 963853892201398296) (lf 1335431) (lf 1335431)) (node (lf 1008911880453079192) (lf 117656200593436) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14295801989) (lf 963882478899740748) (lf 14295801989) (lf 14295801989)) (node (lf 16712016073) (lf 122058542137406) (lf 16712016073) (lf 16712016073))) (node (node (lf 385055) (lf 954868679756480523) (lf 385055) (lf 385055)) (node (lf 127555161342116) (lf 7822239241346715402292) (lf 127555161342116) (lf 127555161342116)) (node (lf 990906280989720716) (lf 82472499068936) (lf 990906280989720716) (lf 990906280989720716)) (lf 25233924214)) (node (node (lf 46731190509573) (lf 10200776728) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879702701) (lf 8486367065097252634678) (lf 11879702701) (lf 11879702701)) (node (lf 120960574963908) (lf 87970862596116) (lf 120960574963908) (lf 120960574963908)) (lf 3293467)) (node (node (lf 120407194820755) (lf 981879282806915100) (lf 120407194820755) (lf 120407194820755)) (node (lf 35738356211743) (lf 1053962166686400570) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556818512) (lf 96767761055776) (lf 193520556818512) (lf 193520556818512)) (lf 3424597))) (node (node (node (lf 2483200005) (lf 229387) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 136347898544156) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 8486484175180238897236) (lf 44535120437257) (lf 44535120437257)) (lf 630829)) (node (node (lf 1695919) (lf 13422911560) (lf 1695919) (lf 1695919)) (node (lf 1053936882281627786) (lf 7822284277342989189172) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16040714443) (lf 8781442887394336833544) (lf 16040714443) (lf 16040714443)) (lf 17249018049)) (node (node (lf 7822230218758660702340) (lf 7084369463003828371480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 954863185017077814) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905947) (lf 107762072190996) (lf 52232909905947) (lf 52232909905947)) (lf 3227943)) (node (node (lf 2214846491) (lf 100059450884124) (lf 2214846491) (lf 2214846491)) (node (lf 105565935485086) (lf 900825487046672448) (lf 105565935485086) (lf 105565935485086)) (node (lf 1859683) (lf 111061680865316) (lf 1859683) (lf 1859683)) (lf 3440993))) (node (node (node (lf 40133852209157) (lf 1008905281906409524) (lf 40133852209157) (lf 40133852209157)) (node (lf 1417381) (lf 1053936877918699564) (lf 1417381) (lf 1417381)) (node (lf 99740291179273090748661770) (lf 9150593984532266614870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 974931)) (node (node (lf 14026940557) (lf 1117010364392734806) (lf 14026940557) (lf 14026940557)) (node (lf 103915460059277) (lf 8265096207105371308084) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085524113) (lf 81373255860236) (lf 123709085524113) (lf 123709085524113)) (lf 3178761)) (node (node (lf 118209782210711) (lf 8633941001194523066392) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 12214845494) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 114359276273686) (lf 14832853197) (lf 14832853197)) (lf 3522869)) (node (node (lf 14966579355) (lf 136347495383068) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231151776) (lf 963875881829974080) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15571108036) (lf 127554758180906) (lf 15571108036) (lf 15571108036)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 117656804573195) (lf 286731) (lf 286731)) (node (lf 87046201075363972919820304) (lf 13690830876) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490495683) (lf 8265123239698251857992) (lf 13490495683) (lf 13490495683)) (node (lf 1908841) (lf 1654858) (lf 1908841) (lf 1908841))) (node (node (lf 80999653353768227677749252) (lf 109960223064122) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 9150548925446248644652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448781) (lf 1117015861346893920) (lf 5436448781) (lf 5436448781)) (lf 7986798647)) (node (node (lf 14161240211) (lf 16643981323) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 918834384642457654) (lf 12819243183) (lf 12819243183)) (node (lf 14430134419) (lf 8781559983183671934988) (lf 14430134419) (lf 14430134419)) (lf 3211543)) (node (node (lf 84122707067016) (lf 981868290106933272) (lf 84122707067016) (lf 84122707067016)) (node (lf 1414164371814629402) (lf 1053954470104891450) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195727) (lf 111061009776666) (lf 123710025195727) (lf 123710025195727)) (lf 3195205))) (node (node (node (lf 1597579) (lf 83571944439832) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 1035951066443415580) (lf 1335331) (lf 1335331)) (node (lf 6912925769) (lf 123158993305676) (lf 6912925769) (lf 6912925769)) (node (lf 7449960491) (lf 114362765934666) (lf 7449960491) (lf 7449960491))) (node (node (lf 1187975) (lf 1008911876090232843) (lf 1187975) (lf 1187975)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 87970057289736) (lf 6376005711) (lf 6376005711)) (lf 16712122600)) (node (node (lf 83418980732527781374738436) (lf 94568200896536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686289) (lf 8633977046484216512566) (lf 11879686289) (lf 11879686289)) (node (lf 120960574849172) (lf 7010510426915794632724) (lf 120960574849172) (lf 120960574849172)) (lf 3490077)) (node (node (lf 119857170497674) (lf 819754091852234780) (lf 119857170497674) (lf 119857170497674)) (node (lf 69823216705583) (lf 1053965465221333050) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025212065) (lf 122056528871456) (lf 123710025212065) (lf 123710025212065)) (lf 3490135))) (node (node (node (lf 10000343173) (lf 8455946251) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 123159530176596) (lf 128106595131529) (lf 128106595131529)) (lf 69826438324303)) (node (node (lf 2214731789) (lf 13690830859) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 105565196386356) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 127552476479496) (lf 53331750395977) (lf 53331750395977)) (lf 3187075)) (node (node (lf 47832447000599) (lf 100065759117336) (lf 47832447000599) (lf 47832447000599)) (node (lf 29140480991253) (lf 9150548930943806783542) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558297154224209946) (lf 127553281785876) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244331)) (node (node (lf 2080595991) (lf 1035927976698888220) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 8486421113790339317824) (lf 35738356162593) (lf 35738356162593)) (node (lf 1925347) (lf 104464745218086) (lf 1925347) (lf 1925347)) (lf 3457383))) (node (node (node (lf 1188989885655097348) (lf 98965107228724) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 99517413499013) (lf 7379562415175108132908) (lf 99517413499013) (lf 99517413499013)) (node (lf 129206375243971) (lf 1035945570495938646) (lf 129206375243971) (lf 129206375243971)) (lf 2023651)) (node (node (lf 11879587985) (lf 14630871130) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 117659824472116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1008921229322190992) (lf 84671790792716) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326217)) (node (node (lf 7896026205551489900678) (lf 8265060162915189489688) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512780695877238806) (lf 954868679756480570) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008927827197329612) (lf 111060741341206) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3359035)) (node (node (lf 1318945) (lf 954868679756480540) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 123158187999296) (lf 1597507) (lf 1597507)) (node (lf 15570862244) (lf 127554758180906) (lf 15570862244) (lf 15570862244)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 810731504870522904) (lf 548899) (lf 548899)) (node (lf 123705863954585) (lf 1008922871206674460) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747322053) (lf 126457259802696) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712016103) (lf 1818718) (lf 16712016103) (lf 16712016103))) (node (node (lf 112711552835717) (lf 136348502523962) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879637129) (lf 126455380754476) (lf 11879637129) (lf 11879637129)) (node (lf 112713566560397) (lf 1117019159881777254) (lf 112713566560397) (lf 112713566560397)) (lf 16712130743)) (node (node (lf 29138736029715) (lf 136348502573176) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 12214288438) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 127552744914956) (lf 1744981) (lf 1744981)) (lf 3326231)) (node (node (lf 32437673631771) (lf 8634112137980363456536) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953559213) (lf 981901273039798330) (lf 12953559213) (lf 12953559213)) (node (lf 122610245099727) (lf 130852219371546) (lf 122610245099727) (lf 122610245099727)) (lf 3342663))) (node (node (node (lf 7158066364012550996100) (lf 105562176487452) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 123153758814236) (lf 2886000675) (lf 2886000675)) (node (lf 1468229559387799618) (lf 128656551526476) (lf 1468229559387799618) (lf 1468229559387799618)) (node (lf 131407411962027) (lf 130856782774366) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302667) (lf 12886007872) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 954862082686664756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 7453223270889304653832) (lf 7449731147) (lf 7449731147)) (lf 1810621)) (node (node (lf 117110136283283) (lf 7084360455804573614104) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421747) (lf 8633995060882726027318) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068439) (lf 96766955749396) (lf 135804653068439) (lf 135804653068439)) (lf 3244321)) (node (node (lf 15944730714125) (lf 918833285130780700) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 15435874362) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709890896033) (lf 107762877497376) (lf 123709890896033) (lf 123709890896033)) (lf 3490139))) (node (node (node (lf 11074117765) (lf 819754097288069172) (lf 11074117765) (lf 11074117765)) (node (lf 1315079681447600132) (lf 7379517379178834346028) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 127556839309448) (lf 128657088397396) (lf 127556839309448) (lf 127556839309448)) (lf 13503584176538181550126)) (node (node (lf 3288473609) (lf 14227767307) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 109963242962996) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502292496) (lf 8191210127429340741640) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3293443)) (node (node (lf 10256777044238889312274) (lf 1053925882802421784) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 169328347742228) (lf 981884782781349942) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245001371) (lf 87970996813846) (lf 122610245001371) (lf 122610245001371)) (lf 3211569)) (node (node (lf 6375596055) (lf 100064014286876) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 8043735284817523802176) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 122056931524646) (lf 15504007363) (lf 15504007363)) (lf 3391851))) (node (node (node (lf 13490069641) (lf 864791193073483830) (lf 13490069641) (lf 13490069641)) (node (lf 1368103) (lf 864785694911365164) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 1117010363788755030) (lf 129207314800843) (lf 129207314800843)) (lf 1859763)) (node (node (lf 1543675923) (lf 15033171979) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 8486484157588052852788) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 90169349013516) (lf 5839167571) (lf 5839167571)) (lf 3260685)) (node (node (lf 13745439023113) (lf 8043735262827291246616) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 1053947873035026490) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 7010483408616565243930) (lf 69825498701915) (lf 69825498701915)) (lf 3506491)) (node (node (lf 35736342749209) (lf 1053947873035026460) (lf 35736342749209) (lf 35736342749209)) (node (lf 680003) (lf 136352327729216) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 127555160834096) (lf 7047274535) (lf 7047274535)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 864774700399067160) (lf 1204357) (lf 1204357)) (node (lf 123708011454617) (lf 1035945568885194780) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490495621) (lf 116561923440716) (lf 13490495621) (lf 13490495621)) (node (lf 15638257865) (lf 111063425695806) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891648401546) (lf 8456192011) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 15637815461) (lf 11543756844) (lf 15637815461) (lf 15637815461)) (node (lf 990906280989769924) (lf 76974940848136) (lf 990906280989769924) (lf 990906280989769924)) (lf 1117028512710705334)) (node (node (lf 29139004497941) (lf 918817891967795224) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 7527136373262611120182) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 7010456383720266088468) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3522841)) (node (node (lf 50031738740763) (lf 10201579544) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 1053959967663112250) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708908190) (lf 91270202834976) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244369))) (node (node (node (lf 2483101701) (lf 116557561364508) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 15704342556) (lf 12013838499) (lf 12013838499)) (node (lf 4899512329) (lf 1117004866230616140) (lf 4899512329) (lf 4899512329)) (lf 130857655943338)) (node (node (lf 1433735) (lf 105562176995392) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 12080070708) (lf 129204361715875) (lf 129204361715875)) (node (lf 14027448523) (lf 93467615510536) (lf 14027448523) (lf 14027448523)) (lf 1720444884563640382)) (node (node (lf 117110136283269) (lf 8486313005409049673752) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959873587) (lf 8043735279319965663286) (lf 3959873587) (lf 3959873587)) (node (lf 135254360342678) (lf 122055723565076) (lf 135254360342678) (lf 135254360342678)) (lf 3227941)) (node (node (lf 1279039888305635340) (lf 1035926877187244060) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691372703) (lf 1032250) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564941984) (lf 96768029491236) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 954862086109429812) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 100067101294636) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 1117009264277127252) (lf 58829979623499) (lf 58829979623499)) (lf 131407344877742)) (node (node (lf 5436219409) (lf 981902375571374166) (lf 5436219409) (lf 5436219409)) (node (lf 103915728511147) (lf 112162266251316) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085573321) (lf 122054918258696) (lf 123709085573321) (lf 123709085573321)) (lf 3449251)) (node (node (lf 118207768879251) (lf 7379562404179991855128) (lf 118207768879251) (lf 118207768879251)) (node (lf 103366241173652) (lf 126456051843126) (lf 103366241173652) (lf 103366241173652)) (node (lf 990912328639266970) (lf 93468555034646) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375413)) (node (node (lf 12819112095) (lf 117653516009500) (lf 12819112095) (lf 12819112095)) (node (lf 106115557105825) (lf 9150539929242110165056) (lf 106115557105825) (lf 106115557105825)) (node (lf 15638225093) (lf 122056931524646) (lf 15638225093) (lf 15638225093)) (lf 3482023))) (node (node (node (lf 221195) (lf 963870385144250422) (lf 221195) (lf 221195)) (node (lf 1324087980348203042) (lf 8486421102795223040044) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 8634058124478226456714) (lf 128657491050586) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8523817079)) (node (node (lf 10134659219) (lf 15436177510) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 1008905281033994292) (lf 7449485359) (lf 7449485359)) (node (lf 5839151171) (lf 96766418878476) (lf 5839151171) (lf 5839151171)) (lf 3211535)) (node (node (lf 1261025489527668744) (lf 8043744270026546003992) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1107989974220161190) (lf 13422362682) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690001951) (lf 91269800181786) (lf 53332690001951) (lf 53332690001951)) (lf 3309887)) (node (node (lf 35736342732817) (lf 1008916274136809500) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235326147) (lf 8265096218100487585864) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 111062486171696) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 83571943604235) (lf 155653) (lf 155653)) (node (lf 53330676293649) (lf 963882476215304220) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734143692867) (lf 8265105225299742343240) (lf 46734143692867) (lf 46734143692867)) (node (lf 1108013067185963174) (lf 130854635290686) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 1400971) (lf 100064618856502) (lf 1400971) (lf 1400971)) (node (lf 12282355879) (lf 9150539918246993887276) (lf 12282355879) (lf 12282355879)) (node (lf 5167996997) (lf 128657893703776) (lf 5167996997) (lf 5167996997)) (lf 8523800663)) (node (node (lf 12013723795) (lf 15704342539) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 1116991672091082804) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 130851279847436) (lf 14295916691) (lf 14295916691)) (lf 3195157)) (node (node (lf 720660063086346376) (lf 8634058094784834912280) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576115739) (lf 981896874993221690) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364418591) (lf 1261594) (lf 69825364418591) (lf 69825364418591)) (lf 3506497))) (node (node (node (lf 1597575) (lf 981868290710913048) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079184) (lf 1008926169741606940) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7822338331541218279556) (lf 119860458373196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 127556100358206) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 954868683447631936) (lf 647215) (lf 647215)) (node (lf 127554490237064) (lf 8043600170231632674868) (lf 127554490237064) (lf 127554490237064)) (node (lf 1695823) (lf 82472499068936) (lf 1695823) (lf 1695823)) (lf 25233924200)) (node (node (lf 46732801187861) (lf 83571339657240) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 105565330604086) (lf 106114751783085) (lf 106114751783085)) (node (lf 120960574963860) (lf 90169885884436) (lf 120960574963860) (lf 120960574963860)) (lf 3375389)) (node (node (lf 86871821664394) (lf 1053936877918584860) (lf 86871821664394) (lf 86871821664394)) (node (lf 69823350956087) (lf 14630469690) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520556818464) (lf 104464342564896) (lf 193520556818464) (lf 193520556818464)) (lf 3490133))) (node (node (node (lf 4630683653) (lf 1138716) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 7084360466799689891884) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874249) (lf 119860995244116) (lf 57729796874249) (lf 57729796874249)) (lf 1957999)) (node (node (lf 7600842271574581133446) (lf 1117002667811340360) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1053937981793255562) (lf 7896071253637961613364) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040845519) (lf 104462731952136) (lf 16040845519) (lf 16040845519)) (lf 17248821441)) (node (node (lf 954862087049461892) (lf 7527091320773662916632) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282388627) (lf 8486466144289054965814) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 111060607123476) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 2214846487) (lf 864791188308672540) (lf 2214846487) (lf 2214846487)) (node (lf 864796144030826654) (lf 7822338327135587500096) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181492323) (lf 122056797306916) (lf 7181492323) (lf 7181492323)) (lf 3490145))) (node (node (node (lf 1188963496839159812) (lf 12080021515) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12148056197) (lf 11543199788) (lf 12148056197) (lf 12148056197)) (node (lf 120410416455883) (lf 1008923972731666518) (lf 120410416455883) (lf 120410416455883)) (lf 974899)) (node (node (lf 10805715081) (lf 117656804900950) (lf 10805715081) (lf 10805715081)) (node (lf 103915728511117) (lf 8486457135990288580660) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322191048) (lf 82472767504396) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211529)) (node (node (lf 6715326495144419672198) (lf 105563317338136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307581975) (lf 1116992771602710582) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 1228822) (lf 15101305045) (lf 15101305045)) (lf 3359031)) (node (node (lf 12819095703) (lf 8456192028) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595480224) (lf 119859653066816) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15571108004) (lf 104465013653546) (lf 15571108004) (lf 15571108004)) (lf 3375481)))) (node (node (node (node (lf 548875) (lf 83571943637016) (lf 548875) (lf 548875)) (node (lf 87046201075363972919787536) (lf 1117004865827602460) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289283) (lf 981894678385999944) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 1704016) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000833945388945089052676) (lf 117656804573242) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637157) (lf 119858310889516) (lf 11879637157) (lf 11879637157)) (node (lf 114912724082885) (lf 128658296356966) (lf 114912724082885) (lf 114912724082885)) (lf 7986667575)) (node (node (lf 7748434236364146507923) (lf 16644137080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 954863182198292534) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 114358605185036) (lf 14698569923) (lf 14698569923)) (lf 3227927)) (node (node (lf 87971199107208) (lf 8634085116382599184408) (lf 87971199107208) (lf 87971199107208)) (node (lf 1414164371814563866) (lf 13690830906) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195679) (lf 114359544709146) (lf 123710025195679) (lf 123710025195679)) (lf 3162439))) (node (node (node (lf 1335443) (lf 98965106622492) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 1053965465221333020) (lf 2617548835) (lf 2617548835)) (node (lf 1468220762757857346) (lf 9150593979034708475980) (lf 1468220762757857346) (lf 1468220762757857346)) (node (lf 7181262891) (lf 130855440597066) (lf 7181262891) (lf 7181262891))) (node (node (lf 1302673) (lf 1035933476472012864) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 819754096684089396) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 87970057289736) (lf 7449747535) (lf 7449747535)) (lf 17181909224)) (node (node (lf 83418980840616371656237074) (lf 9150359763266782461976) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12953460881) (lf 109963377180726) (lf 12953460881) (lf 12953460881)) (node (lf 1761367) (lf 91269397528596) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 981871590588432522) (lf 98959939239964) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216705567) (lf 15033172026) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345490641) (lf 127554087092256) (lf 141302345490641) (lf 141302345490641)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 864785695783780396) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 9150395803058917769260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127557309112516) (lf 9150593983432754987092) (lf 127557309112516) (lf 127557309112516)) (lf 69826438324271)) (node (node (lf 3288473613) (lf 13691347020) (lf 3288473613) (lf 3288473613)) (node (lf 3288703019) (lf 9150449850652492824628) (lf 3288703019) (lf 3288703019)) (node (lf 53331750395921) (lf 130851011411976) (lf 53331750395921) (lf 53331750395921)) (lf 3195139)) (node (node (lf 47832447049751) (lf 819738703521300504) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328347856932) (lf 963870384271835190) (lf 169328347856932) (lf 169328347856932)) (node (lf 1558295504352788506) (lf 130851816718356) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260715)) (node (node (lf 4228112411) (lf 1053942375476805660) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 8633995066380284166208) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859779) (lf 111061815083046) (lf 1859779) (lf 1859779)) (lf 3178857))) (node (node (node (lf 10268778629) (lf 98964502642699) (lf 10268778629) (lf 10268778629)) (node (lf 12148121765) (lf 7527136367765052981292) (lf 12148121765) (lf 12148121765)) (node (lf 129207314784459) (lf 128657222615126) (lf 129207314784459) (lf 129207314784459)) (lf 2023635)) (node (node (lf 14027071633) (lf 119855828156506) (lf 14027071633) (lf 14027071633)) (node (lf 846773498580123788) (lf 9150548929844295155764) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1008921229322158224) (lf 87970325725196) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3178765)) (node (node (lf 7896026205551422750854) (lf 8633995044390051610648) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 963875879145439290) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826911) (lf 114359276273686) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 18144022470681) (lf 963875879145439260) (lf 18144022470681) (lf 18144022470681)) (node (lf 565315) (lf 126456722931776) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 107763951239216) (lf 1892455) (lf 1892455)) (lf 3473785)))) (node (node (node (node (lf 9518817198302440800260) (lf 810731505138958360) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 123708011454623) (lf 1035944469373550620) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758963909) (lf 128656283091016) (lf 13758963909) (lf 13758963909)) (node (lf 15638257865) (lf 1900648) (lf 15638257865) (lf 15638257865))) (node (node (lf 774698310208405636) (lf 136347495383051) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15637815463) (lf 128654404042796) (lf 15637815463) (lf 15637815463)) (node (lf 121510062301381) (lf 136355146301546) (lf 121510062301381) (lf 121510062301381)) (lf 16577781975)) (node (node (lf 29139004465171) (lf 810731499300290584) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226791) (lf 1116992771199549494) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 82473304375316) (lf 46734814781461) (lf 46734814781461)) (lf 3408153)) (node (node (lf 50029859676187) (lf 126454038577176) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058221) (lf 14227767354) (lf 12685058221) (lf 12685058221)) (node (lf 122610245099679) (lf 90170691190816) (lf 122610245099679) (lf 122610245099679)) (lf 3260747))) (node (node (node (lf 1089541) (lf 105557411463179) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 1053968763756265500) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 9150639015030982262860) (lf 1646665) (lf 1646665)) (lf 131407411765419)) (node (node (lf 1433739) (lf 12885426187) (lf 1433739) (lf 1433739)) (node (lf 90068884532267569981440010) (lf 963869282075623476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 778319) (lf 8781388844198808289288) (lf 778319) (lf 778319)) (lf 17181671612)) (node (node (lf 99516071190661) (lf 7822230218754297856024) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959857203) (lf 112162400469046) (lf 3959857203) (lf 3959857203)) (node (lf 135254830145746) (lf 104463537258516) (lf 135254830145746) (lf 135254830145746)) (lf 3277089)) (node (node (lf 18143888187405) (lf 954862082686615580) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251527134608588390430) (lf 126452293746746) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 141302345375905) (lf 111061412429856) (lf 141302345375905) (lf 141302345375905)) (lf 3539291))) (node (node (node (lf 13221601413) (lf 864790093561856052) (lf 13221601413) (lf 13221601413)) (node (lf 11611185315) (lf 7527091331768779194412) (lf 11611185315) (lf 11611185315)) (node (lf 127557309112456) (lf 1053958869493825620) (lf 127557309112456) (lf 127557309112456)) (lf 131407411994831)) (node (node (lf 5435957257) (lf 1117009264881107028) (lf 5435957257) (lf 5435957257)) (node (lf 3288703013) (lf 7896125296833490157620) (lf 3288703013) (lf 3288703013)) (node (lf 12396644407632502259728) (lf 8560145008904202862600) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3318163)) (node (node (lf 10256777044239291973655) (lf 10201022488) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 103915996995733) (lf 123157516910646) (lf 103915996995733) (lf 103915996995733)) (node (lf 999920078253867210) (lf 87970996813846) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244337)) (node (node (lf 6375858207) (lf 105557411708956) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421873) (lf 8265096213702441074752) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007331) (lf 127554489745446) (lf 15504007331) (lf 15504007331)) (lf 3457387))) (node (node (node (lf 13490135177) (lf 900819990092513334) (lf 13490135177) (lf 13490135177)) (node (lf 30239724199971) (lf 7896107278036934131756) (lf 30239724199971) (lf 30239724199971)) (node (lf 129207314768067) (lf 123159932829786) (lf 129207314768067) (lf 129207314768067)) (lf 1728691)) (node (node (lf 1812111379) (lf 123154363039840) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 119858847760436) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 91268860657676) (lf 6107603027) (lf 6107603027)) (lf 3293453)) (node (node (lf 18143619768329) (lf 8486457120597125791768) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322663) (lf 12885426234) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034719) (lf 87971265249306) (lf 53332690034719) (lf 53332690034719)) (lf 3522875)) (node (node (lf 53330676293663) (lf 12885426204) (lf 53330676293663) (lf 53330676293663)) (node (lf 811075) (lf 12885934144) (lf 811075) (lf 811075)) (node (lf 61029808365607) (lf 130853695766576) (lf 61029808365607) (lf 61029808365607)) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 900803497418096664) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 1053959967663112220) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295867589) (lf 9150539935839179931724) (lf 14295867589) (lf 14295867589)) (node (lf 16712016073) (lf 114361960628286) (lf 16712016073) (lf 16712016073))) (node (node (lf 918828891447050372) (lf 9329164346) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15637717129) (lf 819754092120686644) (lf 15637717129) (lf 15637717129)) (node (lf 936861435992506508) (lf 81372987424776) (lf 936861435992506508) (lf 936861435992506508)) (lf 2039929)) (node (node (lf 46731190542357) (lf 963853888912588824) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 7822284278442500816950) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681532436) (lf 84672327663636) (lf 186922681532436) (lf 186922681532436)) (lf 3195163)) (node (node (lf 85231410240267290920763402) (lf 900814488306286620) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 14362001466) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008928926440472734) (lf 8191102054232423186464) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342673))) (node (node (node (lf 4630585349) (lf 117656804573212) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 128651317035036) (lf 15235063971) (lf 15235063971)) (node (lf 7047094345) (lf 8043744303011894837332) (lf 7047094345) (lf 7047094345)) (lf 129207784521898)) (node (node (lf 1695879) (lf 105561572507659) (lf 1695879) (lf 1695879)) (node (lf 783720904639398026) (lf 98964502691892) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 96766150443016) (lf 14966989007) (lf 14966989007)) (lf 1720444884563509310)) (node (node (lf 810731505810817156) (lf 98966247473176) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282405043) (lf 8634031089679745056822) (lf 12282405043) (lf 12282405043)) (node (lf 135254830145686) (lf 127553281785876) (lf 135254830145686) (lf 135254830145686)) (lf 3309861)) (node (node (lf 1279038238836817932) (lf 12080021532) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864796144030826654) (lf 136347898544186) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9445746397716005126304) (lf 104464611000356) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342687))) (node (node (node (lf 1122439) (lf 954862086377865268) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 819749698637578284) (lf 12148056227) (lf 12148056227)) (node (lf 50033081278531) (lf 119861129461846) (lf 50033081278531) (lf 50033081278531)) (lf 1076488969238724782)) (node (node (lf 9731940489) (lf 1035945571099918422) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292621) (lf 9150503893848021368884) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 127552476479496) (lf 123709085556937) (lf 123709085556937)) (lf 3514795)) (node (node (lf 100615985504407) (lf 7527136356769936703512) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517749035156) (lf 1035927978309894198) (lf 99517749035156) (lf 99517749035156)) (node (lf 999919527894007962) (lf 96767089967126) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391797)) (node (node (lf 14966595743) (lf 119852807700508) (lf 14966595743) (lf 14966595743)) (node (lf 141300197630113) (lf 954868682575216704) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638225061) (lf 96768432144426) (lf 15638225061) (lf 15638225061)) (lf 3359091))) (node (node (node (lf 352267) (lf 981884783385329718) (lf 352267) (lf 352267)) (node (lf 1324114368627269666) (lf 112161729380396) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 8634058124478159274122) (lf 136354072559706) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8121147495)) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 126455917625396) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 104463000387596) (lf 6107586627) (lf 6107586627)) (lf 3244303)) (node (node (lf 88520954929301) (lf 8265105198911463276568) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220161174) (lf 1117002666804314170) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 69825498701903) (lf 93468823470106) (lf 69825498701903) (lf 69825498701903)) (lf 3350935)) (node (node (lf 53328528777233) (lf 1053952271081603100) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161633475) (lf 116561655005256) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777063) (lf 114361021104176) (lf 131407277777063) (lf 131407277777063)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 9059926027) (lf 286725) (lf 286725)) (node (lf 87045020344130017658339344) (lf 1008918473160097820) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 117661166649416) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365787996326) (lf 1605700) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1663115) (lf 105562176487482) (lf 1663115) (lf 1663115)) (node (lf 15503581351) (lf 8634040091381441675308) (lf 15503581351) (lf 15503581351)) (node (lf 5167996941) (lf 136354475212896) (lf 5167996941) (lf 5167996941)) (lf 8523800631)) (node (node (lf 14161207443) (lf 15704612970) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 864791188308705334) (lf 11879702699) (lf 11879702699)) (node (lf 14698602707) (lf 104463000387596) (lf 14698602707) (lf 14698602707)) (lf 3227925)) (node (node (lf 720660063086346376) (lf 119856968712216) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 1008918473160097850) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 122056126218266) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522881))) (node (node (node (lf 1204363) (lf 1035911486239457304) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624741008) (lf 14630469660) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5839069251) (lf 981896877409255500) (lf 5839069251) (lf 5839069251)) (node (lf 7449960547) (lf 130854635290686) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593105864873607178) (lf 963875882433953856) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 127555161342088) (lf 8264961099116549947444) (lf 127555161342088) (lf 127555161342088)) (node (lf 5436465227) (lf 84671522357256) (lf 5436465227) (lf 5436465227)) (lf 140754200477928)) (node (node (lf 46732801122309) (lf 7379472332187444281368) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460911) (lf 9150449851752004452406) (lf 12953460911) (lf 12953460911)) (node (lf 117112082825364) (lf 90169885884436) (lf 117112082825364) (lf 117112082825364)) (lf 3391773)) (node (node (lf 981871590588432522) (lf 11543085084) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823350956079) (lf 1117012562409111610) (lf 69823350956079) (lf 69823350956079)) (node (lf 193520556703776) (lf 114359947362336) (lf 193520556703776) (lf 193520556703776)) (lf 3539285))) (node (node (node (lf 4630814725) (lf 136348502523932) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 7379508371979579588652) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035269) (lf 9150566961834990714964) (lf 128107132035269) (lf 128107132035269)) (lf 69826438324327)) (node (node (lf 1187857) (lf 109960223506504) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 8043645206227906461748) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1114120) (lf 1712209) (lf 1712209)) (lf 141303889002688)) (node (node (lf 954862087250813060) (lf 8486322012608304431128) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 819754100241744018) (lf 8634040096878999814198) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1558297154224275530) (lf 114359142055956) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326247)) (node (node (lf 4228128799) (lf 900819985864507420) (lf 4228128799) (lf 4228128799)) (node (lf 105015575691422) (lf 7896125303430559924288) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181459523) (lf 130852890460196) (lf 7181459523) (lf 7181459523)) (lf 3514795))) (node (node (node (lf 9740205143287027277828) (lf 12080734260) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1482917) (lf 1116987273641410604) (lf 1482917) (lf 1482917)) (node (lf 129206509478091) (lf 8634112172065223917654) (lf 129206509478091) (lf 129206509478091)) (lf 679987)) (node (node (lf 11879456905) (lf 117656200593419) (lf 11879456905) (lf 11879456905)) (node (lf 103915460010125) (lf 116560312827956) (lf 103915460010125) (lf 103915460010125)) (node (lf 8265082710607389065360) (lf 7010456379322219577356) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227913)) (node (node (lf 7895918115861830975622) (lf 864774699795087384) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437512784544503578662) (lf 900825483422728250) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305037) (lf 122055857782806) (lf 15101305037) (lf 15101305037)) (lf 3424567)) (node (node (lf 14966579351) (lf 900825483422728220) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231053472) (lf 981890280339488832) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 127558517031076) (lf 111062083518506) (lf 127558517031076) (lf 127558517031076)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 83572212072472) (lf 286739) (lf 286739)) (node (lf 87046201075363972785569808) (lf 112158642372636) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13758931139) (lf 123158724870216) (lf 13758931139) (lf 13758931139)) (node (lf 197919140266056) (lf 122059750096976) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 81000834017446539126980612) (lf 475147) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11208532105) (lf 8634085127377715462188) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082829) (lf 136354877866086) (lf 114912724082829) (lf 114912724082829)) (lf 16712130791)) (node (node (lf 1220629) (lf 1106046) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 963870381587251254) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 8781587004781436207116) (lf 14698569875) (lf 14698569875)) (lf 3277079)) (node (node (lf 87971199090824) (lf 123155503644696) (lf 87971199090824) (lf 87971199090824)) (node (lf 1414162721943142426) (lf 1117004865827602490) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162959) (lf 122056126218266) (lf 123710025162959) (lf 123710025162959)) (lf 3227975))) (node (node (node (lf 1597587) (lf 98965375057948) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 15033171996) (lf 2885984291) (lf 2885984291)) (node (lf 1468229558850879554) (lf 126457528238156) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 61030076604459) (lf 127557308317776) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433745) (lf 1035933476740448320) (lf 1433745) (lf 1433745)) (node (lf 58827831861283) (lf 864790088797077556) (lf 58827831861283) (lf 58827831861283)) (node (lf 647243) (lf 8191075019440519381000) (lf 647243) (lf 647243)) (lf 2105565)) (node (node (lf 99516071190675) (lf 6715425574329711493144) (lf 99516071190675) (lf 99516071190675)) (node (lf 864788446912544912) (lf 900819989488533558) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376054807) (lf 93468420816916) (lf 6376054807) (lf 6376054807)) (lf 3178785)) (node (node (lf 18143888236565) (lf 864790088797028380) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216672815) (lf 1117015860944044090) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 130852622024736) (lf 123710025113761) (lf 123710025113761)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 11543085067) (lf 13221568645) (lf 13221568645)) (node (lf 1315075282931302404) (lf 819749694074175532) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 114362699776136) (lf 1008922873220038740) (lf 114362699776136) (lf 114362699776136)) (lf 69826438291535)) (node (node (lf 5435957261) (lf 963886877550231636) (lf 5435957261) (lf 5435957261)) (node (lf 24741897609229) (lf 864790092957876276) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 7674701293364533772296) (lf 53331750363153) (lf 53331750363153)) (lf 3227907)) (node (node (lf 10256632915856673923090) (lf 864774695634288664) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 169328347856916) (lf 119858981978166) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610379350171) (lf 84672461881366) (lf 122610379350171) (lf 122610379350171)) (lf 3309867)) (node (node (lf 6375596059) (lf 12214255644) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 112163071557696) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859747) (lf 114360350015526) (lf 1859747) (lf 1859747)) (lf 3309929))) (node (node (node (lf 13490004101) (lf 98965375664180) (lf 13490004101) (lf 13490004101)) (node (lf 11611185285) (lf 8265006130714777223212) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 136353804124246) (lf 120410416439491) (lf 120410416439491)) (lf 2023603)) (node (node (lf 14027202705) (lf 119855223881739) (lf 14027202705) (lf 14027202705)) (node (lf 846771849111306380) (lf 963869284760207412) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1008921229187940496) (lf 7010483400919983849484) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3195149)) (node (node (lf 1253401) (lf 112160387203096) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 981890277923356730) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690034775) (lf 122055857782806) (lf 53332690034775) (lf 53332690034775)) (lf 3440955)) (node (node (lf 35736342749213) (lf 981890277923356700) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033730115) (lf 1035933475868033088) (lf 5033730115) (lf 5033730115)) (node (lf 7449944167) (lf 1441840) (lf 7449944167) (lf 7449944167)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 819738704125280280) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 14227767324) (lf 106113677861009) (lf 106113677861009)) (node (lf 112713432342661) (lf 136352864600136) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908967) (lf 1949806) (lf 1908967) (lf 1908967))) (node (node (lf 918813498284261508) (lf 136348770959418) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15637733513) (lf 9150638997438796218412) (lf 15637733513) (lf 15637733513)) (node (lf 114912724033677) (lf 15704506474) (lf 114912724033677) (lf 114912724033677)) (lf 16577781943)) (node (node (lf 46731190509587) (lf 83566776254488) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040452263) (lf 100064014319670) (lf 16040452263) (lf 16040452263)) (node (lf 186922681647172) (lf 82473304375316) (lf 186922681647172) (lf 186922681647172)) (lf 3424537)) (node (node (lf 32437539397651) (lf 128653061865496) (lf 32437539397651) (lf 32437539397651)) (node (lf 105565801316524) (lf 1117009263874179130) (lf 105565801316524) (lf 105565801316524)) (node (lf 1008928926708973774) (lf 90170691190816) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3342667))) (node (node (node (lf 872488965) (lf 109960223064092) (lf 872488965) (lf 872488965)) (node (lf 6644097059) (lf 15435874332) (lf 6644097059) (lf 6644097059)) (node (lf 5436416069) (lf 136353133035596) (lf 5436416069) (lf 5436416069)) (lf 130857656139978)) (node (node (lf 1695883) (lf 1116998269764829248) (lf 1695883) (lf 1695883)) (node (lf 129204361732267) (lf 981883680853540916) (lf 129204361732267) (lf 129204361732267)) (node (lf 909391) (lf 91268592222216) (lf 909391) (lf 909391)) (lf 69826438225983)) (node (node (lf 117108257235077) (lf 8043591147639215128600) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187619) (lf 918834387998048310) (lf 3557187619) (lf 3557187619)) (node (lf 122060220809366) (lf 114359142055956) (lf 122060220809366) (lf 122060220809366)) (lf 3178789)) (node (node (lf 10477894764999764770828) (lf 981883680853491740) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 96114251522628260181950494) (lf 15704342586) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1153045214564942032) (lf 130852622024736) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244383))) (node (node (node (lf 11074183301) (lf 864790088797028363) (lf 11074183301) (lf 11074183301)) (node (lf 12148056227) (lf 7822239236948668891180) (lf 12148056227) (lf 12148056227)) (node (lf 1044949476249731208) (lf 136353669906516) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 131407411994799)) (node (node (lf 3288604689) (lf 116557293273172) (lf 3288604689) (lf 3288604689)) (node (lf 3020201997) (lf 8265060178308352278580) (lf 3020201997) (lf 3020201997)) (node (lf 114912858317001) (lf 8781505937789120135176) (lf 114912858317001) (lf 114912858317001)) (lf 3326211)) (node (node (lf 10256777044239291965458) (lf 1116976278525132824) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 99517816152213) (lf 9150593966940080570422) (lf 99517816152213) (lf 99517816152213)) (node (lf 999920078253867162) (lf 90170020102166) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260721)) (node (node (lf 10805829787) (lf 112155286781980) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 8634031095177303195712) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442819) (lf 130853024677926) (lf 15772442819) (lf 15772442819)) (lf 3244399))) (node (node (node (lf 7379382255801213173892) (lf 954863185621057590) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628540137507) (lf 109962706092076) (lf 56628540137507) (lf 56628540137507)) (node (lf 8043708269824413548682) (lf 9150593986731289870426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 135255098540210)) (node (node (lf 1812127763) (lf 123153758814219) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 981883683269722164) (lf 3288719399) (lf 3288719399)) (node (lf 5704933443) (lf 91268860657676) (lf 5704933443) (lf 5704933443)) (lf 3326221)) (node (node (lf 18143619751945) (lf 116558433779736) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505322647) (lf 1116998268757737530) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690001999) (lf 90170288537626) (lf 53332690001999) (lf 53332690001999)) (lf 3244351)) (node (node (lf 35736342732825) (lf 1116998268757737500) (lf 35736342732825) (lf 35736342732825)) (node (lf 13624713411) (lf 1116998269160849472) (lf 13624713411) (lf 13624713411)) (node (lf 6913024039) (lf 104465416306736) (lf 6913024039) (lf 6913024039)) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 954846692946640920) (lf 1597573) (lf 1597573)) (node (lf 864779649745617040) (lf 14362001436) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747289221) (lf 954875279644983372) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040041) (lf 8191291221909447508030) (lf 2040041) (lf 2040041))) (node (node (lf 253969) (lf 918839886160166976) (lf 253969) (lf 253969)) (node (lf 15637815433) (lf 7084369478396991160372) (lf 15637815433) (lf 15637815433)) (node (lf 990906280989769868) (lf 81372987424776) (lf 990906280989769868) (lf 990906280989769868)) (lf 206716307161192)) (node (node (lf 46732801155093) (lf 1035911484024258584) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369121227842879504) (lf 7896071254737473241142) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 117112149942421) (lf 87970862596116) (lf 117112149942421) (lf 117112149942421)) (lf 3244315)) (node (node (lf 85232590831888008332066826) (lf 918828887084204060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956091) (lf 1117010363385823290) (lf 69823350956091) (lf 69823350956091)) (node (lf 1004422578034032798) (lf 93469226123296) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375445))) (node (node (node (lf 1409392645) (lf 119852807454731) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 16643981340) (lf 11476983971) (lf 11476983971)) (node (lf 5436416009) (lf 117661971955796) (lf 5436416009) (lf 5436416009)) (lf 876621)) (node (node (lf 1433759) (lf 963880280480464968) (lf 1433759) (lf 1433759)) (node (lf 8633859947400709554314) (lf 7379562419573154644020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730831) (lf 7010555456314998652936) (lf 16040730831) (lf 16040730831)) (lf 1720444884026638398)) (node (node (lf 954846693886673028) (lf 810731504266543128) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12148170915) (lf 116560447045686) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568553951382) (lf 130851816718356) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162407)) (node (node (lf 1279039888305586188) (lf 1116991671687872540) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105565935550638) (lf 7527172407557188288576) (lf 105565935550638) (lf 105565935550638)) (node (lf 1153045214564843680) (lf 1343524) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3375457))) (node (node (node (lf 1237127) (lf 963869285364187188) (lf 1237127) (lf 1237127)) (node (lf 12148121765) (lf 864785690750566444) (lf 12148121765) (lf 12148121765)) (node (lf 58829979639883) (lf 9150566962934502342742) (lf 58829979639883) (lf 58829979639883)) (lf 131407344681134)) (node (node (lf 10805715085) (lf 1035945571368353878) (lf 10805715085) (lf 10805715085)) (node (lf 103915460059301) (lf 918833288486420532) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724066449) (lf 81373255860236) (lf 114912724066449) (lf 114912724066449)) (lf 3547567)) (node (node (lf 118209782161559) (lf 7822284261949826400280) (lf 118209782161559) (lf 118209782161559)) (node (lf 846776247694688404) (lf 128655075131446) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101305051) (lf 104463671476246) (lf 15101305051) (lf 15101305051)) (lf 3424565)) (node (node (lf 10671579287) (lf 123151745237020) (lf 10671579287) (lf 10671579287)) (node (lf 869299194305052832) (lf 8634040102376557953088) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15235326117) (lf 104465013653546) (lf 15235326117) (lf 15235326117)) (lf 3391859))) (node (node (node (lf 614411) (lf 12214255627) (lf 614411) (lf 614411)) (node (lf 1324114369164140578) (lf 9150503889449974857772) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1679437) (lf 14630764634) (lf 1679437) (lf 1679437)) (lf 8121147479)) (node (node (lf 12013707411) (lf 1117019160754192486) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 128654940913716) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 1146892) (lf 14430150867) (lf 14430150867)) (lf 3260687)) (node (node (lf 84122774184073) (lf 117657945423896) (lf 84122774184073) (lf 84122774184073)) (node (lf 1107986125593821334) (lf 109959619084346) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232909938767) (lf 93468823470106) (lf 52232909938767) (lf 52232909938767)) (lf 3375425)) (node (node (lf 53330676293661) (lf 13422362652) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 9150539933640156676168) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 111063425695806) (lf 131407143526567) (lf 131407143526567)) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 105562176487435) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 1053954470104891420) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953868503918762827780) (lf 963880279876485192) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1108016365720846502) (lf 127556503011396) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155085) (lf 105557411708939) (lf 1155085) (lf 1155085)) (node (lf 15503646887) (lf 117659287601196) (lf 15503646887) (lf 15503646887)) (node (lf 44535388872717) (lf 15033417824) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679)) (node (node (lf 12013756563) (lf 16644104312) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 900819985864540214) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 7674755338759085572108) (lf 14430134467) (lf 14430134467)) (lf 3162391)) (node (node (lf 87971199107220) (lf 9150566928849641881624) (lf 87971199107220) (lf 87971199107220)) (node (lf 1414164371814629418) (lf 1035940071326974010) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195735) (lf 104463939911706) (lf 123710025195735) (lf 123710025195735)) (lf 3547567))) (node (node (node (lf 1335435) (lf 10201653272) (lf 1335435) (lf 1335435)) (node (lf 1008911880453030032) (lf 119855223881756) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5839118409) (lf 8634085144969901506636) (lf 5839118409) (lf 5839118409)) (node (lf 7449960523) (lf 127556503011396) (lf 7449960523) (lf 7449960523))) (node (node (lf 1187979) (lf 981890280943468608) (lf 1187979) (lf 1187979)) (node (lf 127555161325704) (lf 8486322028001467220020) (lf 127555161325704) (lf 127555161325704)) (node (lf 663631) (lf 84671522357256) (lf 663631) (lf 663631)) (lf 17181909238)) (node (node (lf 83417800140907063963435012) (lf 8633850929201975492632) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460909) (lf 864791192469504054) (lf 12953460909) (lf 12953460909)) (node (lf 990909030104334484) (lf 91269397528596) (lf 990909030104334484) (lf 990909030104334484)) (lf 3440925)) (node (node (lf 119857371897994) (lf 94566456066076) (lf 119857371897994) (lf 119857371897994)) (node (lf 69823216705591) (lf 119855223881786) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212113) (lf 1310752) (lf 123710025212113) (lf 123710025212113)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 9060728860) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 8043591158634331406380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 981901275455766612) (lf 114912455598217) (lf 114912455598217)) (lf 61030076833839)) (node (node (lf 1140957193) (lf 13691314252) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 8265006135112823734324) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 122054918258696) (lf 53331750412361) (lf 53331750412361)) (lf 3162371)) (node (node (lf 1237015) (lf 8633895965198249279512) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275482) (lf 122055723565076) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195179)) (node (node (lf 6375612447) (lf 918834384642424860) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 8265060184905422045248) (lf 1581121) (lf 1581121)) (node (lf 1892579) (lf 93469628776486) (lf 1892579) (lf 1892579)) (lf 3539297))) (node (node (node (lf 1188989885118226436) (lf 1116991672695062580) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1351813) (lf 94566456180780) (lf 1351813) (lf 1351813)) (node (lf 120410282221763) (lf 126458199326806) (lf 120410282221763) (lf 120410282221763)) (lf 1666396739890462770)) (node (node (lf 14026940553) (lf 14630469643) (lf 14026940553) (lf 14026940553)) (node (lf 846773498580123812) (lf 954862085505450036) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 941365585509941392) (lf 7453178237092054122508) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293449)) (node (node (lf 7896026202252887867526) (lf 109961363914776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11437512784544503578646) (lf 918839882200645690) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 104463671476246) (lf 14832804045) (lf 14832804045)) (lf 3522871)) (node (node (lf 14966841503) (lf 918839882200645660) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620096835744) (lf 8634085138372831739968) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15168209060) (lf 122057199960106) (lf 15168209060) (lf 15168209060)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 774702707851493400) (lf 548883) (lf 548883)) (node (lf 106113677910169) (lf 981901273039798300) (lf 106113677910169) (lf 106113677910169)) (node (lf 14295802051) (lf 1008916276150272072) (lf 14295802051) (lf 14295802051)) (node (lf 1621361843598311496) (lf 130855843250256) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 112711552868493) (lf 1138746) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637733541) (lf 123156845821996) (lf 15637733541) (lf 15637733541)) (node (lf 121509793849541) (lf 15436071014) (lf 121509793849541) (lf 121509793849541)) (lf 16712130775)) (node (node (lf 15944596496403) (lf 1032203) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819226795) (lf 1035927976698921014) (lf 12819226795) (lf 12819226795)) (node (lf 8043744303020015894674) (lf 122055186694156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293463)) (node (node (lf 1269787) (lf 1008889887871205400) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 112158642372666) (lf 12953559221) (lf 12953559221)) (node (lf 123710025162911) (lf 127553684439066) (lf 123710025162911) (lf 123710025162911)) (lf 3293511))) (node (node (node (lf 1597603) (lf 100064618266652) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 1117015860944044060) (lf 6644080675) (lf 6644080675)) (node (lf 1468229559387799624) (lf 1035940072937799756) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 13355938164155175485482) (lf 130855843250256) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695889) (lf 1053947874981527616) (lf 1695889) (lf 1695889)) (node (lf 90067113590792198824411146) (lf 918833285130829876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 6125057697579801018376) (lf 6375989323) (lf 6375989323)) (lf 2105533)) (node (node (lf 117108257235091) (lf 810731499703140376) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 7822338321638029361206) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 96766955749396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211553)) (node (node (lf 18143888236557) (lf 900818886352863260) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672799) (lf 1053968763756265530) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345490593) (lf 104464342564896) (lf 141302345490593) (lf 141302345490593)) (lf 3440987))) (node (node (node (lf 10000375941) (lf 11543863340) (lf 10000375941) (lf 10000375941)) (node (lf 1315079680977813508) (lf 7084369473998944649260) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1044949476249731208) (lf 126458065109076) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 13503516619794991923246)) (node (node (lf 2214731785) (lf 14228185172) (lf 2214731785) (lf 2214731785)) (node (lf 3020251173) (lf 8043681235024925491252) (lf 3020251173) (lf 3020251173)) (node (lf 12396576851988690042896) (lf 104462731952136) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260675)) (node (node (lf 10256777031044749778962) (lf 954846689523875864) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1387137825643986964) (lf 9150566945342316298294) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 84672461881366) (lf 122610245066907) (lf 122610245066907)) (lf 3178801)) (node (node (lf 4228112407) (lf 1116992771199516700) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 9150503900445091135552) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772475619) (lf 1359910) (lf 15772475619) (lf 15772475619)) (lf 3342697))) (node (node (node (lf 10268844169) (lf 100064618299446) (lf 10268844169) (lf 10268844169)) (node (lf 12148056197) (lf 105564659515436) (lf 12148056197) (lf 12148056197)) (node (lf 129206509461699) (lf 14362329174) (lf 129206509461699) (lf 129206509461699)) (lf 1859795)) (node (node (lf 1204243) (lf 15033491552) (lf 1204243) (lf 1204243)) (node (lf 846773498580074636) (lf 8265123228703135580212) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 87970325725196) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 18143619768341) (lf 918817895323631640) (lf 18143619768341) (lf 18143619768341)) (node (lf 100617327796375) (lf 1035933474257109050) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034767) (lf 87971265249306) (lf 53332690034767) (lf 53332690034767)) (lf 3473723)) (node (node (lf 53328528793629) (lf 1035933474257109020) (lf 53328528793629) (lf 53328528793629)) (node (lf 614467) (lf 128655746220096) (lf 614467) (lf 614467)) (node (lf 61029942616103) (lf 122057602613296) (lf 61029942616103) (lf 61029942616103)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 83571943882776) (lf 1138821) (lf 1138821)) (node (lf 123705863905425) (lf 116556688949276) (lf 123705863905425) (lf 123705863905425)) (node (lf 14295834821) (lf 13422805064) (lf 14295834821) (lf 14295834821)) (node (lf 16712016103) (lf 130857453863016) (lf 16712016103) (lf 16712016103))) (node (node (lf 7527046280383705464964) (lf 9060728890) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879620745) (lf 136350985551916) (lf 11879620745) (lf 11879620745)) (node (lf 121509793800333) (lf 16644030584) (lf 121509793800333) (lf 121509793800333)) (lf 16577650871)) (node (node (lf 46732801122323) (lf 900803493189877784) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 7379562420672666271798) (lf 16040583343) (lf 16040583343)) (node (lf 186922681647124) (lf 84672327663636) (lf 186922681647124) (lf 186922681647124)) (lf 3490073)) (node (node (lf 50031738724379) (lf 136349643374616) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 116556688949306) (lf 1564735) (lf 1564735)) (node (lf 1008928926708973726) (lf 91270202834976) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3178833))) (node (node (node (lf 1409359877) (lf 116557292929052) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 126452293746716) (lf 11476967587) (lf 11476967587)) (node (lf 7047028805) (lf 13691240524) (lf 7047028805) (lf 7047028805)) (lf 130857656139946)) (node (node (lf 1302663) (lf 1116998270033264704) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 1008905279020417076) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 6494019600652427411464) (lf 7449862223) (lf 7449862223)) (lf 1720444884563640414)) (node (node (lf 117110136316053) (lf 8264952076524132401176) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187603) (lf 7896161326730020814902) (lf 3557187603) (lf 3557187603)) (node (lf 1108007568553951382) (lf 1212436) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195173)) (node (node (lf 1279039888305635348) (lf 1008905279020367900) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115691372719) (lf 16643981370) (lf 106115691372719) (lf 106115691372719)) (node (lf 1013431976714698912) (lf 93469494558756) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277151))) (node (node (node (lf 13221666949) (lf 900818890580885556) (lf 13221666949) (lf 13221666949)) (node (lf 1351843) (lf 8633895976193365557292) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 14228111444) (lf 1663051) (lf 1663051)) (lf 131407344877774)) (node (node (lf 5436088337) (lf 116556688949259) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 8486421107193269551156) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 114358336749576) (lf 123709085573325) (lf 123709085573325)) (lf 3350935)) (node (node (lf 100615582834835) (lf 83571339903000) (lf 100615582834835) (lf 100615582834835)) (node (lf 103366241173668) (lf 8634112154473037873206) (lf 103366241173668) (lf 103366241173668)) (node (lf 999920078253801626) (lf 91269531746326) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309873)) (node (node (lf 10805829783) (lf 116553870163996) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744817) (lf 116561118134336) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772442787) (lf 104464745218086) (lf 15772442787) (lf 15772442787)) (lf 3285391))) (node (node (node (lf 106507) (lf 963870384875814966) (lf 106507) (lf 106507)) (node (lf 56628540203047) (lf 8265060173910305767468) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634004080183119200394) (lf 126458467762266) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023543)) (node (node (lf 5570224147) (lf 15435874315) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 123157382692916) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 93467883945996) (lf 6107619411) (lf 6107619411)) (lf 3162383)) (node (node (lf 1261025489527685140) (lf 954846692342661144) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 855784546461073558) (lf 105561572507706) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 69825498701911) (lf 90170288537626) (lf 69825498701911) (lf 69825498701911)) (lf 3277119)) (node (node (lf 53328528777241) (lf 105561572507676) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161584323) (lf 112163608428616) (lf 14161584323) (lf 14161584323)) (node (lf 7449927719) (lf 107763951239216) (lf 7449927719) (lf 7449927719)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 954846693215076376) (lf 1204359) (lf 1204359)) (node (lf 1008894837821472912) (lf 1117010363385823260) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13758931077) (lf 117661435084876) (lf 13758931077) (lf 13758931077)) (node (lf 1908937) (lf 8560226103384309628990) (lf 1908937) (lf 1908937))) (node (node (lf 385041) (lf 954868683179196480) (lf 385041) (lf 385041)) (node (lf 96768164659336) (lf 7527091336166825705524) (lf 96768164659336) (lf 96768164659336)) (node (lf 990904631520952460) (lf 5682272789415183171592) (lf 990904631520952460) (lf 990904631520952460)) (lf 206716307161192)) (node (node (lf 29139004465157) (lf 1053925882802176024) (lf 29139004465157) (lf 29139004465157)) (node (lf 1369129474381430800) (lf 8265006136212335362102) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510330671253) (lf 7010483405318030360596) (lf 121510330671253) (lf 121510330671253)) (lf 3277083)) (node (node (lf 85232590957989897410068490) (lf 963864884028997660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 117656200593466) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 93469226123296) (lf 1843297) (lf 1843297)) (lf 3391829))) (node (node (node (lf 2483134469) (lf 1105948) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 1032220) (lf 12013854883) (lf 12013854883)) (node (lf 7047028745) (lf 8265123246295321624660) (lf 7047028745) (lf 7047028745)) (lf 876589)) (node (node (lf 1695903) (lf 13422878792) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438154) (lf 7527136372163099492404) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14966972619) (lf 96766150443016) (lf 14966972619) (lf 14966972619)) (lf 17249018081)) (node (node (lf 954862087250813074) (lf 819738698957897752) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12148170899) (lf 9150539923744552026166) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 104463537258516) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 1302559) (lf 98964502642716) (lf 1302559) (lf 1302559)) (node (lf 105565935550622) (lf 109964048269376) (lf 105565935550622) (lf 105565935550622)) (node (lf 1153045214430625952) (lf 104464611000356) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3408225))) (node (node (node (lf 1368199) (lf 981883684142137396) (lf 1368199) (lf 1368199)) (node (lf 11611185285) (lf 918828887084318764) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 123159664394326) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407076245678)) (node (node (lf 11879456909) (lf 14362402902) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 8043735278220454035508) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 7010429357724455305228) (lf 123709085556881) (lf 123709085556881)) (lf 3383707)) (node (node (lf 118209782145171) (lf 7896071238244798824472) (lf 118209782145171) (lf 118209782145171)) (node (lf 103366241058964) (lf 136351656640566) (lf 103366241058964) (lf 103366241058964)) (node (lf 14832853205) (lf 111060741341206) (lf 14832853205) (lf 14832853205)) (lf 3506485)) (node (node (lf 12819095707) (lf 475164) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231151792) (lf 117660629778496) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15637979301) (lf 1392682) (lf 15637979301) (lf 15637979301)) (lf 3506547))) (node (node (node (lf 1155211) (lf 1116992772206690358) (lf 1155211) (lf 1155211)) (node (lf 11745419427) (lf 8634031084182186917932) (lf 11745419427) (lf 11745419427)) (node (lf 5436448843) (lf 1117012562812010586) (lf 5436448843) (lf 5436448843)) (lf 8121147447)) (node (node (lf 14161191059) (lf 126452897923174) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 122055186694156) (lf 14698586323) (lf 14698586323)) (lf 3293455)) (node (node (lf 88520954929289) (lf 963853891597418520) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107989974220062870) (lf 954875276826345530) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825364451415) (lf 96767358402586) (lf 69825364451415) (lf 69825364451415)) (lf 3408193)) (node (node (lf 35736342700049) (lf 109959619084316) (lf 35736342700049) (lf 35736342700049)) (node (lf 1017928978064244931) (lf 954873080621727816) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 135805726941351) (lf 1556542) (lf 135805726941351) (lf 135805726941351)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p25483 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c15e42bf81060afa724c0831c910b0604182c082c701740b1416980ba05a20b5c05d02d501d602d8074812b01fc04a409380fe024a04cc07f0131059e02e816682cb01740b241a5810206920d1c081034506a604081a89c6b017c71a417b83ae01740bd8eee9e0701e407981ad03351de62ea80308ea30e4c17347478ea21d1a2bec0cb04560b4473a8278856701e415943b58afa3c540aa85810e1e1de41da457d8afe15f478183b48567067c38f82b29b9716642cd874b8a0a156238fc74b0e3d1de63dc877887cb1ab435883de87bb0f9435783dc9abf372c1b18d5e8f2b1dec3ca4f67897a12723a1c07701960b4401f80888da3004c36887429ecb03c40b7814c9e8703ec0184f179e2e0aca729c04d1ca51bf67a18bb0814b1bf40524f6381da12ec061473d8e7a02327b0c9c10746274a7afc32501853d763c586e09dfb08742dc4ee385f63b8a3c6c083060a030a23cc08508f11bee0528efd029d1bde05286f70df61fc43f086e10f1a0194003842a88f7021423d4f5b97122e3c3228b869eb312ec2ce4f57806a02327aac4a507de3d4e21e842c8f2f1e5c2674f5186221972380c70101493d3e0b9814e9e9b1bdc0524f4b858a0c72772cee504f53c0e7a580a48fbb1fd43ee86669ddb05cc06782f51e061ee43a18279001a00147764f038dce1c3c7814f4b8dfa1dde3eb87769e931c2c38e46f98026029437c86ca8e9b1ee43a64f4783c60de23c8c77b0f211cf639e80a48e37029438d819a8b67029426985b30ded3d1679983d09e872d641d38c8e9e83031c04480651e7f1b9437742af870a0aba79ec30907813cee03d82ae9e730e741e5476b8fea1daa3a5c7d70e953cde3a687b90de53cd610c85be9e671f9c3c046d38da61e6a368c7b90da13cc62798eda8db71b6c3d14f2f89da168a796c6790d3d3cae3fd87ad8fea1eb23f3c7e90fcd1bfe37f80a48f531ea43e287fe8f3f1fd43cf4f2986660d32793cec106953c9634185770d753c8e199834a9e43077c1e24f1f86720e9c1c447f78ff21fdc7624f1d897a030a78dc4c30b311b5e06d86d69e270ccc7894f1985623c5e05286f90e8d1d063f087408dcb1f843724f15814a3bf40aa4f13869609041c447698ff21da2788cec10d3d39be0248e6e9d873b0c34f4f0f81aa1d3a376c7f30dd93c363f987469df301fc07080928e7b1bdc3f886ea8daf01fc02380928da7029436b87008d931cf43a186c90da61b843c78ef89e171bec0524ef99df2019a784c7e10f193c1e3a187b90f1d3c163ab831c8e9f029437b86c90e9e0c72781c06300060532780c08906361bb43a8c7f30ea13bfe04284b901853bee77d80a48e171f843854efd8e161f8437d4efb8dfa1c340a647578da61d5a77cc00708591c1e3f887069dbf018c0528edf0dc13bde3eb871e9deb07240a64ef386260df2778c7f10e791e2e3f8878a8e371c6c37cc7f30df10f560ec830907aa0f02396c72d040d3bbe07c81629ddb05340318eeb8e0e1fc43704ee98e5e1c0e3f987029dcf1b4c3a147d18fea1f42772c743014a1b4c37f41a78102069a771c23104f13b8618d80a50e9e3b7e3f886f69dbb390c34e4e4784ca39fa0d5c08103550efe33c8e46877b0efc05e83bc9d5710443b3c5670a411b7636e876684833aac3b4423f847e090433a4edb8a2e3b663d186a10db71b6c3f64ed79d661b7e36f87f69dab01bc0c54ed383ee168a768c3890cca151a767c15d06f93b3633d860b0d393b2e0cb81b69d931e8c19986db0ebe0d32763c10d03093b1633c86ba9d373a6c3b44ec3869a3b063f2875b8fea1d6a75fc7e50d411b663f386d90f020f2a36fc6df0fc61a8275ec10d06993a8e3488ea29d7719941a64eb98cf21a8275bc7a10a2d3ad627985469d671a1435d4eb184020f323b1c7f90ec53abe0fe83cc8ebb1d741e686d90f013ab63fb8eab8ff21d62754c33106993a9e03984529d4b05241b34ea38d821a9a750c7270f431fa43d047ab8f561fe439147178db61c5a74fc79d1d3b1fe43d54e9b8ff21f8a74cc6d90eca0d9a3d3c7f90f4d3a5e3938e958fd21d72749c68b029214ba748c30f05753a3e18682bc9d1b159c20d84989d17158423584989d131684276c7e70fd21f02271c4e3015e13b2743c68507460d92742c4f10a293a0e00c802d08453a0611b82dd057539fe1c783569cfb05ec73dc0f9027539e621d8cd69cef1afc3554e75863a1cf43f8874e9ce70e443594e71815e02fc10f4e6f80b6038c0c080748e1b1f5c386423b847208ec33a4e6d81c6075c0bf821c9cd7130c0614e698aca1272733c6690cde14da732c6c10d55398e34686a89cc3038c0eb817f043d397e07c813c9cbb15942504227815202dc1114221844e02ac1104e5b897613aa72cc3d91caf03a419645b38fe21e5a2d8c30b0cbd14ee29d866b0a6916ae2d985b10d65169e2d585a70d65394613285e88b2f02141fa8e508b2b165c05f85949cab076c2d684bb0b31394e02d80e7088e01d2728c48b097211d2727c5070a1219cc726c3571c9709bc12d80309c9308f415d44e18aca1aca26cc4d909c2030a723c69f1c8b1ae4721c7e31c831fe43fb4e3f8cfa1a820d2c109034938f633f86a09c77140428180309c7338e431f826515f938e61308265149138de19c8399070d38d611e830d051138ce2b684f70a89) (q (ReplayFast.packedGroup 6 0x178a40fc4f30a2d204e04280810abe41b2406c80d1072204c091881e9073046c08c885a901b2034416811d10711a2e3458ea4a0e7145c838c34d20df1d843d242eb80fe020c175506d89fe156274cc07f01060bb268fc1971b01213e0428083109e3d944824cd5895a3352676c905109f18fc4274ce584ba0bb266fcce519be347c0d88cec9ae33a643fe4ce599ca35c2834d06906cd41ae33f83670d4241a636e87ee911f02c405983c5111d419e275849ca0cb15c42a3488f911e020c0408d831bbe0e146ff502587224092831c6b107cd346667e81af1b4d339668c81b319c9337e0d681af19bd41860d88ceea0bf360467d81b11a65417669b8d83036233f282dc053012d41660ae905789fa14e282ac243048a19d2829c7ad0f7e168a37fc07b05e61bfa274c59b015613a2828c0ed09d1413e25883ef0bee10c2826c0f50df5412e099835ea093037c16d8096a08f077c0d150458d021ae2821c0e92083076c06144419c0a110470542d7860a0b5c7d2c2370575012e02580748fef1fdc3f14f2b80ba14ea686cfc11c7910ae7d2842a9a133cac2a340138f2a004a683cd091a1a12c46834f3785923cda684c4a51a113cde0448f371e7540fe35f86b2a07b072407a819aa0773cfc044503981060c3c06150378d2a19d232ec0af015a19723a3c2f306361d1c79d503585e608b416382b0a06712d42f6842ca0631a44353502f9d2a1e0276bc3a71dad40b626185b0a05713c428b502789e2409a814c5a30f861ffa813cf250a2e1e843fe5025864e0f9a811c25d06ad408609b8358a03f158c359501d8ac6148280dc5050aa9051607d81a2827f051400c813ea033104c2f050178802145280ac66f0bc1404e27f8520a0230c44740500f80a61244806c3f50845402e33485e2a01319c42f350078ae2168a802c55f09fe148a7cdc46b1f35400e278879f0a29400627f85269fff0e741c54ffd84d60d727f5c5610cf2172423585531fd618d27fdc6970a793fe634b837a9fef105c7fac4fd0a493fce2bb85a29fe3105c2944fef871e3fb6132835e9fd7190c2b586b69fd30cc41d183669fcf19bc2f185e100b20fdc2114fe589fa148a7f1c38f0d653f8619d835a9fbf106c2f34fdd8eda3a547944fdb8d2e05741bd4fd98b9218d27ebc56108d6154a7eac79f0aee1efc2d04fd38d2e057429b4fd18b9a00c27e7c5710a91115603984549d6f3adc3d74fcd861e0f027e5c7bf0f821e7c3f385170cc21a827e3cfc706993f262e685cb00613f1e33186a09f8b07a42dc4fc38cfa1a847e0cf3307993efe09181ba9f7b09941ab4fbb8ed21c8a7dcc5c90bc53ede199838c9f6b0c9c1ef4fb380f201dc7d8c1fd03713ebe3b68fad8fce1a82790c4f30a953b9e1878f2080131e3c7848ee71e16002413d4fab80fe03740614fa98ac215627aec05301293bd60758ef499ab0fbc21f8cc1885a3d740334cbd99aa32f41818cc08dd71c1c3754fa78b9e18d266ac2f905ee33527d2cf5d00c93e8e02380949f43164428285528a9f077408081a2834b153c0d245bd8bda193a2dbc5bd0d5a16da7b7c0891ede081a7cfc10703453e767328e7704453e6e282855d0b0e154a7ccc0fb03aa068a7cbc1a3034e04242a947798bae1de27cac0bd04393e4e17186b29f230c241964f1780f60bf41c28f169bfb092c39d870e9abf357c6fe43db87b60f643594f8186c63e027c7c4fd0a413e36044864101153e2e33486a49f130cec1ab4d09895634227c3c1e502c53e16185832c8e5b1c1c3964f838b9217827c0c7d90e1e3b9c7714f7f818e3df601a80629ef70e140e5819a9cd7079c73547f5845a0ac43fa824c9ef304f40a280fd06ad3dde32f865d1eeb173c31d4f7389fa3aaa7b8c0f902d53dbe376872e9edb09ec008842c9ed7130c7834f6986ea0db433a45ef85ea17bc3274e6b862e39aa7b2c5c90c753d5e19983869ea7159c2914f4f815a02ac1e04f4d83d206123cbc7870f2d3d060a78f4903393c1e18b865e9e030fac2164ef58b5a088a776c6e500c53bae1fc83f70ce91fe60318eeb1de91fd639c87488fe71f0c2d047df85ea032c01f82d10fbd0dfe1bf81648fe305cc77a437f8d2e0de21bbc3770cda0dfa3f4c2c508fa025a3f0cf0708590ed60e983b48fbf01dc780473d80ee1cf2157c07b055d1f6e03b8f408fb3070c7b247d783863d3a3e9c1c31dd91f3e2538f528f8b01dc7ab419b80f2066a046c07701190ac603d82b0833b01e40ce419f80f2067a044c0770111118603e846088bf01f422f408b80ee022a3b2c7e90ec91c563f487148e4b1fd439246cd8fc21b3239cc7e10e711c163f087048f0f1fc47a646c78fe21b1a3c2c7870f091dce3c387728ec31e1c3b0472b8f0e1caa38cc7870e311f0e3e287c28f631f143d847a38f8a1e8a394c7c50e511f363ec87d28f931f643e446d58ff21b523bdc77b0f9d1eee3bd87ba8f371dec3cd47b98f721f3239dc7b90e751ede3eb87b68e671f5c39946cb8fe61b2a3c4c7f30f111cde3f987368ccf1f7c33346d58fb6199a009c6d500251b3e36780128d9b1b3400946cb8d96004a363c6c700253bd607a8ef49e0707047814eef8d1e1a9a747c0831d1d3a460418e909d03020c7404475810a11d204dc07f0135025e03f809688ef021423b428980be0a22161c08305850aee04182ba857b) (ReplayFast.packedGroup 6 0x19662ea84690c69195e32b80c10cb116ce17b80d90b650b6e16d914180a6024a89fc04d089201d289dc21f21720872899d1250d3d436e2fb90da8e731bbc39c824ca1c7159c2934dcd89e6145236fc6df0d6d358639f82788e9b15440d546fb8386035437d46ff9e761d3437f47d98a1e19d2213c1b3035a33a2139c05d0a7602ec05b90050b3108d605b80a9043900de11a805b006e09cc0b88cc484e701746b1403780b6331401b80c7087210cc05d80a92266139c67e84951c0900de11a803700c644cc650827300ba358c02d8235021a10cc02e818921c616b47958e110a5a2082139c6e10e0e1b8c11a8037021a10cc02f805d00b6060c40184271b4e358c6e7913b0fb2070c0788e09095a0fbc139442780b608d4086805d0306200c37087070dc610f401b805f1b4a35846e687d9038603c40a78425084e09ce13986ca8f0f0744296814e84e709cc3c3513d8dc6018a89dc023002a44e62458597200a108a89bc56109393bb67768730811706cc064808aa26b1a5c1c0511f9e5623820d8c03d036204a288ec0b7003e068a886c5e1216f19bc293507f86c61f4a3ddc2d101191c462c287bb0e211b4e36984d085570aac71b504d8db61a8a11ad133046a10cc02d8d37198a41fc650c4391c09202625981d10a5a2024445c0d105ea1e1c37d86e10006018a11ad10d223e08d402f805b087238142ef829e8b5719bc2f342359a6e08d42d591330d5e15ac21980bb017202dc054888b09d616e41ed8e59043a0b64171816d1f32017c02e84b31ac6373c67e8ddf1b0607442968077018e4132445c6af0ad63cac21980bb017202a402e805b003e0054650852d09d616e472c883b0726050c85b8f99111623640cb8ca48b5708d402d8cc5226610cc05d80a909d644cc2b58f2b00ba016c6b1852d0b56062c88e8820a2674434887c43d1c15441621e843f1c5943de00f8015072604ea11ad10d087a382c88684391c0a443c11a85ad1c2108d6882823500ba016c20d818b21ed416634b9058a26302e405b83baa25f0aa471b47f9806a1fe2896c7f71e5944162199104a2570b443a751298cfe3c44754504d85f64132893c01f002a050a65bc2cd196d41fe01180150926147c2114d49a0fe3ca26a3c7e50eb63aa2670c7e5104b1e7c28d4235846a10fc6a4823508662094871843d1a8920962198235087210f46708d471a8a017402d85ad1a2a34840c281730c2a2092882c0bb0152139a670cd4720ea161c6a2805b00ba008c00a85ad1a8234546908185084605cc24a910519c2346c0d7880a846b016c64d4233846a08cc36a51258daa1f8a891c05b00ba3d32890c5c70bc5446e33786690a7118163ad83508c0318143348600a21f443c21980bb0152446a88fc43f1c2544766b181731b4d446e2758e0aa2331a8c88bc6db1d0944560b98d149f27125c7c94f5389fa3d4a889c6790d6d44462358634a21f10f4886c05b1989437e11590dea2170e74762510987de117a883c1c92099441605b801f0355421684286a29a2702dc054816d044a344a881c621117d44063ae8f28998300440028cc09a27017402d8d12a1431a4485050f9817602dc02e859b21f2166287fc05d20ad43ee87d8e10a1fb188435450fb817602dc02e859b0b321a3c87cc5050a71344e68990f91936017402d816f194143e602e8d1300b632a287bc01f002a04f2689d0f702e605d468950f79a3a05c46a850f5816e02a410f47f38d761fcc3ff50f3817202dc02f805d06ee1a4485083c0a1e30e8c75983cb21df1e1440048598eb60d32415c82b10b12096412881b085220823edc03b08721f6a876c26b21d740241ab50e980be017419d837ca1cf017c872c5c70c05438e05d80a909d5438608e902aa1bf0bd477246c98d9209ea86ec22b21b70c0413d4f37808e036c03a47218922066e1fa8474801b0e1416487210336000c0068f368e431c8477b874d0de20abc00280889e6f0bcc79b50d9839203d40aa50d787fa19d286ac56108c63e827a0c1c901ea06b40b78f40a1a73f0435150d18c7a2cca867cc2d219b19045484a939862190454950cb8c7a30b2864c0eb0b71431e31e8c18a18b18f450450c1a1821dc242cc80b103a048c408482b90b220ac08e883690b3046c08c8858a18701740b28025018543063d885468f571eac0dc50bf8cf61a7285ec4fd21771a5c33a50b98d8639ca839c6610cc641ca85bc4ff0b5a15547cc9004a073076481c50118b923d948088634a16b11ac24f50938b8e424a806c5e30bc2016480650b38d2e14ca858c33f02620d72857c0311c76148c097821ca15b15c42a250ab8812106401850a980e60622853c3a307994296029809a9eeb02140418f74a1471a34850c6c10d49427e84f884e99cb01fc0418ce4a13f01fc0418327213b0974174509b84ba0d7a84cc41708a1425e08d902aa127184c2f04cf785a233da24dd093093542561f786f8a12702d405384eaa0cf02d4053808500fe419a848c219030d423e10c83e6a11b01cc0c5508b810a020c7b246678cce1e8c28a50898c861ae268bcd1d1a2e06bc66e5087832e360a842c7e50eb63ca2841c34d0ec21fbc71e5081869a41fe3b087ef0d4141f67e585a285d70e44175507b84c20ba283cc33102320d3283bc6930a7141d62b18fe4a0db0e9c1df4ea58fca1d6c79148398c12))) (q (ReplayFast.packedGroup 6 0x2c6a939c3a3073a2c4a938cb41172e38dc5ed526f82c23fea936c0fd01fe19d2935c1db0b3549a67528f2ca4cf040c29c526580ba02dc931c3c106ed31a633d8c68a4c309841764f878a723e1c299525f8cf219f46374b618cf219fc5b0525d8d7e40c292dc249053d4966152804b0541495e90d869ca4ab1b0c7f152538292358a928c3a307951ae687786b8a49f02bc2ce44df89be135c06145d383d23cba2e8c6930cea17442e9524d8816149a3d4c7a90a5d1fde33c87f69f5b3c947d687fca4971a5414392498ba2180a767c6971d9d491e03984508dff0bcc37f524581b20be43a74ebf8cfe3afa918d2310eb1490e05287b70b09342634184f70afe342435d5241866204741a65029a0521aea91fc5710aee316a4bcc5710aee25e2817ceb10e2740bc1a644dd8eb61c4a26ac4d509b948f6086851aa0e30474838523b815e166a722ce450d41139605f84e4a47304140b35237806e22fa844ce41211148d613285e4a467141c33a52319d3a151a7eacfd51d093a4e27b856d1d2548be85585e0a39304748e44b31897e11da52bc6950c05294e52986410c7a295a529cb310c7e294a916cef70d9d3a2674486a0a26b057489a51f7803600bc21150378b8e40da832c4f320c929de53b91f6a457099c2f45229881a179a913cc510c7e2a02912c413241d488e0bd8534a44312fc2cd521f806e206a90ec05b0315486e33c867f0cf62d6a90cc5cd04ae179a90bc6150d3148561bb8698a35f46bc24f5213860a0af2908c2670bc9483e30f85e0a41b0fd423b520b8cf24202904cc950c7e2a62549ca930c7a18fc53d4ebb9d76151a63ccc790c7e2a2a54acc930c7e2a5a53eca7d1529481e14c85e6a40b18fc52c4ebd89de199475e52038afe444a8c6c5c7231929de31f863d14ed48060869080a3ff105c8494ebd9d7a149a30bc6170d49428e30b90a29cc7185c73151fd8d3628e48e38c92a3f71b5c22750138abe404a8c5c4fd231547e60fe85a2924f295c83c8926a3ef309c3208a8ca3eb04640fa91bea3e715fc2b88c60a3e308048f451ef80ea0a9a8f6c4c90b4147ae08691b2a30307f48c051e99e5e1a828f3c10d1d5147962e682570bc5181635082490c0930be33c867b185d478e3498674a3c307f485346d98db21a7a8efce891e59291e31f8a46a3bb191434086b69d7f0cc43ee8ebea3b704748ca51d983fa46fa8ebc11b12791ee6838851a8f1f1ee43c751d58aee1ada8e9c3310d121b527e8c5e90bc6107c7e851d18d2a0df28e7c5052165470634a91c0a39b03c437d4f279e4e38f28c9d193069d472e04381bca39341c487047198f4a1c640bb50d7843216e2619c33106950fee1fd90d694fb18f431f8a7c952b2a543208c32a38f048c8ca51c586320b9a8e1c4b90b6947061438602a32b41cc8ca51bf8746463a8dec12320e646ca8ddc18f203546e613082e69e4f0cc479351b78ace122c25c85210a0213fc23d51b5815e11ea8bbc39122ed46ce30286a0a30b46141df51b18c0a1a728d7c47b0972128248fc1fd123d13b62d184ed0d393d0e04285210a460fd47a1476d8eda3eb633c8fac9f333e642dc51ad83fa46ae1cc8d0c918700dc46151a987463432486c90d11de15dc46f51a783be0f028d2c331069d137626e80c2a347141c0184f459e8a1a828d0c15d0a75467e34283a30d710ff61fe847aa267170c33d9132a33b09047ab519b873a3cb474d8f569d833ca47608f2ca3330ff41fa85e0a32f19bc33485329d5b3ab435c51958d4245663f2875b0f3e45628c9c6650a2d03ae07584eaa3233c9c351518f8eba3aa28c6c6150bc145961939164a3171a3c29951898c8a30428c3c645189d248e091811d124546163228afa8c0b18143f24e798a1219d266dce7919b5460e2b8912ca3030f44799869ea2eb13c48ba4441888233123dece9d0f793cc608d8f309db713c476d5105a20a062a8bfc0bd044945f67db82411e451fde3fb86a0a2f7170c322862ea2f30e745cd5177864e0bba8bac1231db545ce30a85e29db719f476d4d479a8e38f28b8c41f1a7309b42f34d339a6634f435a8d38a2df28f40918c54a2db17c476e516b84c2179a42bc03710ad45a613085e8a2cf09842f1516584c20bba8b1c1fd036d458611e830d0585457e0fe8bf0a2bb0ca417743e383d20e5c1f1515b95f6191458051599d76145a006c2f700193b5e3428ed69edf03247b74f1783963c5a396c0cf0e590c7e06c831e89d312ec27445bd896a16f20d8c0f303611eee01f87baa16b158485a42af85fa0aba3a6c1e10e990b6e06f82da84e741d4139408b807a022a810c38f2041455e1d18eb2a2ab038404a4ef583b63bd23e2c0c70f8933961c98ce4a2a71afc77741a583c20692724c30d1c9111e623c847709fe0fd429346c98bee1b228a8c07900f63eda8a7c4c30622030a37bc6db1c7d10ae3108e6480031bdc000800b085545361a586650a29452e06886c8a29319cc1be510582d23dc40c64cc181c20262364ccc10d91418602a8142884f109c8308d729923158c29146878d0e19f43418c909cf3441473c4cdba20a336a3f8c0350fe1451e11582ff04f13e8e06d8fa2a28b012407c817d0279450e27f8554a07707840a245d38ba600c276ec6791dba1ada747c23d1d1d1fc6063903b00c51cb60e481730e5a1fc2876c39321d9) (q (ReplayFast.packedGroup 6 0x21a42b588ef00ba15dc29d885c830b20640b688ef00ca19dc33480bb016e1a843f287e30fda1d6c3b587ad1c821f0c418852b030a0d8434a859b0fa6214c40388ab117247743fb86df115e190c181864d0c6e18d415484571c66229c235889d0b42168c26581c5014a1ccc3bb820507623ca40d68fb68fa70d8433b86a10fde1e1402f805d00b621c41e683cb03d20c643e9487180be01741cb8376830b19dc35087e31c8221c40c2886922ae21420c2c87111de19dc35087ed0f8647e440c8065030920be13b85f8830b017402d8227105e0614198920090e32064032867700ba016c4298871110b0cc41138ec7210120c6032883111b621c445c87f7074e221246dc83111de19dc35087ed0f861f8c72091f9105e455c4234831817602dc34b92f70b36236a40cc8ef00ca19dc05d80b70152017c02d822523e2206401b883122961a5c452859b1959452e41888ef23e2019440c87f7015202dc112805f1b361a4c6d38201115645b46e74d9b914a0e8c43b4831a3e202dc40c80650152089433b88ef0d421fb43e18ed3006e02ec05b852b0b36017c02d8831195b1fdc36f83030402366c6568f45096a45b48a5481991de019433b88190d421fb43e191f910154bde34b88e28fc312d411587e0a3e301944778677117247c4414490d88ae18d2032c0bb00ca02dc2cd890d1c21236e02f8dd922da236c34a88770fee017c02e92f71bb14bee3b592f8a3cf048c75448bd917a479c29248bd806e105c45e52f986660e22486c065121945b62fb916ca5ef0d8c6b248f3898a113235bc6770d761adc1b185f710fe1a5447d48d991de23cc2bb857111b141164148577104122fe45e857711892246488857711c1207643b85771105174e3b5838680cb019401b88bf017602dc7958599082e404a032c68f0cee23bc02e805b003e0054795856b00ca219c40e85d31021207633b805d00b6007c00a881c80cb23bc448904500c920768f481e902860612032cf2b0ad614ac1e3867700ba016c00f801525ee062c0a0881d23d200dc69b8cc51ac6048c03252f79e5615ac33b81e923d14bd60a18188a08b23bc4488f2b0ad619dc02e805b003e00540b685d382821a842e98ca291231a3c46991270d1e1a5c34988fb108a048c4484065819e070c10287310dca1c2c0328003029d34a6091851a912321fc48880b9016e017c44883c51e520e9c3ac8d291c8217dc82252f38ad63caa978c69721d14bbe2b5912ca5db017c02e86710cd20df2975c3330da94ba62fb8cb4a5cf157c35952e5812a0bba971d05505851b4611586d1228d45961c89164863f0be418f52e182de4b823ddc0cb0f753ba62ae8ee88d4f1afc35347e18bee1f8486d52e183864a5a883c079220d43862b185bea0e343841999070a5bf015c741813ca5bb07d475052db84c2448296cc1191e514b5e0248074a0470e4c81152d58bc2479485552d382463ca2968c3930d654b3e02b8422a59b3b2c74bce971e513f067e0869ea5970ccc964c11921013a86279811b0a2e3a8476547138e264a3a925c07302ba0622908c34306821a5487385c7249642ac9088de8a58f324c31e8c3482e334dc66281711ac50c8e17782ed06460b0a962c5711d65181e31b8e490c0d1f7e6f68dbd19fa1f7c6e752c380fe021424f52c1810202142ac52bf82be14e295ec15f06f94a166f49284a577055c1be52b982ba3f4c3398ff8a56f19ac336810aa56b106c2f051c18b8e470204bc0db012d4ace2e5840f0bc10036065800ca563173412b82810682091a957c6710cd20dea956c5cd04ae4aae14082468bff17fc33a52a98ad616e2011c0150046108a49fc39d127d4a460f383c0a467173412c85e2a2ff02b48bf51f380ae050262ed1f318ba31d25fad29117e931a634b92328d0f1a1c6344ead873a3ab47914ee98b0e406a094cee9025129ae31e8a6aa22b103c28085269cf318f452f4db7858e3d5a67bc6931cf133c60429114859b33c46ed8cf9059a36e2678ccf1058e33da678ccf1059236da526c3a3073a2932953c39d07114a966f490baa54712ec2cd52a187322aaa85dc5052175372e6e58556a53f0c141858636a53b0c1415d44e5815613920eec1dd02c94a6e02c85e0a533062c0ae81e30789058e0ee810102c544561fa80309947328c690911519394a5e078814e99474a5c65181751aa54a5e0b7817119554a5618782c2a49f0df41bc81e302c91d763ae834a8fbb02ac92745418ed61f742a08388a44348842ac4fe98d0a3fa2949c52d220d4a465dd839916c54a3e1ce83cca51b0cec85d528b88e63f621bfc37f06ed1ad66ff8e110d6a38528e6c07d09624732834c67920d23ae2941c6951bd219d2939d27325052c1e1ce8b06a5130df4082c1050ce94a1e6f68dbd058e377a942c6971cf149962f1867106ad391619e833f006137a61a08de89c47017c05c92649bdf07940c54de9868600c26e8c6791c89363e6f48e23070a363a36fc6790dbd331e33085148fa737446638def1aca1f4c6d4528396ea0e9c59252818992169262ec57718b949fe858835d067a00c2479c8f311d615b4471527d8d2e14241a18674a4f705741bb47f1998a1fc467e52798ce60de2586c39d07462c3293bcdff1bda0f246d34981873a0e1a4bdc39912ad25e64bc89810afe25ea4bfc9890ada25fa93acb69074e) (ReplayFast.packedGroup 6 0x3cfc3e2498f95fe263c62a51c581c6012a8e1c4650c692fe633f8f11186525fe5fc812313f11146228845312fe45e624a8f5ca2e708442c785b89f8319fc7e0498f823a265a4bfc0e101b6114a4bcc97912fe263a8b6c5cf0c6d452e1cc8e3707960aa48e2511da4da00c287ecfa921df40ec2a950c9809e026a853c10d1fc9413e2b3841b0a41407e94280309f1b1a443524f7d866a0d3278bc0d11ddb0bcc0524e758d2e32fe0ae8538996f15c488947a98d061ea435d4097808e025a5b8c385096218b478b8b7103fe2542659c4fd1fa532c683a8563195f015c2904cad874e0ce41c342d185a2032c73a4c9f81f603fc2aa4bed8be237225b7c66b24f12c865f68b6f074e2c82364c4b50d911f7606380668e03071406b87008eab159c2944747a1de429a3a1d0c90b691ce65ef917918dd1cce01f82d10e721eea379c73b0de504a6399875481131d1c04481290e5f33140b98d628e0b32fc0b98d5a829f03d40a741b38b9206ca094ccad02522482106d26d027504a60f480890e8e062a044c5630d8607a409485b90b7e147402b8cad01921d1c1e3859f00ba03e40f28705041a1cc43978f090dca1bb404480850916165c1fa8cf12146161c2eb8f711bd219d41ba83dd03674a7c7b140898ac61b0c2dc81e50a3a02240a2855881131b0c2b185bf0b7203e402b808907c20e3c09d83dd03ca017425d859d02ba223c1928f6281131b0c2b185b903ca03e402e851d00ae327c1c7839107a604ec88e911f109e1f741db831706263dc40d9852b006208ec7be8089195e32c2044c03f0e8632dc0444caf995e413c65947dd8d8616e40f2805d0b7e12ec06192990fb9327e361901e8e0b1b0c0b680f900ae3f8c09d4551a0aa0aea094c74703d21b0c2b1818d025216e4104cf8d194506c625f8551033504a60648747195a0824288859f078e04a477681e9031a1b0c10687310e0a06c42b185b921fa3e3464f4eed8b3e0f1c0648209007a32b40ba8eed0419450e25f819a841307a436190fd0e8e32741e380c9195a167c1048d1a9f1b41d42b181e50a46140c0b242098382082439786ed006a3e32891c2c905e60c6a88fd0551d2144760f383750a62441288bcca702e6353a87ec5630b7206942914cad8d86158c0f48cad0b71428e25c920ca0df1b0c8704f8b86720e227a8c1e103453cae0f281689d8f0dc41ee474783d21b0c2b18ec701ce16fa0e1c22d058e1d1a094c0f1025106ce017802d1e5504a60e1816f036600f4094820a9e570d147754ec78ac61b0c0f485bf0b72111c20d84bb09cd39ee24584e692bf1a4487e41dd8b8e18442f141678202077200cc0491cf5002e0b481670156006403a4009801210b400580111dc9246e4af820103fa246a4afc95f03ee27aa2d0c4b7095616826ecc5c722e5375e79b829e9ae31c2c36684f9252d344e2358fa899ab03e40b345898b12470c2a94cad836606bc69b903b1b0523fe0ae818a91f704dc1af46f78dee3a12470d2670ce9181630285e891b71a3c35448d984ca23641ab86af1f16178a46cc6710bc523367228031025a0d6245fc10d192122f608d851a87f309948f28e510bc60d6c1fc8057025a00c245cc4bf08e922d6339866d0a6d22be2758465093d22ae32183be914f083c1dc83dc914b0e3c7c4489d8b9245ca448c38f110b09947c4487b88e6154a438d0a30c3a428471a82a090df01646784853a22e3ae238dc07900061c6a422c6851ae23aca367c3ed008a1b3a41fc083061a030a15fc0f303820672122c2bf0576091431a46338c663d4241dc0e10972123404a801d08e920de30f8fb8906b187c418c5c922cd208e2e4863690334bec3bf480b8abe450a403cdcf06c637fa402cf2920de40aa3fcc0d100cd1f4e0638cd4876302ec05b859b11de0ec402e805b031205c48228e108c9b193470846b7818e1fe21d8c01f002a050c1d888d9017602dc2cd8e10876302ec05b859b09fe157c88e855483a7455c0c2d0ef251d01963e98065030a0ec405d852b016e166c87d891111de074c02f805d1bb235b435b87ff0f8647e442247d380ca06140e983b121f602ec05c80b700be238434b869310fe23ec48883c30746375c2fb865f1c490ec6032818503a623bc05c80b70ad60ec488f86910d1e0f0c40e88e30eef0e8c6ff43b1830a23bc29583b11121193602e852d1ac50ec647785770a56017c34688ff006e22fc31082059c2617c46e741d391de22d487d868f0409061603281d3030a15ac4778f2b040b22942bb88b883a706142b588ef0cee19a433582050d421f943ad879f03a60ec497987770ada193461988bd049223346e684010bcd1dde0e9818511de08143bb87d3076219dc032805d00b6221443d47d3904615c441447778cee23bc10286a10fde1e14032805f00b608041e883191a26043492d91b287631a5c46c41d3840a06140e9855f0cee1a843f2879f0762471c46743b1806e15ac334805d106e20d429d883b1d0a100490741d383a623bc10081fd101623bc0c282050cee074c0fe83b1066242040869122876323bc2b583b10aee211a1d8c3b10c9b017429d887683a7074c0c243b18d2e20ea0e9c67711de1a843f7878507a21fb43e185a501b20f3417b81d3095219ac2b587e50e4a0ec42aa818f006e1e5c41f84891f61132e1ce886e87633ecc4024205830a)))) (q (q (ReplayFast.packedGroup 6 0x3814013864f0ca2188c5338e0907de18b421684311bbe00dc2c183051ec6384204ec09d01421f543cc843b0b7a133c269842d085e188c23e84810af20fa47048b311c2144ae065912a87af0f4c1eb86b2886f10dc94c51498cd645227cecf9d2209247e48f81f7040227c248fc91f12c14d869478f331d711fce2bb87f2a6b70e649ad4f2f8ad613b2738cf2f1c7d076e0ed8e70a6bf07f43a3535d8c3a1aa29adc3390d1548ae30f922aa6b3171c7ef5357882645a630f9168a6ab187c83f523d880248f29a9c26126a33f7c337904ea69f0a1c1bb534d87323e2c0d68d0c9aaf32cc83a84fd1aad4d2e08d8edaa373158c86b4edf87220c9c8dc48958e86139c2da4787824606da383cc7d032e28fa296cc7f032e290213bcc8d0c8a324a0a9c8951985003e063803500c61b84383878b00ee074425987870a5a3b7c007815304ee10c22fcc5c30c8a17e29a4c1c7038a44b29a3cbdb024627da081c10306894d1623590fd0a1a04f402b804f2169488e31d86350622197a78cc07b1e31355e91185b8996b14e407c8f8689bb052426e41739b2e355c0b98cb4a06b0c4c144471f832e07d41cc8ecb1f763e2a1a4c349254e03cc7ab92a70e3e40d29a1c8450ff620043ad876b0f0a3ca49478f41254d4d067528eb88ba718a42e9533f873a3c923efd2770fbd4cf619583e685bf046408e89e8857b1724979903d216a08dc02882df057941fe20985e89f2b3b14768c7fb0ed61eb47684d2b9a7e34c468a8c9d1a4241fc6954ae3834606a40f085529427006c015813c92e702b47ca4939942625cc08d8123127125ce4b9811915c548b606e8098998f331c350503981c640e25e0c399074e2f020e1c0d507920e140e14f7b80f208b49168f7a832301f40c8533b85023b3a8d1c0ff23453f767ee83769dab085476a533985060edc93d53378b1a14ea83dc563026e148c33985010a0641ea99ac1f7250143be877874aa6673f2413585e6a4ff0e4c135927ea2ab013c8aa533181ba4cbe027809489bb04640bb84dd1d514bfe13586b125fe40241ae532d8a1a142c725532b9c8a19d258ecb0d16391ef62d187bd0a89414e2b890530a8d1c8631d82ed09821c8296acc5d1911196601782bb05820c4432c45e59f921792915d2d523ca3f24855922aa6530e4c722835ca64f0e3c1af5325867604cc1ad532386763f6a990c1f521a545ce35786b122e54c7e19d8ecea63b19e463e531b914a3d3a7fec3931ff94c661c9825d1f114c5e016801d02754c5608d811d136d4c4e989811b023a26ea989ca1502322b92988d311141e046456f5311823604744da5041810a12fc820530f947a046457f530d89b63972985c56d18dd4c26639923f18f939c6738859aa60f19ac339837a9cb703b472d472f8e5e369a982c33125914c0e27e904ea603048c764851aa5ff103c210851f24fd10462088754a5fb11cc31a471f8e3e067297dc40110a54bde0f3859aa5e711ac31d426984d204e41ae42bd812602b40708e8b05792536338866906f1252e1308dd8835703ec0d5493f927e252c1d183a712991b461b186d0a5b7195c32f84c10c754b5e2328fa6a147124482d4f6d9e3a42e42754bb3887a2eca784c22b00722ecc126873b8e761b9a5adc2f5094e10ec2f88b5b0f323c243a08f6c9e03129c21a8f00a0673bc43c590db002240ca81ec5c90bcd3c76273856509d517fe0768f1c84f30d8c13c45fd8bfa17fa78ec30b1e393f7614883dc820b040c0824f4983ca05925d9c0d300cd1e3e3c7842c96b70364269431d8be209ea163c2c706391e3e3c7860c964317dc25a8f090e8210b400890da8d930364180843d0d91299e24590a294bb3f7497c47e981b212ac26887e90639296e86c8f492079293e5908bb307322d6a526cb2107460e74587497b92f6293c52e83a714e125ee5268a5b0732299a4a5c93f12f6259249fc93f12952fd69398bf495972f644fa8123159525de49189769ff337a47fc4d1d884e3472367c70d0d9d4a661f59032a4c31c2478682aea3c7013c0a151d780ae050a3cbc2fd0f2d084610885b894272474509811d137115360f0854d034d24fe49f89409247248c8eb89be9d6f13cc75b854491fb166447e80c2a143039c96b4b0787462c1a84acb41172e0e645ed4b9f973e2d2c1cc8be0a0f7392c1ad48f983fa3b2a465c4fd23c5009e8458ced2116182401382610bd2104c46540279182009c304860b25b623e27f8c2651bb1241614b84529197232c31e89049a2f109c68b4f8d8ace106c9614dcb882e3e3a5f6c5631fe11d1e3a3915691fb02d405880850102372a45bc07f01061abc17648959b4622060b98d5c8e270ccc38946f98d221aa20cac0b301620f020c8c4ad2129029e0c881950df1009e83d80270c12029c850890a814f009c304890b0166029c03f80831f1a1abc930832c804f182401385c722ce213a013c07f01061824427916522ce098433482ed0d5e1a9405980b10776009c1448881116e225447e839917d941ee8458ced00fe020c83d5297810a020c31d5285835e081a7dac3911f6949e60978159031142de2b3841b216e3f7a7d4c02d0a163ea47a885529a73108469c526785da037c04a525b8b9a09647ef520d84c23f7a35cc39d0d724a3a900c33702260d3240cc39d10324a3a8f8c3170c6d3c1e2608f069e7f) (q (ReplayFast.packedGroup 6 0x71635882d10e9a14ac29f8c010ad61d942c381c5190d1d961cc83392686455a0e2c6b105a20e643a68c010ad6000c29582c50fbe455c3fd87fd10021d6c3b2878503891f7e62b8a3f03fa048c8c7474d87260b443a686b1047e2c049af89ba8e9b1ac41598af685a30e4c55480030d5e0b4458589c1238e3bbc58942d180061abc1688b4113a2471c7778b6285a30e4459183910726008c00182d10e9a0e7419985050d621fd44e681fd024620641e6818f0efe1df42aa8d130ed639042b58b3b0fbe0e1a3fac39d06660d34389875903fa39043b48389070e063c2aa8d130ad6272c3efc6290d791d3659a8b19165e2a7c4e3827916110b463588b530567161c600427982463b9211fc56b1801071619883a31fd243c41e68e87069a4b8406a82f5019f3c14387402195b6282c5c68bcf18563b9461c40038a0a1ac4960853f07261abc8098421081e106c13c816d1fca04bc4c590ef004208a42e6825918021d3459892a50b22188c15b82d10a6239f40be823f07220ef416287df1b7a033c1628002819f0bfc17e8dc68007033c00180391952329465c81c5070a0aca067c7f5049a367465c8737019e44f23efccc31b9237746dd82fb00721fd2168d2330a7241dc3368cb084f31abc35890130836103c1c980230a0a0e448028bb3014243bc87b82210056327c07c80fd01f62cc42b585910b26172493e88cb077a0b44780872f1f46098447e82791b0633f40d787de85a3256c4a1896f12324d7c4b442799b4235446d18d971b2633ac17a822b05a209e247ec321065223f24c5c50525823f945d987cf00cb019487f4023804639ec23e898b20092f9e7ae82e893174acc358850521de30044188b30923f247c5f38a2b03ea262a73dc0231cf640127a5c98d12c607f44904f17990a457c51e49f9922e279410089f89cf7141435890ef021a1824357839300463bbc23e92c1072214845d984210bb2103c600856b1cf62cc478b92a524da19d41de8031065e090c41186431e962d7c5f88777192d3d2e76e8b611d862c0278bc6af0d6211f40118dcb0d2e1414877866d17661a4c290840f0bbe16445988cb11e0211f42718f1705c2382c2448cfc9e2f208c2d882e91f460a7a780ce3505120c544114cb18bb2177c15b824710460c5432f402380460d263578eee85bb3ba42c38cb0804718f423e853f07223d2c16e802318a231545eb8b931e2e0ccc30486a318ae46443f287e30fde3b043b58e410f0a0d22011cf4b00462edc8e389de80470b747a58023182a3c0451e402385ba3d2c31e847d07221ac416282611bb23e642e48f170c12008a7cccc131e0228e2011c3330a0a179c74191f7004623646788033238e46444f98a35147e19ec1ce919b0db20bcc3fa434986664a9c1a48ead835a4a3a1a4c333073a4a9c79c910b039a0d2216ecf4b1f32187c31e85050d624b041c88fa90b923ee47c1824904da0b742048f271046190c7dd91c7147e27cc4ef86791d593eee46792a516793ea68fe8c509f3318f441a8c929e970e4c57f863d07262bf441a8f4b15c93d561ce87f69e9718f41c98afd0b9211f41c886b11e2e182435187e50fc61fb43b5879f1c821f0c13085e7080214543328ac915722c047a591bb254d3d2e2b585871e9647b42d18abd03fa26ba7a5cab7158e442c57c4f178b92178c80690109e0310149804ee583fa1c4a73dc06521f1355e8b18fbb169532c62a7853a98131ac4600c5052036153c29a4bb39dd2161c7cc4b4b873a4be2571c66d0ce64b8a46ccae30ab120fe08381a88fd315dc8f647e18cfe19e45a547dd98ba31fa3e7c12f026a00c2064c1c101911e662b18d568bf31a042fc479184024d8213cc2ff04f11d4e34191d488cf119c7d447458196448a3a0c07b1e2d1a1e10c818c8b1315742c4400d83960032328c4ad2211193e36191b88c67159485c460f80b640e2134c39304d116f62b3924c803305f400c45838b92483a269c0350fb9133e34992488957130431942bf835a0afa21bc05f107d09c634d8270886313f4658442f8c3a23621f9c0e122f10fc62b1852887d312cc949432386864a2218fc39106450c16255924484e319e4343424b9802302c2bb8c08829f03747ae40df81ba0252064c0c92509036e1839042814304ec09f8057202502760e4814e812f015409d40098456436c77886e10e821d4c3a2877b0f221cfc39b8f0d0bee0c0425a824904e23c04702809d19fa014c0048433085a10bc00383ef07e60fc45d98e09198a124422480db012e384c82482c50c1e377c1258f3b0cfa38fc1999124813b0fa411590db1de21b843a287910e8217dc18084b5007e03345d98ee5198a027470982d1053a37b2004c22b21b61d143c885f71e0238143a087530e7e1cdc180824904e20284704849101b6037c1828009000e0b1412640db9bda0a7c06c8f4b012d028611590db0e8a1e442fb8f011c0a014c1f487410ea61e6c39f8301096a0fbc7aa8305198a37b406d8f3701b20c7c3f480a11dca07cc6d343e98bee190c13888f70c2a1802050ce6f02fe34dc6b1804101e21b2a004c5f721ba3bc437087450f221d0418084b51e023814182800707de2ecc7048cc521460a7467e8e13019a028421d8008860b17dc86e87450f221f843e7843b198a0a7470941bf897239ea050c7d5013a382c05081bf086e) (ReplayFast.packedGroup 6 0x1fc41d82e105ca0b8c1f980e103fe030c17881c3062a18e41cd8d211a3634fc6a58d251a8634b41168b7087370e040d68daf1b66367c6da83850c5a07544a843819ae6353c6c48d7f1b2205bc8e641c383860e046b98d4f1b0e35f47c08d78870301e40d680f31aa636bc6d98d951b6236641f680410da1070e6908d1b1a7e349469681c31a6107fe09f805b00be20ac69541d58232046c55840c787221ac435780c70b7227540ff40c783aa0664001852b07260e4435886af058a163c0d383810b7e031c1cd83a51312065c35e86ed027e200468d46ed89fa407235ec5971ca60fcc6c48ca71a2e33a402b813b01de03e46a784858fae1c2437684850f890e960fa811917ca065c68d813f09fa40742188e53027603e488b439b8702369a063c6b10d5e0e042df80030b1e069c0ea819907260e441628b7712ae2e9c0fa81191ae634840c9813f09fa40742cb8e5307e636cc6558cef018e00d425684851136225c5c7873d05e2137a1c0c0030b1e069c2b581d503320e4c1c886b10d5e0b140f489730b5a44ec1e080c501c60374074838112ae2e9c08c839b03260e9483a8d45193a417c66e8d31172e00d417b8eb707931224252873c874b066400186af0d620e441c981d50b1e44ec06e838112ae046409f84311cfa0f243b087ef074a38f47778bba87933aa41d2c30716290e6e0db87270e463a5474e8eba8703163c4b983c10b5a07a40d3838117ca25940cb81191d2e06da1c0c1e9070204fc4008d4519ba4b3462393010912100472e8c24870307a42189075021a39f41c08d87032e1e047778c7e870341d40868399259a2d44183c69720ad07560cc80030a560e4c1c886b103aa15ac2c7858d034e2b3457a886d127a2aec435886903ea3a840cb8ae71ae610c483a89730b5a44ec09d810d1cfa410c1e08d8b018a03bc38f8ecb1a9e35fc6c3872305ee0e6c74e8f15094a15220eac19900060e4c1c886b10d5e07542dc81ff03d2075c0ec88b51cce2b3457a893d15763a840cb8ae71b0e42f4422419987260e440cc89bf135626b4183915313790c1e35886af12d107fe3a18efc83e30ef46ff419980060e4c357896f13ba15ac0cc839703e21fdc77789e083e327741c9800312de15ac0f88f550d5e3bbc51e41f18d621abc4ee858f07220e4c00181991e9e08742df83c106120ef47e68921128613f480e843120ea0fcc09d82e90bba49f20ccc00313ba163c0d3856b0d5e1ac41c8839312de24842cf81990b7e07c427e901d086241d4729810d21ee04ec01280f901fa07fc79487590ec21d6c72087690fde1dfc75c83071dde27d2183c39d22ae2d2c9478ccf0e5a359a0ffc52b13a607fc6d78d731316354a0ffc1ff1102333a0ffc3c907461c144e08f630d2e0c1c1c041f18b1e069c2b5852b027e1af438c89db13a6275c11f81f103fe13cc28b8d3f1a363adc3d283a50ec212b41a68f7d0e360cdc0c8471992860e746ff46bd9b5e348438c839d05bd066600189dd0b1e069c2b586b107220e4c4b789210a560b140f485ad227603a43bb813f0e32250c947839d10321c4c3be8e1b1bea01e49888e4103320c1435e471993b6275c11f89c709e6145c0a387188eef07a4357843120ea043473e8eef20ae1a5c4f389c10eee274a4f3c3330e26482c4fa49dd8d5e1ac43a185b9227627560eb853a928727b44f482df1285271e4e9823f1a2a34fc68d898b8746296a4b7ca2713c60ccc4b78a17086241d4086813b069a03e43b087ef20ae19dc34786a1148114d627e853492df248c4a14969a6c23d544afc1e925511e061e6877f0f021d6c3f38fc6929f2bd496e893c92873b2440f41d58d621abc3a185b903aa44ea47ecbb320e921169508aba904b04349254801823225da375cfcd05d10afe9878996811b1bac04641c587323e2a045c39d07322742011c1fd251d00860fa871280070714045895f1812161c2b5800300460e4c1c88943004223f43048801104a0afc5e18b7f140207f44224825978e20945c242bf8c1220048e382be8043250c0458c090b0e15ac0e286970006008c28286b125820e4c1c89233129e32fc01049198ce20d0c9174021857e008461786a10fca1fb43ad87c312322d9c4ad92d9157d253e849903721ce0d0c8554919904a47e45c2482592323d544124943a6ae022a3fec62905611bc62359136891b28ec8e38c528117071434b8505197e0e4c00180230d5e022c77787fc857f27544f389b1141a282c199894281171ac46048587072607141c880030d2e008c282853f0a72153c3a58221027e369c6c18d37057e06b477b89f90de212340458cfc891b3cdc246900f0881250e33c8f5521022dfc09189d492332abc7aa8adc91fb282c010cc1b15b6048c0104845a6c2209650691c71839200655f8aaf15ba2b6c1ce912c8edb1db45a547fd92da2b649898c19232a30d23fad3471d722b2a3efc12312b91d962e482d18c3a459a159c20103ea277211fc23f13ae047448a423f824604644a741c580060e4c1c882d1038a2dcc35882b3047e1d365c989df02462ae211fcbab1772277c8ec8ab8838b0b441c881c517e60e9c19c8505047e19a488d874d0a6508fe00183910d620714168839317e60e9c19c85050eca09848b385e70c12100411f8eb3225a1fec565882517b11d9634785330a721d362b581471089))) (q (q (ReplayFast.packedGroup 6 0x36e32a8fa6818b065c9188f288167065c27990c11f1500d60cb8f9480670e4401a9173018a00cc0ae869700be02e429c83c10ce644d2019c0b3006a45cc35786b1006616d42df858d042e03141c88003034e416406d815d0d2e062406e8539260e0c4c8a440dd842e0f04061927b0106009c14a8d8e816700d406286af0d6200cc2df82170b6a16348b980dd20b2036a01ec0b31bd200f206dc3911c460e4c06d83d507823f341898ecf0686478c83082e881b705741c992af24f649f421b814323c6418400b80db05d1037683a8d3701930e4c3a640c5806a00cc00183930722454c06240c7953627040918b0a818b1abc8b983bd0d6216fc0f485b50ad6069c06280c913a62c145568b7516ee0cc433f80c70fed0326588874715762eec4f183311a1a19fc840810d01b903160f480c501920e646868d8703a614b2064c0c501922d4484389d081bb048c83a909481933d541ce89cf1a3e2d3a062c0c5164e2c944e18a9d0cf21fdc19980c7a1020434091907524e903166c18dff01160e9c0cb8be4808f022c7b04033800600d48b981a71b0603146f686af006a1ac401985b9008e05fc0ae817b031e05b417182c520ba1fc2062c03500660e44062853b02ba0ef2062c0350d621abc01985b902da167c001852b07220b14062883b05c20b9406381cb0192037408780e31bce03a46ac410f9b863554074c543095e1c4404e40e382da14ac11682af0e921c2c04e8d6281bb37946e08d69045a498404e40c98a5605fc70482f7039633140688e1100f2150c2579242818f388470c8de3039a150c25785850f6a1edc3858741013a333c7368d66818b37fc01a86af0d6200cc2dc818f02da000c295839119fa032c95c80c5018e358c0bd8e1120ba150c04589da818f0bdc88384af1c21031635780350d6200cc2dc818f02da000c162804702f605fc7048597198a381482e87da8147094c12f8030808f14ec019c03319fa00d406285ad1b4e07042c6858f02da167c001839307220b1403f883b05c20b9417183f301c2031c02d804701860bc405191e3030e05741de9277019234c46fa8ddb1b7237dc0798041035a0fac7bd40a385e207040b6852b005a03bc0ac818701fa00f41de92770146032606a831b0252082a063c18b031a05648f140a380f2376c6dc8df91bee356c11686cf0139022e04580a313ed00ce2d680c5006a167c01940a79d06475a019c16d0a5600cc053403d8d2e3bcc7fc4033872605b416281591b4e06bc0e08f6f006600f40a18d36818b00d40b686af058a41d43cc86ed207616b41f980c502fa360c6d38cfd035e1fc2062c6af0f3241d481d8d830dda0fcc67e86af0f3216b40b6859f0a56029e6b1809d0e161cc40648da681470e9c4e14035800614ac1c983910d621abc16280a7086241d4376813b21ee4c5c015802501de03e407d80a31a9e00d42cb8e5307e603a46c48ca719d212146b940358dda10c42da85bf1b16163c2c68973215e3eac1e09043018a038c6748d871afe329c17b81cf006a0f246c4819b08fa0e6a051c0a720ea0e4c218813b01f20094015931721ee031c0cc800307221ac435780dd12e603a42da856b0b1e163482190af0782038c05186090322043c77790570c861a5c76e92731bfd064627e9076821f41d4218813b01f200ac82b86970512382c6628e151b9e1b246f640a387220b141c980030332029c83a90f701ba25cc35786b1018e10c409d80f901d216d42c6858f1f560f040e1802b262e009485780e3208601e407e86ed09fa167c051810f03224c0c0cd410fa0ee197a051c0c50a56115c051865d1eee197c31888ca8147115c0e180790146342c64c8d1119f2341468384430b65028e08780a3197a075424087c50dea1e6c26841d59c360bdc6fd41919bf238ac1828e28821f070c0c884a5021d070e0e581c91acd043e6b58cd71c5e0724258810e832301e40878cd709021b4a087c079006a3c2c1e4870b1ad6386c6fd90d907463b82074ce550a69037635886af0dda16fc1f98d18814f031c0cc800307261ac435782c5027e27742c7858d034e037402e810f1a3601e407485bf1a2e348441d82e105ca0b8c1f981c11a8634b46928d311a8212b41f782f3045a011406a80a70dfd03a60d38d1b00ba0e4435882c512e616b489d8e6d1f560f046a280c501d2327482f8cdd094e34c401a81cb05ee0f2439e81ff1a85043e0d38393027e0e4408781e912e63eac11f83c120bd043e1c981d501ea065c40681a7027e0e4435886af0b7e345c41d82e105ca0b8c07080c305e235cc6c48d7f1afa35dc06a8041045a070c0f5810f0321070e0e18931126607b408a81908387048c089895d03da064207ad31112e2048c49a40dd800627742c781a7072604fc0cc852b07221ac435780dd077a3d3c1e08fcd06120d8410e82f1062e16fc68b883b0c7203d40ea8381032e06b498889831b3e36d43168db281eb348468d8d151a62352c6a18079038203d406a84b11e29037600189dd0b1e069c2c68393027e031c0cc83910d621abc16281c30b7e07a489d80c501c60374074905f074a08fe0ea839d047e04643ef423f958a24c47508ac083ab075411f892e874b346c6988d45193a33740e582f7006a0f246a181ff0737129c39e41ff88fa121c0cd8d408387000c0d38393027e14ac1c88e551a2e) (ReplayFast.packedGroup 6 0x274019800307260e4404380c9158e2bbc0fa8ecb0e521e0c9478af88193027400183930722021c0648ac50f222bd2064c1f7032e3b2c39387230e561f9c38a8e9d0ed21f1c35086a302f23b4c2d286610cc6110c06985730ade152c1c4838d00fa11fc3cb409d872600cc4db89ab072226b429582c5019226a41cc83391c7a343483587e50fde0804101876b0f0a38dc7c583cb05e60272064c0c9072626ac1c889ad26c226fa064c393006626dc1c889ad03d20804489815d019242344d740c9872600cc4db8391135a080448980c920b226ca064c393000626d4043881f0f461fb4766894b1371021e118803300060e4c079839101921ac4078802710c2217c42d882d032e021a078c2ad046200cc001839301e603241c8810901e2088416380f5033235cc0fb81fd126103d61c98391135a244c3c889be81e303d408781e901e1043e156800302120e4c0798391019204340878d8320ba065c1708ac50236377c1c290d2821306a4084811e82372b3c305894b15e1043e07983930066000c0648391135a26dc16f89b481e3000c156811b02ba05b4079839301ea215c118812b021a14ac0c1806b024203c44d989af136a0c1435182610fca1e7c6e68401021e179a078c2c5084e06b417082e51a9a35ec6ba80f102a201041168dfc82430ab40ae810d0306000c08d816d072608c407980c9025614ac1628d511ade03c40a887090e061cdc09383970562065c2138adf05ca04841288d92856303cc1c98391135a26bc18290d2824f35440788d6f021a368c1bb8385051a36746c982e100823474093411b907e069c0ef8fda810f1a8c3f287250f3e1eb46e68f2120ca10042418457159a2b747d88087093d03d611880f300060e4c15882fb023603d44da42fb872600cc079823105620b1c0648391158224cc3c88ae682370e4c01980f304620ac4163800301920e4408d893112260bec4a7411b81e60e4c019823105620b1c0648391023626b416fc2fb137d0b1e5709315126d0ac641282ac84172b9c1ce820b00690ab6079812b072626a41188aa100062a8c1c88033153a2a940fe80c9032e13cc8298aaa823f069c0f0926e81e704343588fe501e5044e1c6838106121522079c39101e604ac1638b1b0d2e03240018bd113d2065c16f895d1146227c18d84ef0cc2044c5ea85c906ca0ac433a83f51bd245c445c8fd282270324079803300060e441638bd317a227a418d839b09f6198409582c51f5e065c089811f11420ccc97c838d05fa0ab418486cd0a921d243ba87b10f5a1ff43ff87bf2226168c0f783b2873719841c889e9032e0ccc22b836517aa3ebc315838c86cb3d948088fb9055218247db8e9b0d390c6e1c880f3058e03240018bd113d2065c0198bd306361f941b2438188ae0aa43158f6517a90d9634d839307221fd218dc7ad0a8e0c262b88bda8563179c2f082490c120ac2163c391000603cc09189ed09e6032419982c704920c2430486a30fca1e7c6e684010bce40f42e389f1226627ba184c5e92242178c20089ef0b8219ec33342c7872203cc09180c9268227da158cea50d4503ce079810d02561ac47f28123167a03cc08682b10d623f940918119249625d2117c613224107061ce81ea833b431c62840f381920ccc0198003058a03cc0ce8a31073a19e49b08f551d7237442c093410eda07043f287ef0ed615043c28387045e189479c82f301aa3c620cec0c9000600cc07982fb147d03ce199883d1446289c1ce93611eaa3ae42bd876d03e6080c3f287ef01e60672158c0c90666043400186b11fca0ac41638123022e0c241ce93611eaa3ae42bd876d05f607cc10187e50fde01e40cec19d0ed61e1477b83871dda3ce2184c9ff144e0c243058313929628da184c4f30d4646443f282490f3e373420085e7207a171c2469133146d043e0878fc8860f171c2f343058c16252c51a42c785621ac40868fe50192000c1638a0f142e0bee2b88f54858f032415886b1021a3f940fe936118ad0ac6358810d1fca0324019800305620b1c61f819714210b1e01986b1021a3f944bf800301920ccc0918a2309e60b1c35187e50f3e37348c88401049240f42f38a2b0b8e44cc51442c78c16252c51442b1806603243b682b1024628c2158c0c900661ac40868fe50eda3132064c10d0d623f9406442af87262ae212fd007157504ae358810d1fca0e4c095874c847f104c81e412b80060e44095867f072608fc12f89ed135a13cc7938ebf0d4209242e087e50f3e405c2f3425f82462b2211fc39102562f5c118c6b1214d085e4f98ac90232258a0b7c5970c6904ae19c867f0a560b141cc82171c7a343483587e50fc61fbc0b780f125c21dac3d687630f0a1c243878e371f160d941e58f0d0e061d5c03d81ad1e820bec11880d50df60ac422e854509e60b1c793812a842f14ac103c399067238f4686906b0fca1fbc0b781c701e24b843b587850e1638dc7c583cb0e6201ec17981ad1e82035437d856f040d082e570857115bd033e7b28823098211d204ec0cf013902ce44b888311aa211c4758399016507fe03f82e883d70f347998f2c83ab0e4479e86ea83a718f456c41c3924625dc50b811915cd06660cb80f4832310c483a813b01f20c1a094c63d1715043e338866f02be042a074c015003e016c97a40e3a0b204ea06ed31d1d85)) (q (ReplayFast.packedGroup 6 0x1a843f18e41084e20a221ac10d0869109e02f805d0fee455c1cb8426886b0d94413442786ee20520a0c3470a22007c00a83ed028234da1f6c05d01d10fae45880b9016e0d841d183c31bfd0fa64038d62846b017402d82350e5d0f2602f805d22923fea11ac16d04690ed602e805b02e10ece1da83b28783017490e43b59c4607a40a988c3006e22c44398037235223121d9c05d00b6062c397921e874b017402d81831946487a0b9cdff00be0d8c6e7415382a643cc01b910282a748dc31088b1017202dc054805f00ba016c1e18e7711b623bc87d881d074a4114112820102e6054c1b18d50874b236c05b80a900b63e721cdc4170b050e26888866f1fad0e1633e867f10ed016609b8365213e01621b2c05b00ba062202cc137264e4084339852500b20cfc1b2840f00610e0631a863b062215421b2c33d20410d2620d856722190c6e347935c801b06bc00643139c4e10d4716430980ee01f467343059b5233fc0d78d8485fb065c68442fb8d2e14e488d867305c90bde33e87e0819b033406b8cee85e738ec29342e598d2407a16fc07907d10b263e78524858f14342858030857f431451c42b38b92036c91142b1a0c2475c2f342af8b9245aa010c997057e2edc5f88aff0042325a156cc6d0852323213bcc5526022bfa12fc391072628f44f98a3f13be466c4dd42518bae0adc31b42418726426a045c083229d011e023808b13c508c62b8856d180d08b671e8e43233d082e02d80492239072e0d08593203506f62828536833329cc4928a51148a13744cd419399ba34b41648d3082a30c3c8f84121a6262484091893a823f03b427540099c2a36f470580091b9d046e13b8c968227069481d854d0a45042624e9141093103d615b85d7255503ce037829e81a70adc123408d8a0604ea019c5d7048d000e1a48035147a00cc01a800306920544090808d175a1ac407a8c4b01a6043407940f598ea065c09192d30eb21d7c3b48729021102360018349006a31ec1a48035011a065c5db408d82420234091815103fa00d400183490f0e1c9c74a87a1103e4b4c5d2408d82a207f401a8003069202346228b95032e00d41a48151172a03d4090408d82a200d4001834902421ac4046811303fa046c0cb8b4f1fca0e64086910082373f940868d57021e2d8a089c08d02a200d4001834902421ac482c811b130e429c089411b83fa04640cc811a811b000c1a48035174a0544090852b0d620b1408f8955039619941988335066e04640fe822d06a2064c0468782832704640fe822d06a2224c75883d105ee082c3df87c10e4a1c540db81bd02ee064c065803f21b23c541da87090f7a116c365420b83fa082a046c7170e521f0c046422d8ebe1f0c105d0071775072e08c81fd069a40bc3af875b0e2e1ca43e1877f036e06f41e8819301960bdc6e58b7b266a47e40bc856f00c21cf208fc6b11fca04341a4803502a2048482c811e833304640894151806a0e441a48bf0825717249064127845a3c62090c6af1dde0e4c01a8afe823f2c4c8ec8bba82371c4c63f41139d2e23e2069cc75032e043c5aa905901a5043e7548241038904265a59163191103d640c8c5881e73f9462540d39e521d7c3948ecb019307d44c6408785c20b942f3900f0c7500d606980f3006a032404390850c16252c1c88bea81a7000c0438035019203d40848f290eb21da40198d49263a065c06941099e521d843f7875f0e523ae4383916281eb00d404380c91e521d843f780f31d723b3418940f3806a032404380030d6203cc07a8109021e044c6e58f290eb61dfc4e2811b1d62416448b411b873a27fa089cf290eb61dfc3af8729004623e460586b11b95043e01a8087019203d4794875f0e5203cc001811311f2043a089c087006a465450a410fa32a3ca43ad877f141e008c62341098666420a07ac003072203cc01a80c9010e1ac407a8dcb177d03d68ca8f290eb21da474e833317a227a40cb811281e700cc1c88be9006a021c0648f290eb21da40198003145a034c0cb8c7281a72d2c64340c980662eac06980f3010e00d48ca80c913ad034e0798035010e0e448ca8b68811b07dc0bc8177036e06f42d280d300724364244808c81e70e445b98003006600d404380f313b603d4159891502121f943ad834d066241644e041099d72278a07ac0f5210219e44f140f58cc61a843f687c3200e278a079c035010e03260fe80c907a23d143bf80f18cc62162064c0c9236619e45dc40c983fa1e0417b80c90d42198c1a6875f0e521f0c0db81bd1f6647e42d281cb095244aa064c7e50fda1c943ad87c3037a3df42d284890e6502765838b7c806b021c019800307260e4404e80c9006a2adc5568ab501e22ac40fe80f5079a34343c18a9b0f8603cc65940f5a0b22a6c1d18aba81e307f47e5825e806b0e4c0198af7013a000c1c98391006a2b140fe936115e900d6064809d0066000c1c98391010e065c07881fd01ea00d4560881f1d3e3ad201ac3910726021c019809d0192000c07880f503fa00d482c8a9d074e2b3201ac3910726027401a8acc81eb07f407a40f19d961c9c39587290f421f1c3c1881f01e2168c07ac571159903c601183cd073203c4079c56b23f103c61058cb31555032604e803300060e4c1c88087019224bc49a89371262065c8b187290f06008c49e40c9855e) (ReplayFast.packedGroup 6 0x13fc33a462b8312109a312d0030ff5181e00182ec86c717941b145b3827216ca2ffc567083a148c290840b091910762b385010312123420e85288bcb32bc29145d78cf215c474445d181f606a22e0c587239d031627b80c48b6704c40184193804e182410c80730316056c2d981931d4d16ce1db832509bd168e0c4858f891a32422c2c21b06560f722c0c343257515ee1ce8dd08ae70c8c927456f84c64c922a6c3b105c915062bb86de8a6f141c222453584364cf2296c3a7258a15c40cb8ed089bf08641ee41bd8b0e06f226ec5650b7d13660d6902a89ab092c2b8857f180513461d38e410ed23acc2b58f8b031e202a265c563217112ce1938dd722ed12c6361908e895f194c32a80c2813b027458b809d17822d9204ec09d07322c1c59644ad89de22fa253c7ab0a9512960c485228143327c05043ed86420ca4061421d815e02fc10e40e581ca01d2179c32b07d9000600082f28117000404542fb80020bea163c001058d0b9600082e48593000416440a38002028a246c0010f9d00f6000803c8913000448c4487800241ea242c00124fd120e00092fe890300042f2447f80024ca223ac00126591176000933288b7000482044518002468a222c0010ba1110e000932a886f000477f4435800221ba215c0010bfd109e000928287f300047e443ed80023d7a0d9c00103650fae00083f8879f000446643c9800248aa1e1c00119e10f0600092a4876b000472243b38002137a1d8c0011bd10e9600084d486cb00047e8436380023d0a180c001215509ce000878c844f00048214225800239aa103c0011c9506660008e4e81870004061419380021362018c001006106260008e3a820b15b473840e99f2e155a05bc5cf0c0d026e04d90a500a240f2054c6152019019600082c710f600c202fca69124a06640fa899a80bb00043bc405b8002393201bc2232209007e2058766802b03e40b2400f820a0592000d237001e10ac000400f801e209c02e805b0e5e003c00f8015006e00041da813d016e02a41b1821e806f00dc31f86411202231c2e49225246d00de00a801f001e04ec01b8001064e0ed4407400f844a017c007803700020a640328189119e04dc1d84065806e003c14c822500be241c30480650fca1e7c00080e9021a062699383b081d340ac46f40659e5a1a7433e88e280bf000402e805b040e23bc483800f0c12017402f8065078214ec0f48f2e80cb4bc433c867f1105017e03283ec801f003c00f801506ca050c0749236801f017c02d800e817709ac93240b98d8608641f040378602241c0c48037017602a430f822509d500de1138189000202ec05c80a900be017402d801f002a04ec01b882b0c3e13ac78e8f6d02e20a7c3618093101e1acc7408192806f007c00a813b04e60ec42b18037088a14a2113c05b00be089a1c2c26b05dd0d8e36185631fc50c0602f805b054906260c4805f00b6187c15242358bee38520c4c189046a230c01bc5630602017c02d803710ae0a7c462888904924d02180d255000108d60c482350602019487a83a4860308d40008fef076108d64618301006e043402f805b054a0a7c3048249046a21cc71e87e50eb6469413288568603062401b83b1016e02a402e805b026e087c397881a8313062402f805b224e089e132829e8313017402d8189044d08d602f805d06ee0f241cb92ef1189089e02f805d00b605c440d82a5053e177c220406580ca09ca0a9c15306b90896000805d00b6081e10c818a840719cc64841f38abe40020b9c53f08e9054e33985268283099441b40e980b64262059c4130b05019609b8064801f09941514001846a209c05983b300be017400780012292105c80e40018002003c074805b00ba0ecc0c5836503d20434458814110ee46fc47141418ac6372a074c3b306ca04dc2b18dcb10b9003e00081411c46003a000c00101d223541f58e2310e903a60748365026e21a41f58e2310a103a602d805d0766062c1a380e90c9a016c77a841708990506000815311a6016c02e818b06ca054c09b886703d204344588e23122246fc43f400182a6000448340b3844e0f02000c235104e0004477851106ca04347118edb001f016c02e818b001e02cc29d8140816722c405981419b36238a059c56b03d2161c05987470995003e0f48235076622c402f805d00b644c46ae8dc919860504304845108a633ec77a800f1c0105060f58fc1110500060a08235000205cc0f483c100ba017c1bb839725da4524408928d10423eb441441738b3e02dc0548173044a369a0b9c05d00be00041bb83970b3e050445881f302e643a433b820323d105ce7e1885c8003167c000817303e60e1421b8203846a22c402f805d00b6089c6a88d97195220247a241f380ba14ec1b2856b021a41f20b9c00102e6167c4588235016e02a402f805d00b6200c11288151aa2365c654867f1c7a0d8c8f487ef096607443c2888b079d00060b988b1046a07a410181f30782205433f8e3d0fca1f8c3cf8e410ec6000440b8207084d000611a8815076610cc45880b9016e016c28b866510520f0c8ab919f0af60e8c7438cc3060200020b9c235017202dc02e805b1c7e13c43f2879f0a2e043421a81e9030620546b183bb02e510d671f87e50f3e3a1420087ed0f860ecc02d88f30b49050611a8435028110de1c291e8884f))))) (q (q (q (ReplayFast.packedGroup 6 0x100451a87a182461ee23cdc7670f33182c38d872c8a07064c59542078a06081a3cbc0fb20091c1e3838bb88f23171c95a478d881e0cf42d944c79c7a1fbc3c287ed0f8619fc75781fd073e0e847a285a5099a131c3a74787891a3f9238dc94b0e3609240c98e391e4e48145ae47759b9a2bca39bc55d11b11b4e1d1822d0da61fda381c55d25a11b4e3258e3d0fde1e1411684b7235249440e38f0e8c5749b409e44cf8836133c1f5d0cb19150b2628486fe832718240c9862b082e0d2416484171f060faa315c2c90326182431591c1090115ee55c8b010af62b22315c26526a21c0a240cad10c162bea1a4c2650e6d0b2630482c90b92459c7c181930836105c1a4860b06cb29d43208bf68693182416485c922ce009c7c1819325664794315841b219d0b2616481930902105c8b4860924be2a4c83f8349049247aa164c1930592106c1b284cf8c16133a164c48103260b243058c13180a305c32286d28903064c24084171ee618168b48a9289030d9430584811825133e3ba8c128903064c981877486cb1e1c0c98c8b099e0b261648787191e19e43048a3502321812164c787068e064c013860905920d9420b8481133226544c9897d0c8a15044c68715a03a17a428086df8a061d32240c417248d0d961a3878705920d943c386570326009c240860b1826301460b86450dbe10842078541181a17c46ea82810b451b7e240860b182e304c3228c0503261b4e013873704ce095c0c48541203a3032240c7870326322c24084cf8836432a240c7870e6e098439642c983261a5c27e8481082e3fdc16486d30a7112060c9905906cb264c3058966832718241b28f831f7209942e49167032629243c38afb0c161204568436586ca05b430484cf0676224413293191fc2178c8058e5100ae04f407c92af06fa4c6c141832d054e01d483f8a92899f064c3c38afb0c162b4457e83eb0826074a1f5cafd22d212221b2c60906ca3e0c7dc82650b92459c0c9878714922bec30583eb0903104c1d2c64115b10d960c98365132a24ec98c84ce86cb064c3c383a50c160fac24081930832104c37580270c1209941b2448183261e1c1d2860b07d645a424081930ccf2bf4244c63f14911206013860904ca15bc7f0812d09010fae013860915a20fac4b343a5804e182457d83eb13250d967f085e3025a0fe20c9c60903263e0c2e491670f0e0d946278a810c162fec209864118310d960c986090b92459c7c183650912182c1d286091f0617248b386670826077c97d8f828ccf18247c1840110a63012244c1930f0e18247c18401191e0d944298c66874b305c54c84130c8230da0efca870c82307a0c9c1df0f0e195c0c9834718ae31448c38dd10dbe0e5c2b5816d027e4c4c69941dfa3b6064e3c383650c12077c0c98c4f0c162fec3c6819c8327064c6379175147d064e33384890c121e34305925f004e2a4c1e4826122ce1d1c38a80730326055c18c92af03160e5c0f483a51e8a2fba3c6d3570826136c22780730ed912263058c050912304a3bac63d17ed1226304863f091229d2333cc670c121cb4244c26125f617a20efc78706ca077c6248c5718a2461c3ba41df8f0e1824244878d03be182c3b682610e8d12266478c950c16305c904863d26ae30da0efc3650f0e497c01386090f1a1e4403981df15260f240ab848922ce0e5c9574489874a31ac3338c82874b19146e841df80e6497c013860920fe104c8f28489079209242f081570cde19a41bd837d0506113c1d281df23d6042a3c8c60b181a301460986450a811e361b286091916319c640872d0c7a098461685e920fe1004608843b1fa91e1e30491c08efb0a1c87247758a8230f23a3c99512ce18f483f896c86cb1dd41b28e390eea1d1c1b282610ef3489c8ed876d932a133e31f892886cb18241b2907f0eea133c98c8a92899f18241b2907f0eea133c375c6eb15b1133e1b2860920fe1dd43a3819d232a04744b6863d1329116656c8afd08b22bca1b2c7750e8e133c01386090eda19bc2e586ff07f21d341b287030c1217a432b80570ef2259c5fd8ad1182e304c08e91891a951de63058afb0eef313c8e38a348edb18248b3876d0eeb1a5c01386090b923ee47c1871122ce47943a6843507ee0e023a3c15d004e1d1c133825705f51db6267872d0c161d9e609863f14e91d1e0ae86092236178a267c6090b8e0a1c267927d0e8d1d36133825700611d1e01386091bb2479413380308e870edc1bb474181fe47ca39bc6090bd11cc62e585cd0b651cb6645863f15211c7e206854c8e37171c41c462b8b8e1084315471987b616ea38ac073054d1c462e4927c8d6f1cbc4bc8d0f19b235b435b8d8c8e1f0ee40ad83768e133b6428a4705851a4392381c60923ca009c19d82651ca2178c1ad85cb0b664b3a37fc697257d1bd60fe928087d70cec1f546eb8c7a2bf2369c0f90276015436942c98c124acc01385e10cde173416446d3804e18242f485e308420fe20baccc51a6e05d46d346d18836405482746cf881a1782364c0270c1217a420683648d7b15dc8fc4223815e02fc111468f9d721fbc3c287e50ed60e749a08db71e71199e2bb84f10f52409c814810d028e3d32330c55d0d65197640584bf01f5091612286388c9b086487040fb89fe157c46c80fb0ab1164e282859324dd18c6055923a8c5b) (q (ReplayFast.packedGroup 6 0x1f943ad84870c7a1efe754810d1ea6282408c896c842f00d433f869d0fca1d6c56482171d511db68ab822d0f8246a492886490c96071c47b8f0e8e5b315c3e08c4e899f18fc913876d24822922243c7bf233e2c02240c6571c29075e31f8a6e819319b4240405fa14210e4664400b80be075c0058b3b128e2d149a589ca8017075c635800b090e00d47f884cf03ae1a743f2879f00be489c3968035099e1a743f187630f9e304c21480c88f9f1b4c549472d92c2425c4f8448783ae2bf402f87cf1676476c4a341d7806a075c7f884cf0d3a1f943cf872d090e017c5958b3d168e10a44a290971399075e396805f168e2cf44e681d722ea24b23e9ce35053d1cb624387cf1fe2002c3b3863f0e5a10a4543400b8f9e002c71e87e50f3e0e4c132835f247a43b23e7c00b00be04fc0908d368017017c2438975001630f2369c61f04ca41fa0ebd34b139905a60fa87ce801705a4005925282d3494c0b48cd503ae05d2323c63d1789017e02f8487806a121630f8e1282a7170c323882e82230b9c1778e351bad032663286d31321017e3ed84cf006a1a740a987fd00be1f94064875b0fc62aa45ac85c314a6159c20d8ebd25d62c42064cb57168a10a4594405f82a61ff43ed84cf006a1a743f2875b0222121431e805f019218fc52140c99e4e351c3f08249021a42dc4ad405f8222017c1108da703fa032202fc7db099e00d434e87e50eb6054c3fe8485090e18fc02f44878ac604440a987fd0fb6133c01a869d0fca1d6c24280350d3a18f4243872d0b8624ec4008802890f1a743f2875b20f22bec2148ae8890b2bf43e98f271a8e092408690b70c821212088c1110442369c1008f4a8223158c3ed84cf006a1a743f187fd090e04442e187ff083626ec401c7e50eb61f8c75e91d2822323dc4dc8a19123a3c9c0888d468fff054c5494487890e27ea398cfdf1f1a1cc23fec15304ca33b45498fdf0e631cc485b46d3a6b62eba243ca330852286a0a9c26102a6121c11093511b4e247c7a581d3040207d431e87e1163108064f982011459121e0a987db099e121c36987fd165610a45a347fd954e25144e492cb161d1b4e2b180350d3a1f943ad87fd06621ffc89986d320f218f475e8801883625b2369c2c513e621043698a3e8fff264c3f08a348ffb0b144318ac90da62c02243cafd16ba26543f08a38890b25ac3f08a0682a709843ed84cf006a1a740a9822126a2369c134840f0842121407d848716a627340fb8f4a890f1f8c3d387631e96121c0fb891b1d2608044f64269872642c422e85e70ce209a20a9c26119ca0e4c2b181530ff7103c21083b506ad054e1c990b108ba04e40a943498c3e0d223a3c61f0e8d1fd62ae88fc8e8314743a0464d8d861932233c56108cd1b3e2e586ce861301e418445bd8a0216f207bc0f71ae11c8639086368fe315849a2448599ca12123f0c67f26091f7e2b090fc8c331864908448399ca120a22ecce508b906ce84581b28f2318543c8411180820cc408847db806a185470947d7938607dc58f47d3924e268a3a8cca119891cfe02b8f78811f023c8ae4145864e090409c81448cbb0244176c2ef05da11de19082c2828b09743a891612046097414f8f3700ea42740568ae281f703ec23b80bf028a197236ac3210541171633a8eeb0a3a4b3a27cc3a32641121e4c68c5f17d22d4c9ad8baa85ff21e42438b3681770ed405d405b8a02016a13dc261064e0a9a088c1110ec60524345836904560bfc13d873f0d96171427c86d481770f3c015805a806b02ec01a444f8c7a2f321a4c4db089d02ee05d8349004e1824132874706b604b41e447c18c8a08b23dfd15b15f91d1e338833d067e0c0491a4349806a02ec304826520fe1d1c1a482be8e8f064c3df4349817600d413283490f821d1a1a4c41706911f0630480bb20fe38f43f2879f0f82067420088bc8e8f02ec01a860904ca10cc3a347cf8d423d143f283190e4a472c17742ab95020aac5c947c7939a28e44d289f30556277a0f1d10503c6062a368c26302664c9a22ac6c31e69113e2098454806b02ec01a86d10f8e105c30485670942113c9ab86d68f8f02ec36884170f83181405d46d18176182436887c11c7241fa3e0c6d10dd506e60c781b88da302ec3e093570da11f060c987bf1a8e067409182be8f7f2ccc31e8b5c8f7313c450e46d183261efa01ac7b90c121b4405d87b90c1241fc01a81931c721efe7d487bd8f7a18fc4d247bda44e18fc0918d4714b11ee601a8a928f6f048c81547b5934a29bc3d4ca9923c22a3a01ac0bb0f5200d23d8c391064e12c23d4d16907e6459201ac03526ae02ea01ac03501761e6e20b9168806b1ea401a894b032618241309167232e1e6c25d85a720a11ea64a586570176064c130916908020fcc5338447077a1ea40c987390dee1eae5c99095073a49d23d4cccf1c4a36fc6828e19007217b43e947a5983e18f4635479b854238d417347998036094c972471b949a293a087c10d021d133e33d84ce8a0705141ac44818ce60cfc7c340bb8c1212043cd83930175133e33e867f1685120638d86090902140c13084cf0bd1140e3b3871b0c161204304879904c217a420d83ea89031c6c304879b0f4a12045fd82610bd210044fe850306621e820acc15922351e963cd871b032618243058afb16b2313c13083310bd2) (ReplayFast.packedGroup 6 0x25405692e2846313541258231181d113e6368c7b0afe325a185c6c30a690b2e165830a86cf16cc1ac435da312305a1a4c4c918690c2e62f8c870afe4c22165d23f26164c22155c1e725ee03041e2426f86ae0d6402a8e5e84d30c2c32d42179baa17c470b4207823612020f5c73f06bd075e346861683a7187c20b8714820b0fe41d890bc80a3014485b40e1977a10a45e440519f1a106c2b39115235e0144000925b012602bc070847b1d19036623383b080872d2c7568f288017010c5ae80430016041406c8129240904160218105139a2cf48e38aa8838b3e3485b8fdf025e04d41fc41298726074a082c043240a002c24180d9a1a2010e0f58129008619fc005803503ae036434f87e50fde1dac3c28207020a2ed464a8e3705963ce2082c1050cfe00d434f87ef0f0a1f943cf876b134629fc5308399038a0f340c78197035a31e48158ee91509081e0948a9283d704a4021867f006a036434f87e50fde1dac3c28207175207ac5464207947207f48d58bb483d70e6471b82cb079504a6021867f01b200d434f87e503ae1dac1c987ef0f0a09ac09441d781b2010c57e8a39006a19fc34f87e50eb63aa43b5934d176904a68a58bb481b32fbc021c0430252075c06c9303040e085c2cf867f006a1a7c3f787850fc639043f287ad0f3e1dac29587c70c7e213490483a324a207ac8cf91570c9603540f686490c4e490c2798f21035a145a10bc67f006a1a7c3f2876b0555081e0eb867f025200d434f87ef0f0a1f943b5863f0f521f1a0ebc0d90086002c00181d3006a002c0b6804302520364981867f0d3e1f8c72082070a56075c4a5848683af19fc34f87ef0f0a1f8c3b18e410fca1d6c75491e7022e210451f83a324a207ac8cf8fe90c96075a103c52b142a19fc34f87ef0f0a1f8c3b18e410fca1d6c4688c5715ca0e8c92881eb233e3fa4325920103af192437d412983ae002c02180d90252000c0e9cce503a604cc096845d081a02ea0e9c26b06ba074c338922883a709ac672835d08fe19c48b841b99f3e140a094c04301b200d4981848481b32a4c021867f006a000c227869f0fca1fbc3b5878501b209ac8a5812881b319fc01a869f0fca1d6c02181b901b219fc01a869f0fca1d6c103907481b318f406c81d2840f043475481d28373113c71e87ef0f0a18f46148a091d5e0e8c61b4105826e106c3aa40438086041433f8207006a1a7c3f2879f0ed618fc9138a87134a40ac9a68a628087041402182070cfe00d434f87ef0f0a1f943cf876b072609ac8a58b93042e2e6a0a5c33f067a179c206841f0061041602182070016041409b814b0ac6106c294414b806a04dc134814b0c7e39e20a5c67f0d3e1f8c3b18339073246ac1b381e9028e061a082c043001604dc08287311f1a159c20d825b04de0002082c00b040e010c09b82690c7e18f453b899d235a297a06cc19d23ce2822021c1050912010c0dc81050016252c1a480d8820b06e4021814b040e00d40058bf90492041425692271bb2471c25444ad8826136c98686d70899041608291c70692252c254ca1d073f27f42148a34820b252c39640d995d22b442148afa8087052c1038035037212b4244847d058a19fc34f87ed0f861f943cf872513762bdc5748ae510c607f48fc902b1d0a46ac8698f450b4a04142548579008604541cf80d9014a1cf477b819f1f6112b60dc814b040e00d43de867f0d3e1f943f1872502d20b144a593570eee170c8e984ad238e1ee2256ca151892131c5fd41b98296074c31e819d238e28220a5c00b029610740e9414b8cfe00d434f87e50eb62fe47548249021a42dc0a584ad0b8637641f5414b8cfe081c01a869f0fca1d6c754810d17f2092485b803517f219fc34f87e50eb63aa402087e30ec60cc43f787850fda1f0c392863f0c7a1e945048c29029647e48c08eaf03fa15ac2ba856d073e169461180d910161cf40dc43a189ee474a0a5c3a102960d9a256cea9095a3afa267c26b19ca0e4c8768357081210641da44839f1a496c2ff441d9f1a106c82792190839081e0eb8bdf099e19fc01a869d0fca081c3cf8bd7042f40ac0868240840f002c09b820683e7106c0f9420784d218fc10b884b08361cc42de820721c509a62418ce504d609a47fe911508420ed2267c035090a2b2433f869d0fca1d6c7548c33021a092485b844e890b2b2433f869f0fca1d6c4f991e717ad0a8612c85e684fb0aa4656416991e23ecc420400b82d2002c5ae4111929609841738e350222187c150400b82d2481401a800b02d2133c00182c504c2252c24281110632384c6de829d052633146e780390456093439a8ef104fa451c33d86d8899f2c8c0b4c169099e00d44ca8a3909f23252267cbef02d319fc01a81691fe21a743f187ef1c821e1426787bf0c7e1db490447bf83ae133e00581691fe200d433f869d0fca1e7c26787cf0f8209942f387bf0e591f3e267800b006a19fc0b4869d0fca1e7c1328bd70f7e179c3e0c66f0ce219a465a8ffc8f7f100428d810d01923ff2267c16919ca002c00182650ff609a210bc63f14d505a60058169006a19fc34e87e50eb6133c01a867f0d3a1f943ad863f0c7a1efc5244169842e00d433f869d0fca1d6c005826100061f0433f81211d5226ec0b4893a8243048498989748f8300d433f869d042e002c4a587e31c82))) (q (q (ReplayFast.packedGroup 6 0xd6c28e809b0b6619d408986990fea066a08fc17b006e0e4c0a281ea80d305ec034800b0072075c01b83931529026e35886af026e39bc12e406984ca2272024c0bd12e614da01cc265006e1ac404d906700720d6c338814a807305ec1de8dd90072002c32b842f019100e61ab80391bb2043401b86b10136419c23e817b077a0e4c024812d0266017412780690dae45140378e6f035e1004094803123ca10bc364829d0af2047c29a4069806e026c6ec817b0d620e4c01c8357009204cc096824f20ce017414f8517253e05ac72c818a8093088466a8a130fe201a4397804900ea02b42e4819880d30ef42814039806e1abc777817b006e0e4c0f583571bb200dc08686b10136419c0bd83bd07263ee481e86090802107c2068579060e05b409680310452093c1c3817b068e36fc01c8ccf228a39bc14e8534807300e40344387806e1ac404d906706ae0e4c6ec903d083e10340bd810d1f7218242008579060e04b401885c9049e11f41de811f845236fc08f86d7053a34143998df4823f15b4089811f053d093e71a824e860f17241de8221142604f40cc8f0101f24a7c183852a86af1cc404d424f8d62093c23f8315095106be35888af0941026e217817b006e0e4c0d7809b06b60cfc19e86710cda19cc01b839306ab3ee430a903d1e020fa40cc804d05ff4a7c14f409b82f600dc1c9809b035f002c53e409b806e0d4c04d8fb90c2a172481e86990b89026e04d817b03e1044e06080af09520cb411e829e813700dc1c9817b1bb23ee40868609207a026c2008579026e24fc17f853b022606ba17fc163035d098e163855484bb42842df41d78d7e075a125c5870a65090662b918718a106e62ea81298cb20d5205dc0ad015e197a02dcb9f163a0e9c5868b6a806f016c131817b06ae408c12e82410ce60cbc336867111f604348b3894b099e3394876842f025218242a880bb08020fd41548e3504963f6491181b90c8612f405780bf09861744997853305de3dc414e803702f615e41de82ff089e146c3ce8769070e2de2227cbfd077e2ffa17fc55b05fe146c3d187ed24ae113a17fc2ff1b02357c2a18c41085230ea17fc2ff167215fc5a0424b84c60974094855120460cf4336867308ee092a0dcc1b91fb115e65fa87ab2436338434e457599a610f470f455b99a210f470e447b813a1c6c2148738854f11ec1534551a4ce0b9a23ccfa30fa506e691180bf098606e42ad426384c6412a1abc42f06ad11b6146860286af09941ab435f8c76121431a435786ae0cf4338866d0ce6016c1af8133025a11b41f48a9488db05ec00583e9a07a0f0c1c042018b7a157c29288d908da11e20d7c2211b4e33f46c181af04010c1e1f492770fae36ba0f5c00b1529016e447805b02f60ef4217826503d60c1c81e82038cae002c064cbf50236380a02dc0c900b6080c1ac405b8192158c098805b0aa214822b6ce1b087a333a2a8c78d1f79016e339805a8a6f16742dd40c9911e14dc7f680c9009209947bc40c982f60ef411080c90e5e24fc7a58dae819309bc0648cd48a6f09941af83570ce21e342f3453587d249dc58b452ba4ee0fa44a04525805a157c23988d88a0724fc2814517817a02ac19645038b2a25e470044f9a4263a3c15244d588e61cda0e8c1d11b0911be192846e83c716540f1449b88960a6c2264445851e384a1c7c11b1c610d56234863a80e301c415242a3a44215520f1c20b1c21036e2e780db03c50a262388fa082f709940bd420b98ba4b543ee856d18e1066615d84a882f739fc02c909f0e8d01660bd8059071e427c72382651fde06643368671067a082c14480490c56103c2f3428982fa14e212ac07f010a126a127d06700b905ee448909f02f6391c02c838f0ce619b419f8f870da202ec132838f049d05ee4488ff102f60c9412a817b064e0c9484f8059071e0a641af8e7f033219b419f833d0aa23e1c09984c7152509561328e7f05460cf4144417b84aa3fbc13280591cfe0a7c339866d067a40d40bd83dc84ab3fbc84f805909f201541aa825508a2111409684d489f31854153417b82f614e226ac6931969132667b85370061066e0cd9222893f06242924487881e14820f1cfa50c7501660f1838f00b2099473f835f213e1e3223dc5fb053d119e233898c80b301640a2c265207901661c781e304ca39fc1af8059109e1e3413290091cfd01660f18059028911be10f83dc86bb0d746094367876a0d9a233c4c912d908562b3849e83c7078c1c7826506be39fc338847b0cda427c19e820b042a0fd481e4215842a099473f867108f619b43398380842b0e3c132835f03c639fc338804908f619b431588a51cde0cfc33983270f6245dc1ee90471f46344c15582cb1c21083e2ca848683c7119c3688265114a427c73f83b5067a11ec26a829f03c60854107846f1e01135623d86d104ca39fc19f833d064e4a74263d03d07863d92237c4af050a3e9c23780c285bf0bd416f44ada21e3312254d2db0c6d121e1188e10890b0c4415d447f8c6e18e4042805c887337ac21c8cba88f70e3c132847b03d643aa23dc38f04ca427c36880bb049e2a4c73f866d0ce60e3c193824a88cf0e3c1328fef1ef2015c875445d9d0a2a1a1c2c51b244d087e05680bd043d078e0f183dc849f1034875406980d21cec127424b86be04cc094838505ce) (ReplayFast.packedGroup 6 0x1f943b587ef0f0a422c0188dd903361a6412180af24da3d7412f82ee86a7002c84580310312172434d8c91242e49b212fc3bd00161a6c0cd80bf0446069c23d8cdf04bd0cee6de8dcf1c163c24662424b891a4012088c3ed0221090e0a3800b055200dc81e841706320b6412183cb060a3d5c5644243828e002c01b903d082e0c14125832d0706090a125c9f3139a452c1824243860a0e340cb8b4d22962f8a0a3c00b1f72185401b800b207a10042e482650486051c1aa837c828f099492b87ed0f861f943cf8037001640f4200824306fa051c19d81f31d0a0cfc125833d0c820d4a19fc33f183d092e336867304950cf619e8a7a8487051c005903d0b9209947ef82430d46113e3f1819502a21344217cc3707fb190454c4243833604b4060824309510cee41b800a828f002c81e84010b9200dc132833b06fa051c1aac56106a9051e13292570fde1e1419d8037028e07cc0a887b5070f190450491c715b10df692b87e50f3e0df46e68a251a522bca1bed2570fca1d6c90d8c5715022cf45728bd7074630cc16986d886ab11ac8889223017612f40844147867600dc005903d0b92099492b87e30ec61f943cf840106aa07cc6e6815106f6161c29d814706fa19041c2ca491a5226921becc37179a3fa456c437b9846190454543558d36495c3f2879f08021a641aa867486b736f467e87331bd90d5e6278c3d08522fea1aac4ef0a2a07ca1a9ca091a522b6219fc1f30c82117217fc45705fd0cf64d28a8f14de1bd453a433b801617247ef83bd001640f48528dbd19fa37fc16a897a865b3edc1c6833915510c165cd8bb108522de217fc6431fb10b7e60b8c8723da30da16dc7ef0f0a1f943b58b51174e452c5f241ab8d3206aa166c8ab10450b063618660855b373400583a7074614545b684ef1fd509963048fb90069093e2ae8554832b0654531423d98e2287c5ce852d1691080e15b872080270fbc009865083e730643208a80832b19045c5418189c6382a0bec2a902f7115c7b2415194b219045994145821a01460f98050827b158c88a41398c123e0c01a405780ae2a5a02ecc29184638cc60f40379fe210bc01b403d876639a201bc037263200f454a803700ba04f41278697027104f602e803d0da60ab460a405f9c0e017c189413984ca1cc40a285c92116103420f862b06b619c41da8137883e179a098c6690cd6054417f405d806e4c6401e842f00ba29f2096c1990182066a089c28101db0a0c0cc40eb856e154204dd33122aa16fa02bc641186900f601e9319006d01262338966807b3fc4132817b006e221419d81931fc21ac4024809b0da61cc401e8e510bce4864961866f0cd2172c06682c10fbe04c4231828305260bfc1bd854f01f215541fc856b264a013c19e84a11dd2131407582cd24ee29c48ef8a6c807b099404d8731009200dc7f08057081a044c076815d263e00f4140819481db1004086819304e203b2089c265006e3f8404d873100ae04f407c86d302f6044c2ec92af1e9e3e448f7411384ca00dc7f0809b0e62015c19d813d01fe0124200810d032619d433b80ed8d3a1f943cf8384819b46bc0278ef90126126405783fc81372a4c024c265006e3f8408688850d621abc19d819306c205ec84581451f7220dc2e4840100ae0174398840d026e19dc34b804902da04b40948281048e0ae404d806f030205f414e86d706ee0e5c7e6904703ce02fc108865f09d61a743f2879f0a360334182912d142d026e15c828102260a7c32f809b01da0022024c05714261fc41af81990916124423280ad017a25cc0248075027104de02b86750c5649b409482811d9e08f4123850f01360b6c07686f080bb09947f0814500ae20dc02e8137025a47dc10184c680bb09947f08145106e172402b908b02f64b7c02e840f0b66066c057807502250336066833f1b8a0cb462740cd99d2342c67c8cf519c6033416f433f85aa0c1e5488a87085229d20d5ceeb0fb1065634b817b0ade4c8c0ae81952522114429e4139802a06ac09c424f867605ec991931f02ba0c1c141812d0a12469c08541398b2a1ada098c33b06fa3d1c127405d9fc204c409c805d1f121ac419d817b09fe14942d98281048e0ae417f837f06ee07942a7880a867b19bc17f92af0a9e3d242aa432d8bee373a094c05d025200c2183c56f067605ec991931f032a0a0402e82e484073924748929d04060dda17fd1a72522155213fc47f0106017497e803084bb039c14f40f381e6030a127c33b06f205ec7f08f3d047b0df4101d145053d07ae27f846b0fbe40120ebc4c3244506be77c849882d7002c963414ba51e1ae43bf86430ed644bc4114141a1aa11ac911413380ae013c986411f81da026a02dc7ab00b61bdc5fa4039809a01d201bc039006e1abc08f817b006e0e4c0f581410071047e31086aa81374a7c196403984ca10bc01c40699bde441201cc06902f60ef408f8203006e0e4c2e4803906b619cc336833d067e0d5201cc5c900d200e401b83930d621abc0bd809b1fb23d9491180bb1f0a392425e84c3053e39bc2dd409b80ae00dc1a9809b00d200e41c986b10d5e05ec1fa8423091604cc73785be82671724099814b0c6e08f415c829f1cae16fa0a5c4ab25b609fc12341338b923c0417f8198813701a401c803707261abc0bd85c9252e106c210840f076a)) (q (ReplayFast.packedGroup 6 0x1f943b5875b046210a45d88afb008628d2118cac913e6258c9658b72833b2e6c50e8ae9259625f2069c28101a5060e01f85c9012a422c81e840f08420ec485e8047082e00dc0ef8365030610a453c8b8715ae1a3c5e44183885243320b7cc2118c62f8460386f51441025604a827104ca1a7c3f2879f0ed600dc118819d008e00dc132903d08021454742866502de060c10e8a21238e2bb2118c265006e06740238037012a09c4132869f0fca1e7c3b5903d0802315c5eb8289142a2b949b08b4b035a3b02111cad50d7a26c210ec981073a0aa416641bd970218f45cc419b8c8e2f720c1c9d9028e2aca0b7cac3028e27aa04ec19b043a16342db84bd02dd025601b8265033a0274023803f0d36025401f81830b82099435187e50f3e099401b903d0802080c090908504bd060e01b8265030606760ce86eb028e0afa0c1c09d008e00fc34d8183012b1c442e4903d2116000c36286b30ad2141485d8341012a42cc17785930b220fb20c1c5c9207a05740018697037a1c8415a91a11cea4a44983409d952600dc04e903d0802099435187e50f3e0aec0f9409d906e08c412e903d080217247dc8047007e099404e869702ba060c3398ffb223e3dac411418382ba1a5c76790bb05260a540cd82230305097641b85c9207a099474191f70802066409680bd03463ba404e4231a07a1724200803f04ca044c93d809d84e21a743f2879f0139072e27e86ff01f71084207810481db1e5c802901307ea03ea023c047064e03b20c3c64f0c9a1e5c7ac418383060a7c1b585c4808f011c076839105ce0bbc7d19161053d05fe02d829e829f057488d4111853e3b1c0c140ed808e2a4a02ec21902ba061a02dc3dd02fe0dda023c89d008e00fc2e480ed207a103c8458421076242f420b805b006e09940cd814f01820c9c25482a904e21a743f287ad0ed607c40ca805d1f6e115c3838fd90c86044202ec2ad00b9053e01f85c901da40f4207908b08420ec485e827104ca016c34e87ed0f86011c0cd80af082e3d748bb814f08ae3f64321811105960b7a0a7c2710d3a1f943d6814f07fa01720a7c2710d3a1f8c720814f03d20f741cb82cb0d75053e138869d0fca1eb4165805d09da1904547411185963b72055c5951c22382c662843d0461011e01f85c901da40f4207908b08420ec402d8fb9006e13fc81b862d0abe13fc85e80ab253e0c9c14984a902221c3c02340ab815645dc7d1814f053e0dcc1ee40ab82260a7c08880ab114e44fa088c2a30a9e068c1bb802b076e066207cc1e5101503b681e88371bb247dc07c80ed064e172494f819881f3376441b85c9207a03e40e5917681f3044481e40eda07a20dc74191f71bb203b404a917681db40f441b8e8323ee03b402684c7090a09fa076c837007e40f42e48dd923ee03b414f405b8b9240f401f86c301f2158c20b84cb0d66376416d84ff0b12044c44a805b0b1616fc0d9825d09cd0b6e6ec903d0842422c20783b10ac61b0c35984cb0b923ee4089819b025a0b6c05f802b07a60dfc22a81b30c9d0b6e2b1811303360a7c057913f08aa12ec32742bb8242146a07cc6c3207a03e4193839105de053c1f340f98b9240f4845803f106e37648fb811301f204b2156c641060d0a265c98e851735097e5d18dcd1725090e31e8c9484071dd457241f1874a29220a3c12320e6456434e403f807e051c8bb8edf12960c9c23c41cb9eba02bc0cd41ab821a40120a3ca93006e40f40a38fb90c2a100413292570fca1e7c0f983870709051e7dc8615028e099422792568353130c7ec4147a07a17247dc861503360304254803704ca495c3f2876b055205440ca8cad0e0e0cb2088d1f70b9204b207cc19901f20c94026829e819f415488f929d07b902760f98e85067d016e1ec829f1cde148a023d005027600ac15d8e9108dd00fe0058dd9207a027420d847d028e10047dc85c904ca486c34e87e50ed61e7c074805b077a000c39082a91c6a011c01f84911fb2190c6e88110807f0b14177829d1b7633ec6e48cc3007e08ac0674047801640f40a387e31c821f943cf809d0836100401b87ab008e373469482db055a2a8a074c46b2222158491184c3017e03a2088c2db1b9a49c202dc00b207a100404e841b0d36016c0f840cf849a1bcc3e240a79e7e3dfa04ec00b006e051c41a903d022247dc06780a70a0a172474183450cea1a4c00183bd1f720254177829d05ba138c04e409580a6025405d827e8223051c0678003014e002c81e85c9211634e4207855f0aa20a2415b87870062072c08840f99d0647dc21182c709a9033e005903d028e1a6c01b8835019e47dc7418345080217241328dd90d321a8c33a87e509de1e7c28a8356813b37fc6628e0b087a0272067c0a7001640f42e481470d3600dc6ec86990c5a033c9369004819f157c27f834511b20adc1288471017616c45f340a7801640f40a38037106a033c74181a90b92029c6ec819b015e3d741de8dff20ba011a067c1470016172481e80cf0006080c69c908b081e00c434d83bd1f7237640cd80af017e3d740d382ef053a49e410e80f90d8a1acc28f8d17008e37fa07cd07501f24cda067c00b207a051c34d8037106a3ee42e480cf23ee3a0c1a286150355033e005903d081e033c17b800b207a051c132869b1f7220d42e48d39081e0adc1a982a90d3a) (ReplayFast.packedGroup 6 0x118c222813f0c3e09ec219828705020f1c28881d3082e160c27c81ff032611dc6648de11c0e0a2c01d8df101a2019c37186e70f121d5c203874508fa432468041ff9d4607fa222c463027e0a1c2338193088911de01f846f883617a2222c3850889119e233856321720a1c00a44679d460e140c0c2150301118e21382870502118c2b1846708d2099c2524469a16e00fa233c28708c6158c85c801488c70a1c7518385200a078c0c98445888a00fa22ec1931c25114617a8361053615f4691444f931e34da224cdf31baa385c5ad8e0e885f04fc213c1211a6d0cb6335832c88471ab4831441983260efa20ac61d0df103e62ca80f885430a840c4901c87ff1484207848c869317241fc85db0cb90c7e206841f0bb2153207cc20b01f10c2e00d826d083e024481e831e8543173415041898cde34e40c442bf857e0c2a08dc1e102350afe1309355064e459404882bf09660d2414f82cd07f2091a15fcedf05020a0c161811b8b920abc8b8871e8087252c34b8edf22ca046c15f804302ba0b3499c90590586172438882af00a6108c1e18507039a14f215fc261072a187c91982bf07fd010e08d832704c23b7c43884e3042a0984259828305020c9c76f88710086263c09f8d448237459476f809102360b3499c84150585046e8b2809104c20c9c9ab8edf10e2252c00184b305020a0c021898f1ef2046c20ac5c90e3e0aba021c26100860ffa1a4c697069110461638fea86171b0c1c883271dbe45947da830b0f323d741579294881712fc2dd43ff85863b7a1fec5630b46062424343eb8d461f943ad879f03e607c4090919287cf195405b43739342267c2bf89a686ab17241b9903c848f01ac01886cf081a05a614d85e680bb454c02b838702d201748a98a950373159436185c90e2204cc08981b90712488c1aa874d0682486412382f3053e0dfc245860f0b7d0f4e4c7813f02350e9626d841323f6397208dc11b0cae352a00ac6c32062015c54a841b243217240cc8323017a00541f843958b0620dc38884090e990e3e34a8619050e171c2b9432382261d0c0cc41ff952a04b62c188370b9210642098257079204b434a8287064504b6089812d03320b1c05e83b7064a0f940ed837681c3172425440498abe0122050c1c5030501261c2901301c2138c2ef8e2d01420122000c5c90836159c0e2921904ce062400081ff09190e260dc80310e9a107c81e4387850e171c30a8a56870b007c9a886df209d0e0e2e4911086fb1a44308877c86e747dc0cc4365881a107c1d84355877205841bb4353832e4be21a4c34325790cfe1918030867b4c5c2de41e1868207820edc1670545064601b819081f3195c1c740a189fe03e405085e50c62076c03a872e826702bc23284d7021102362088133011900ce1a0828104764154019432d8cde19cc2b940f982ce03e412943078c42236a02ec03700b90c16312875284a7157c1824215990a0d2460a40f5825e04d424680a3076203d20f0c25301e906be2b381af0429022e7eb911125e6344c31881e101150c1627f82a285ef3f5c23581cc85cf0a1c8e842df88d63a2c85a835f00363be216dc46504890b361a0933a857f0a0c36a42bb8b0200c2159c41508990ab694a916106f107fe205846907fd074604181fe811b3aac0468410839b075c31a41c9839207446a641c9839207346b242898b323c6c8e1427f8ad60e22069ccb701a642b2034c25f00d109c6001839480bb086402e88ff059201ac0a1425f80e6039c27341538d12054a00fc501003d09763618718810f1724043424388921c12032c19d00c908c606082b284471a0c3f940a18abe0284802421d9412051c60c41bd998248b4837419d810202142ab419b8d86435a0c1c03f129603820b7c81309fe109a070c03f113a2a4a069c6431219025633e867b11b9010e845903d0e2203ea01fc0d3012a00fc20b8604807f010c01b804701a6099404a803f02de30dc35187ef0f0a1fb43e187e31c821f943b5875b01c105be34d86c50d461f8c7208a9307d6000c9738c37186219146148cb7184500fe021803f008e034c13286a30fda1f0c04a816f20b218f412187a518261fa4641416f8d461fb43e1863d1826320c48f92808087025402184170b564072021c043006e00fc04a816901a60fac3d2842917ed010e0698243006e011c06982650d461f943f787850ed61d6c375863d17de28e40218bb481c3060c070816f0446066c99f80431409066e5c28f5b0ea5060e5e58a07184e008c5c4416f837a280c0218ad281c318f4070819a82d341640c840d381a600fc2e48095211640f42078421076242f41388265008e1a7c3f687c3082e05a40b78c170852323a0b4c0d3007e172404a908b207a103c21083b1217a09c413280470d3e1fbc3c287ed0f861f943b58725082e00dc0c182c5060a06740b4821d26c20e7479c833326920efc06a82f915ee16843a7419d97be2fa45df87e91799060e138869f0fda1f0c0ef833d0c8230a45e686bd1411034e01f85c9012a422c81e840f08420ec485e8271006e060c51f819d01a6168c580899925962ee20cec42f030700fc2e48095211640f42078421076242f41388265008e1a7c3f787850fca1dac3ad8417006e060c06985a3033a08c45688b79008627f2118c959157a2d9496589e4833b067434f87ef0f0a)))) (q (q (ReplayFast.packedGroup 6 0x16c260826880b709842f3848b0011014e13082ec8097012c66580a71a05012e97480a70bee33ca023d2d30eb23a743b48f2102fa3eda021c27d104500fe083834480670aa40bd854a80373dd425740158d121a045b14001806e422c000801b00290006000894b04c2422c00b80370086046c01f401b80020abc2e4883512964594029916704c20784751908b002e006c01883f7081a00fc0f1401b80020c9c453816d055e172476f82b507224594130908b002e0d840778157003611f4044808f051212440d380c31c1207246c18d631c22128c2a183ef08be05343868792803700b400082af22ca014c41a832704c2422c74180f501be3e8c08840018b92422c01b8001072a20dc1e4801504ae0d0c0ab82e70645000675185c92116005c01b8001002a1a5c388838700360e24037874d0a0e011c1c0401ba11600dc00080150e221a5c00d802f243200cc0828741084d000675185c92116005c02e83870226012c387801b0056095c1a092ad24320ae402d81a3000211c40748253013100060578093006e422c2ca80830076020400081431b7a417467e8e1105aa0dca040c5950101020e2ca8fd905b6165c040c03f0415016e17980f28097017400b83870b920c8c089819902ae056c1db8231253e0f940bf8b6f00b6068c21a82a3009501762e49339059a0e1c0cc4047a1160e241e48ea3002e0e1c037874d23320a3c01b908b002a0e1c0238377006e422c00a85c91ed20172037c03f0301017638885c90d2e00dc017801d0a0e31a402e836f00de02ac1f482990bbe025c1f28527084d01be2e4919922ce0e0202ec01d005e422c17d4047876e17240178c6903320dac0554017806e017400b8015008e0edc0c885c9072a0e1c15f84a903723e941aa401780ba011c01b8017004a04ec04082eb008e0edc037408180fe02041ea8d171085017602383b70f620174037c0b5010a020c7bb824480bb08643d8804707720edc361805d0162108c12280b70b76130c112806f1eee197c7d282a6816f091425e80c300de02ec06d82a6816301743d8804707720edc058842b048902c602383b905e6017410c87b1076e091426185b6813303441aa405d84321b0c02e84230b7e02640238375077201741b683fb02ae0dc41db84b90766097c3a6829e8133011c1dc805d0432108c36183b70b7e3b5421b405d8432011c1dc83b706560bcc21b84bf0b6d011e36185851f6a011c02e80b90432137c358832521160a1c0ad82f30132091421b840a813310ac26185ba80bb00dc00a8083004a02140588165255e18ea023c697008e4c1c29c40478522084c3618fb521160a0434b804707be0c941798465098202dc04c818300b9026614582d7129a12a202ec0370d863ed402e40478a9e3ba414882130d860a042c286b105a60a0c5b780471caa42ca036c13f0d6a070c69b404782be057414882130d8616147da819121160a0435883d905a60a0c1bf83410a9e3ba48a985b5008e01b48a18099089501b6094806d0565026601b813f2286026424d844d0306263c66e8d2708a234ba023c6c31f6a1a5c1f3828302ba161492c860902ba064401b86c31f6a422c0dc805d008e09241f542d388b610dc2da42918d863ed484582810b0a0f841ee86b1064a0a1c0b08437018612fc12e428786ee4abc9a7811282bb057410c8fdd03150a0634b86c31f6a0a04339867107010a063618fb50d2e0de47248f648417082c10a8e0c839b07342a9423b92963b7c8b2832704c211e2111c2d307a1074e4fe81d30446305411d818317ee19041308a748477088c60a828117f6051c1118c150502064c11d8b2a8503088c60a841b0272106c2b38223182a0a0481e8249260614a4602810d0cfa46c2140c8c104861d9a13dd19d1e51090e92d8189209d08ee5fd81230446351c60a42398aca16e2111c41516f2083c1de8c1716560e9c6ff420f8c3a39920c2c185267d074e01b8ad0837b14c495b400d9bda37fc6ef8cfd1b4e00346c141038472040a096c6750476041c21a40e7874e088a069c243212503467b282311f4902264a585c901d1017e3f287e30f5a390406940079f723e0c3118dad1fb212d46d5800719520a346cb82971b4217bc3ea8b21086610ec6d280e7037d001e2f6843f0c1a17b425a87cb0ef61e2c374842d000e40cc6cb828d051632a43fc8da080971d44107403b897a197a00ac0150076074c2174049a6aa00fa01dcea30c3e384c0c9838f040e20d40964015885e01242b190b90b3e00540c9803b065a0e1c13d828100be3cdc0258297238a340405680e7017636ac7d2844910460224189835c80bf00ec00a8193065a01242b190b9070e09ec1408dd306c20a9466482d71bc23b8c77886e101a206f468084d3050e017c1f842878ac602241ed8daa81a3034495a427b8ac611a401f827b2142106c79b8e5c8503177c80e427b853e00fc7ef80d187ae2532024c0150326012421740ab84c212ca024ce130c2a0e1401f84e304c20a6c02480aa802b00ec19680d11d4600540ffc13f089d0346751838701a1078e30a80d18302078c10385c9011500562b190b9070e005201dc28700760a541468fb901a24d5401f82871d46081a068c295051a3ee414882871d463cdc8b28e8f01a2384c943819314962a24532892b20e22a0a068cfb922ca3a8c23b8a948077) (q (ReplayFast.packedGroup 6 0x13c981816a809f01fc00184fd04c2014c210843101861acc293804f012d030e03f80c30d5a159c00292c680a7000c1308e9900a642f42e582c9020901fe0798053000642f42ee8e990395014e338916b0686014c03f80fa80a70d04061800300a5030e01b81110686030c08980e28187030c089c1110ce234e2061c1110ce24a5c0888341093e04441a08343006241d433880c302261a5c27e83c30c6a14e40b08f1a822713f485941118b9242f2079c0f31f1d042e27f8f5881ff142447040ed8852074a042c64f0c9a3d640c391b701d9007e2418567003e014420d81352026021207cc0370195033619e80cc81eb4d440c140f38d5a3bba069c0d3045d03be20b82a081bf159409940c389fe030a024cdd9009103667c68384819700fc57f40c98ca64b5a063c6850295030e0168200817f18748f286910b92422c3b28fb91f0602441be811301a20fd419f40b99e463ca405bc249021a3764234400584c200140c140b583263cb2058cc97073a2fc2010c021147902be2ae903e8157182c0e940a79fbe060a04cc47d0305025e8bb86c480bb105c3098f8280ab105c2b18bed00aa017204ac4ff1fcd024e063835081234a6c2f1408f8b96179a023c197008d022616a834e8103139495140438aea10ec21f8ccc807f02043338081160219e455c808315ca00fc57984f30112010c1d3839d15522b240c98f2d137607c43f281971e6215943d68547127615ac0cd40439602010c55484190c86023c7ec404396022ae475c8dd10fca190c3b58042810302045808091006a3cb43f18e41007e2bcc65b920315ee2ba400180928103024457e86270101024e048803f01261164040409389c21b0c2bd4091807e020c1578261129610041328afb217e1b6c101408f88ae02065808679157200fc579808315ca26ec0cb8f210f5e1ecc3f387730d3e3c7c04040898b9200fc579808315ca2bdc0448eb8810f08fc0c1403f807e021c0c1403f8106024457b808f08d60e0c32185c925e61584572886516020af4200841f081a0c145748505078205043a586930cea415401f4091811e02441c186430af502460478f9b15d20e0c2e492f3062215840418ae521720b7c7d2840104ca4462047cab9011e2aa419c803515fa2c0479683a70fca174c1df408f9602023c57b8afd01062ae401a86a30fca26ec24487ef0f0a1fb43e187e30f4e1e7c392856110ca19e40118ac90616036404883970752024c8f48ff30ad62ba480d8fdb031e04840db40938cf20d840418ae510c607dc0fd81ef12763f6c57484f1205615dc2a081150a5e168477d4091806a1a8c3f18e4115fa3c948c28ae90a0a40da047cafd01062ae401a86a30fca26ec244879f0ed6158429f8ae510c6167c85c8ac9160215ec7aa81c1073a1924325862903f207b41c584d924850226279805e810f09840f84083810607c4041803c810b46bc04991b5035d020e20d813916024c0c92f8ae908361a7c0428afd01061222042c7e31c821f943d682bd15e615fc27b920305fe1512041c865048502060c98aa880df058c79592390aa9005633d801480db373c2fb8216809b0fd402684472271019e33686a680bb04fc09d80ff0a41016e7dc846b01a100f613081828013064c8964005800a459c33486a504c23ee423785e9006e384c200803500b90016004861d129632349ab80050ac200f435940058c3a252c0048c8d26ae001401ec003182a10a4636400584c200f400480050b9a172430e894b09c23a641a4815901f100f630e800904c24d4401b81fe804b0b241fc4009929600142e4848112964d5c00285d90b920d74004829d0ea1002600285c90b9a19a4338826100120ba48b282ad0015002613081d1129600142e4935706ba176433486710cde02441fc87511e6e0a542c0800b07223ed481284b11dbe3b9c7378e61021500169ab826112963f7c2f38025007a001404384950cae12041ae8009052a12b2009c07d00250016012805b04c20ba42f3894b08fa0d6c67e8dbd1bda001411587bb0196373c3779161052a1b946628067095a122c911405d947a09dc5db405b84c2179c012803d0d62030402d82e900ba0b0c114847d06b501762328f671fb1016e13085e7092a009401e82e11fbe4d5c04380bf015e03044a5839103a210348b8861d00b644fc14a805d0776002c96d80c880bb02fc06083b1255a091c0ab926280b712b40e9404ba2de2bfa01ec6b3092e0bba012c2610bce3e4c190805b004a02d405f803d010201bc14e8fdf26ae00dc23e82c500961ac424e8e5b00da33f4662816d014d012e13085e70d66124c1498261053a017201ec03d05c61382012c08100b601bc7ec83290526098414e8321064e0c6401b861d1fbe18244a5847d058a020c1f68273004a01fc1588607121601fc005809506ee1a7c86187ef02da06343c2804b03d20f444564083a6ae09841948293053a020c275805d858a0172041c08100b601bc7ec829304c20a741938fdf0c3a252c01b856509c20b8c24e80831dea07941bb818b00160f4a041c565010201bc1308fdf006e0844036408180de0ca4149826126ae020404181d903ce08e427580088107020413083ed00fe075474c4081864e02fc79e406f84c20a4c14e832112960b1401d805d895a0cea02dc29304c2179c190894b091e1acc16c84a91296) (ReplayFast.packedGroup 6 0x2d48f2916707920b1c35786ad0ca6015433a84c90bfa018400d90511209006e01b8071054a006c03981a100de04fc95b406185820184038801b0b1606841274061823e241202ac5c921163ee404880b523ca0f2416380370d5a19b408381030142046c29c85c920321abc22980438b4e13a201fc8db00c200fc73186af015e1724845809123ca0b1c04584e303a61d9436086ad039a403402a80bf033224fc1de80ad00ea010a030c03f2116172404891e5058e1d9401b86c10d5e02bc3568fb904920c1c05f8e6303323c0405e929f05460a940c7807312a624ec49f8f12807f422c2e486c10d5e02bc356816d00f20f2418380bf00de00fc34680d324da018201fc6c10b921abc05791e5017e0ef40b6803f0eca066494f917f24ed01e60b6908b0b9202448f282c70eca074c73182f709c6336c03a80ad033100fe360803f1cc62faa030c22119450156239908b049500fe35685c9211602448f282c70bd6073423885eb0eca00fc32f8315040900fe2e4806d1c9218da011c3a30eb21d6c720877f22ae257c1e64009807e015463d802324ba00241de8b4d17460e646ff40558296025c030935300c2008c02a818304da096447483fd130901861bd8055083a261202ac023006e05b403081d300f201f40468055030501f603c814b23b6310a030c06100f301e463d4061944a052c08c931d007e07d48d987811e8a1a843f092cb259209243f287ed066a0cdc04c87250e2e05e40bb873300c2073c0da819f0e3a1c2c061842502a901e6512803f0046052c92e8c7d23ea2d32011cc73006e2bcc5d1833300122f8c51281fd18fa008c1ce81850e261dfc3ae8c5b021a048c3b5824904e2310c4c08ff505520b3c7a98a8b0842154201fcbe3001300246398087002e31e40ac820f18f600fc3198183049231f433c80870326132c03c403f98e60026043820f18f603f43f18e4118fa00240a691dd070e31da004c03f0b3e0b2c043820f18f6064c63e8edd00120c0c03e82c501fa1fb43e187e50ed619e401b8af3174628941998ec124d20eac8ef84ed0b4206b406b81270719053601f859f059501f60ab803702b601f40a6415b948e2bf201fc087000200fa0acc20f028231ea0abc001010d00fe1078c7b006e00fc043814d009e01f61078c7b18fa19e40438193006e01f412480cd030505361078c7b012f025c5124087841e31ec0a58b4d144a021c05bc26504923c9a043c331016e021c621414b806e2bca051c563014502de5fc80b72251052617a80fa8227099c08941458492019e01b806703e1043e0878a62820b092408241438ec60cc41d081490bea0da2055c609203202ac6274141806e00fa09dc69b0ef2032a066d359014e07142b384690836033209bc1471b9a289209ac1691f0504ce9038f82825f0a5c66d4105820a07c2094c63f1471046e0ce8262822b03f492b40f3a33e455c25b83a306621e143b086dd07960f346198e8701aa071c0794113826e060a088c6410439043e31f8bb4820b3c8c0ca40fd83261a8a07dc0eb1ac1016e02d870081ef016c07b40f380b6437a075c05b0d95038e02d86c6814b016c05240dd80b63c2a061c05b0d9900462f8860d0f1e1f2c0088ef1063902d630991c080d30864327864d097601a2019c7691d3a065c0198fb6814706241ff8522814319c4336829b08d9027630d84130bc219a43544097a38e310a043c12301b901f634f87e50eb601e41a8814500f901e634f87e50eb63c8c4ed8079172101f601a869f0fca1d6c7918ba10c7a2e0a03dc261009101e60918351263a3c4203bc2610141019e793815080b7019c04b805b11ce01dc796890e80ef00dc431806700f201f40c98265027221f41248261109a30cc320875911923a7420d80fa80b700dc03b809d012e019c03c807b00b623dc90d869f006a02ac44680eb010d016e03380a31e5a182401a807900f6252c6ec805b049245f40ca40a380f201ec44c80eb1bb1027604b8067016a243a04bc88d006e1f943b5915100ef00fc033c097116601dc033884c80ef00dc431807711e2242420a887d10823ecc39487830e4e3a540fe8223186501de04e890880cf030c484807900fa01dc07980e311da212447a80a311ae3c843d9872b1f7e06ec435810d0726019c1ac40a3921203cc07188f50d7e212406188ed00f201f403b8eef11ca13dc2a584a70f6607a439581bb021a028a071c9090eca038a07dcf2111a103ce42080970186242403c807d00ee03cc47688bb1f6607f439184a71d3a13cc27b854911ae23942b5918a81e701e403e80f31f661c8c74e8fcf0186239a079c0971165030e4878097116601e403d80c310823ecc39187691ffe2232061c909012e01e403b80c3106622a435f855d25a2221c42a91510ee21ca47df80f31141030e061888c81e706ac0dd40c380f201ec7ff87710e52242406180f310c61c0c47840f3921201e403b884111e23efc468925d200a043c43e40e39206025c071807900f622347ff88b281c701f403d876f0f9a45ec47b80e310c603cc44640e381c62422079c90900f201ec0ee80eb849245f2071c26b03b9030e35f88f08147158c87083f119220fcc2cb85b9034a0c2204ec61d1ced025e107890880a7000c376907508624c0c20780530b9201fc07e812f19ee0b7404e407fa116028c075803080a7))) (q (q (ReplayFast.packedGroup 6 0x144c201823301d603ec371809f05ea018c65d406580ba03f43f2879f0eb6050490485c900ca09241a586650a2a10042c181350ea2074a032d20921161724009805d01fa1f943cf8061830640f4200836500360234045405d98ae004c624922703e60004040802f97ae0e745c9402d967a02840a040138026050404c8f2d0fca1d6c016836118660924008402d8026026479687e50eb6025c02e8141014a00b4004802f00c240f2017c02f0b92044c845824904ae0d2c1a8832f066a0cdc09282e503be172405981d30036100c2008f83026a04cc14784390292373a017c151016601c2016c0a50026026479687e50eb6025c2e48113028200dc2ae80a70ad600b405480110492024a016c02f005a0192054c0970b92044c84583c1070e03a40ef40a7814a004c04c8f2d0fca1d6c04b85c90226422c02e81411dba190c888928b030609241a88123139a0f0450e40a580ba050400980991e5a1f943cf87b7012e27344d28111070e02cc1cf409980ba05040c980990143471c4e64099816e0502037c351024601ba04bc03500ba05040a3806f82522692009d209028201740098249237a28fa009c265207a004c200801b0011017662b806f17ae489c00b8011049200dc2e486790282024c3b087ef0d3e017405581f280bb19e40a0803700de2f5c91380170022092404987610fde1a7c09c80d10b921b0c04b805d0152086424584dc812f0264913406fa44e422c0508249030601bc81e83650b92044c04b82e51bb202641ab40a182824d045c9406f82820044124806e813302cc0f940978326050495882a923362e4a008c049002102568b084b280ab01ec02a408b9b9a145400484ef0115024e6198f230125024605c80ca811b42ec004408181fa1f8c720819308323b148c186430101021e2a98008810309fc004407d880a074a03cc12314b901d607e801080e72bac08c8a1e80e3384c038829b002101c60e980111c26177c3a8406f9e4e2cf2036c11d01e246ca02ec04d0022092401b805c80c3100400d405d8d36032c5b08f2723662cf408e8948805300bc01483fc80b74c5c09e405584c20042026c01104c203640a280108083138c22081d2803741346e640138b923ee400d81828023074c13280130b92029c34d8037019601045b0869f0fc61d8c3f787ed0f8639043f29129262604843cf85c9014e40f42008fb9030609940088a15026e006e30a80e88023099489485c9014e3ee40a38c5700362f5c30a85c9014e315c08687ad207a060c0748009002231242b2863301be1a1c22a804d2445010659e81471399004e07a82651bb2004c08a87eb0f92195c6288c4f18ae08d42fc40139bb209940c1847d006e486c34e87eb0f921f943e8869b0196051c51c89cd146a28fc1988bf92252170c0a986450bf244cc020811720da08ac27a84f30186004c3a4863f1e7618ba021c561001100fe33186790cfe0d2c555401b9a8e3c9c02083310f0a46a411683a30fee41a407992511d0e12dc17c81c70be609d406a80dd01ee3afa008c5711dae15c49628cb70bae401c8f683af075a1684266805b014a1e5477b8f031f9e151c31384fb08c1003632781e52121001e004801b1f06001c20b8409007e1abc35685c91f72422c0068637046e0c0402e82d700221b14030830d00aa0a94039806d027e010a02ac5c90122422c1da835900aa161c64f4043927234da008c5c9001a18dc7dc8f83000e102411b809100ba0b5c31a84710d5a422c36183dd00de49ac1e08f0100860bc42198e151c26373c25a801080df172431b8fb91f0608dc04882d707ba422c180811b193e040403090a9043d01862e4863700863ee202ec0071f7217240068637061e010e41a8fa4801b1ab42e48091211600348f282c71e0e0732006cf83000e010c01f86ad0b9202447dc908b017647948b382c701a2121482d8199017a4a7c18a82a500e601740308699025a155400682a280c3001c15280732116172404891e5058e1ab41bb81db02ce093c006c5af0019017684583c9006e105c2e480ff027e01740d881010a7501760de901a80ab17240488fb9211611d412d83b508860f3c1379214800f47940218095000e1ab42e480911f060f0c0e64007808602547c186ad00563a0c003855306c61552003c02b03a6010c3578fb9000e3c04146871119b6169c0404007a1161724048802d1f06010c741805500561ab4003902d0176197c1528075017a0ff43c3859a800f20c402a8f8300863a0c016802b012a172401f80912116001c35783670b0e163c802820d00da1a6422e8c8c800f172431b908b1f723e0c74181d30d5a138c362800100ba336c03691c5000e28d44c981f719010176016802b0f0e1a6493580ce80ab11c40d440438b9202447dc908b08d60e0c9798237058e075c7eb401b8012006c4a585c900ba015495986ad1f72422c3a680430d2649b47f2404380ba015404a86ad1f72010c8f2836301b5010e7dc85c90122017402a92b302de4794845874d01b611c404a803f0d5a010c936852280871abc356811b0086074c030806f0d8a49ac09783dc80df1ab408d81d30b1e16bc8028cdb00ea039486480ad1f4a0032030c6ad02621b0c155405d9f7211ac06d40558b923ee480680da803700242e48fb922ce006c300916d050a3e9200dc5c921163ee4048805d2032) (ReplayFast.packedGroup 6 0x22007c063005a00bc01b80cb0096003c02f801300921724199801f09e6065c01987230eb202240dd400f806e032c031802d00e200c400780488063252c03d402f809201bc01680370196012c402401f805202a2007c00f008e010a007c5c922e24b4c0238759013e1da431d82a9056e3edc0c7800f0142023c018401b803e006a011cea90d5e1ac40118050803300f418d801920ea3d4c01c4019a6060c6c017801900a6015a00cc31b005e0064362803704e21aca017c31b005e08ec02b403989c601dc70540198072147c2b38563007a00dc00c8040807300fc2b38038807f446c28f916a807b1e6c06c80398636015a017c4152606013c02b401f868e188c010801f0021009e0318047005900562608172801f024404b80a0801b036c6ec400b841e00340058012801b00dc10780cb004e005c2b2820f0072022c006803d008a1d643b18035001e0054040806f23921a2c3c8803e802b0054037400f801a1594361800f1f8a0132007c09f001d005600a8763008a4724345803f0286027c0534027805e002e005820f00c5002e107800b002e009a005c20f006e032c006800b0eb200f2005c20f001600dc065800d0d8600f4030805b1ce501863b483910ebe1ca4024835307c63b2a01dc00d00c60124062806e8073002c10786c30072159401d8fb507ba07a410d85ad021203e4030809f00250186006804d80c64b34024403d808a0d3201dc0390c66079c107803b078a0c5c1878823002500ee00b80128073083c02b86c3204a16a4739400b841e0c9c02b820f0076084c005832b064e00dc0458791231a18541d2813f007205d201dc20f00e20c9c00582f30192004a017c20f00ad002e107800b0c120c9c02f832523ca4a74070804c80170c940058563005e0c9c10780130ac60cac361839b00c23f641ed81bf0b7d00be816803b04b9002e1078081064a00dc006800b002e038409f8e351a76373c30f829d193602942fb8d35007634f2005c20f00150036107800d006e012a007c029010d0036006864f041e022c0869075006e158c2918025005e3842006c10d007a083c83a8563001a022c039821b042614a464880390cd619bc007817080e70434107800d01161b0c055400da0ea1934648800d021500be039857f005d02ae2b185290b7e16e47298208807b04345f6402f807a0464017408d804a023429140a9813e010c1af80a1010e00ac7a84009831e0022053c025010d029621e81d28013155400440a18ab2002204fc46b001102662388008812f11cc00440958b160022049c587001102462858008811f1434004408d8abe002202dc55d001100a62828008803b016c00e802880c31724099404d8c7e006a01fc04d00c20e9c01f404586660cc40224005800a08f2039c00500e5022e002899681070014058404b800a012a040c005191901ee002820680ef001410a4057800a015a010c005004101d60028f1680e30014485406f800a31b2036c00518c101ae0028bf080cf001461a4065800a28ba031c005147901860028b3e80bf001454b405d800a321202ac00516a901460028c96809b001462c4049800a2eda022c005162500fe0028b94807b00145814035800a2d7a017c005148100b60028c54804f18cc008401b800a324a009c0051529004600292c6801700141938a94800b00440028013009a0e6c0054013800a036407e87e50eb6006c009803c804b13fc004401381b20012008c01301fa1f943ad8011000a00dc34d80250012009c048810e804f004400980fd0fca1d6c00d81eb00090096008801301fa1f943ad801b0a7e00dc0028083004a09240098011000a00dc00080cc804b004400980fd0fca1d6c00d800506a204340008050803700dc082818280270044002804d0092092406c806680230154002879b00ee098476f8001012900160088013002201ec0e9800504c201d43f2879f0eb60b140a0811d00da0d347be8665066e14640228403049a038c39a4005802209841328005028225d40a38920800b0044130800500aa060c45b801b059a053c8b3831f22d5006e0088261003609940a08147143a0044130807b000a01d43f2879f0036074c02a88b71d0a10048b592190bd2023c334802480370044009c94b00aa004c00082410901004e62b8bd70022001435782610306099402a894b0cf200bc20c86d90c86090418c8fd9055e1244177401180260d8400882491e4e0502009c01b04ca099c12b82490026064c01a85c9004e05040168c491682295433c803f0696199435087e300be1904720800908222cba01fc01b03262d043b087ef1d7100b600d8139080200b43af87610f461fbc663402d8036099412481390802064c0a08037007e0d2c3328708803700b403080fd0fca006c124805d0eb601bc0a0401b8036060c2f386690092004c12a808f0bd248640e98037027600963a8806b052a0aea00dc05d1bb2019420088530036319c32b8e150c8a31aa00dc18300ba100400d80090ac203f43f2879f0a2a13bc9608365083e009485d4061802600b402e80fd0fca1e7c2e4908b00c200b402e80fd0fca1e7c3ad81410492018c038858280c70924016805d01fa1f943cf875b0282018c038c4012299018e0a0802d00ba019433c824903a646cc092811701fa1f9403685c90f3e1d6c3f18f83026a04cc1478dcf229a)) (q (ReplayFast.packedGroup 4 0x2002c20f0001000e30e8001806e003400080090016172469c800500e203bc2b1801d0006028c015825904a20adc03f863b0d5e005404c808d112a026c04a82e903664a7c11390e08007000c010400d80020024095800b8196000c00d80008013002402b4003800200440028013001e00040088025000a000c00c800b002e4074326806909160032009c00b0032193c04a8084802303e4008800500020064028857f00750046000801900dd003e00084cb000b000400c800f0022004c002806c802701440248011001e004c02a83a705fa0192009c0350a5a018a008c001002247fc0014011801e00440008025209d0046000801900ee0174024805100de039c01a400f870e000e00480030021002606c8000800700041cd808100020064076806e8003003c02b80370026003c000806b009200440288003006a031c03a805b0196007c025806f00460022001c00300de00dc00fc00f00a21a0c000804900d60e7400885c90196012c13d8f2905521d6484486368007003c0008049002217240168013000600a494680cb003e016c004c0090d65007e024806b00a2017413c80628003003c0088001001e019c0168035003e01f402c80cb06621e84031401f801e20d4008401381f2003c0248027002100260148063005a020c36280790126) (ReplayFast.packedGroup 2 0x12000432b8015001a000c6ff86fd1c2a17b47094001802a0034001800f001619a42f080130bc647940088009000e03440cc83f5018205cc0008dff000a11ea000c09d0001005620a800080270b44000401191b60002007c6ab0001003600283bc80171aa400040099cc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25483 : (runProg 6 (evenMask 217) (s25483,get4 s25483 0) p25483).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R (R (R (R Z6554 u28 28) u44 44) u92 92) u108 108)
  have u125 := (R (R (R (R Z6556 u28 28) u44 44) u92 92) u108 108)
  have u35 := (R (R (R (R (R Z7750 u28 28) u44 44) u92 92) u99 99) u108 108)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s25483 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z777,(R Z5002 u78 78),Z777,Z777⟩,⟨Z1712,Z5672,Z1712,Z1712⟩,⟨(R Z2662 u99 99),(R (R Z7738 u28 28) u92 92),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4364,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5274 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,(R (R Z5844 u56 56) u120 120),Z1928,Z1928⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4710 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R (R Z6999 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3390⟩,⟨⟨Z583,Z4876,Z583,Z583⟩,⟨Z1393,(R Z5533 u93 93),Z1393,Z1393⟩,⟨Z2415,(R (R Z7353 u28 28) u92 92),Z2415,Z2415⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z807 u78 78),(R (R Z5028 u78 78) u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u114 Z1758 114),(R Z5724 u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u84 Z2712 84),(R (R Z7791 u44 44) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z314 7),Z4431,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5317,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1976 u118 118),(R (R Z6754 u28 28) u92 92),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z458,(R (R (R Z4748 u56 56) u78 78) u120 120),Z458,Z458⟩,⟨(R u84 Z1209 84),Z5438,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7078 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3447⟩,⟨⟨Z638,(R Z4929 u78 78),Z638,Z638⟩,⟨Z1559,(R Z5562 u93 93),Z1559,Z1559⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7434 u28 28) u92 92),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4111 u56 56) u78 78) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R (R Z5056 u78 78) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,Z5763,Z1831,Z1831⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u71 Z332 71),(R (R Z4504 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1074 u93 93),Z5342,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2019 71),Z6838,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3303 126)⟩,⟨⟨Z490,Z4800,Z490,Z490⟩,⟨(R u121 Z1276 121),(R Z5472 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2308,(R (R Z7148 u44 44) u108 108),Z2308,Z2308⟩,Z3501⟩,⟨⟨(R u7 Z707 7),(R (R Z4952 u78 78) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5597 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2507,(R (R Z7553 u44 44) u108 108),Z2507,Z2507⟩,Z3760⟩⟩,⟨⟨⟨Z156,Z4288,Z156,Z156⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z5231 u93 93),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1894,Z5800,Z1894,Z1894⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z364 71),Z4614,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1110,Z5375,Z1110,Z1110⟩,⟨Z2074,(R (R Z6897 u44 44) u108 108),Z2074,Z2074⟩,Z3351⟩,⟨⟨Z538,Z4834,Z538,Z538⟩,⟨Z1341,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1341,Z1341⟩,⟨(R u126 Z2382 126),(R (R Z7252 u28 28) u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3570⟩,⟨⟨(R u71 Z746 71),(R (R Z4977 u78 78) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u92 92),(R Z5624 u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R Z7650 u28 28) u92 92),(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3939,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z782,(R (R (R Z5009 u56 56) u78 78) u120 120),Z782,Z782⟩,⟨(R u114 Z1741 114),Z5680,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2666,(R (R (R (R Z7755 u28 28) u44 44) u92 92) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z268,(R Z4374 u93 93),Z268,Z268⟩,⟨Z969,Z5283,Z969,Z969⟩,⟨(R u54 Z1940 54),(R Z5852 u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z4723 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1163 71),(R Z5420 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2125 121),Z7026,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3424⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R Z4882 u127 127),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5538 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2429,(R (R Z7384 u44 44) u108 108),Z2429,Z2429⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4046 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z5037 u78 78),Z811,Z811⟩,⟨(R u35 Z1773 35),(R (R Z5735 u56 56) u120 120),(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u54 Z2723 54),(R (R Z7833 u44 44) u108 108),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 Z319 71),Z4443,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1023,(R (R Z5324 u56 56) u120 120),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R (R Z6783 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3121 u92 92) u108 108) u122 122)⟩,⟨⟨Z462,(R (R Z4781 u56 56) u120 120),Z462,Z462⟩,⟨(R u84 Z1220 84),Z5450,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2188 u108 108) u122 122),Z7098,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3456⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4937 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1568,(R Z5568 u93 93),Z1568,Z1568⟩,⟨Z2484,(R (R Z7450 u28 28) u92 92),Z2484,Z2484⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4119 u78 78) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R (R Z5205 u56 56) u120 120),Z864,Z864⟩,⟨Z1860,(R (R Z5771 u56 56) u120 120),Z1860,Z1860⟩,Z2839⟩,⟨⟨(R u7 Z336 7),(R (R Z4543 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,(R (R Z5349 u56 56) u120 120),Z1079,Z1079⟩,⟨Z2041,(R (R Z6846 u28 28) u92 92),Z2041,Z2041⟩,Z3318⟩,⟨⟨Z503,(R (R Z4810 u56 56) u120 120),Z503,Z503⟩,⟨Z1296,Z5479,Z1296,Z1296⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7168 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R u7 Z716 7),(R Z4961 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5603,Z1614,Z1614⟩,⟨(R u121 (R u114 Z2538 114) 121),(R (R Z7588 u28 28) u92 92),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4310 u127 127),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨Z907,Z5235,Z907,Z907⟩,⟨Z1903,(R Z5810 u127 127),Z1903,Z1903⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4640 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1125 u118 118),(R (R Z5387 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2080 u120 120),(R (R Z6928 u44 44) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3359⟩,⟨⟨Z544,Z4852,Z544,Z544⟩,⟨(R Z1365 u28 28),(R Z5511 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2396 u78 78),(R (R Z7279 u44 44) u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3589⟩,⟨⟨Z758,(R Z4981 u78 78),Z758,Z758⟩,⟨Z1659,(R (R Z5635 u56 56) u120 120),Z1659,Z1659⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R Z7683 u44 44) u108 108),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3986,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z791,(R Z5014 u78 78),Z791,Z791⟩,⟨Z1749,(R (R Z5699 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u114 Z2694 114),(R (R (R (R Z7763 u28 28) u44 44) u92 92) u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z292,(R Z4414 u93 93),Z292,Z292⟩,⟨(R u84 Z1002 84),(R (R Z5304 u56 56) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1957,(R Z5868 u127 127),Z1957,Z1957⟩,(R u121 Z3048 121)⟩,⟨⟨Z443,(R Z4730 u127 127),Z443,Z443⟩,⟨(R u71 Z1171 71),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R (R Z7032 u44 44) u108 108),Z2136,Z2136⟩,Z3430⟩,⟨⟨Z602,Z4894,Z602,Z602⟩,⟨(R u126 Z1541 126),(R Z5543 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2438,(R (R Z7394 u44 44) u108 108),Z2438,Z2438⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4070 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R (R Z5041 u78 78) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u35 (R Z1791 u3 3) 35),(R (R Z5747 u56 56) u120 120),(R u35 (R Z1791 u3 3) 35),(R u35 (R Z1791 u3 3) 35)⟩,⟨Z2758,(R (R Z7850 u44 44) u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4458 u56 56) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,(R Z5330 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z6800,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3209 126)⟩,⟨⟨Z476,Z4786,Z476,Z476⟩,⟨(R u57 Z1239 57),Z5460,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2234,(R (R Z7124 u44 44) u108 108),Z2234,Z2234⟩,Z3471⟩,⟨⟨Z657,(R Z4941 u78 78),Z657,Z657⟩,⟨Z1574,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1574,Z1574⟩,⟨Z2495,(R (R Z7464 u44 44) u108 108),Z2495,Z2495⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4254,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z890 u20 20) u50 50),Z5210,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5783 u56 56) u120 120),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,(R Z2850 u56 56)⟩,⟨⟨(R u7 Z340 7),(R (R Z4579 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,(R (R Z5360 u56 56) u120 120),Z1088,Z1088⟩,⟨(R Z2054 u56 56),Z6853,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3325⟩,⟨⟨(R Z517 u3 3),(R Z4822 u93 93),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5487 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R (R Z7192 u28 28) u92 92),Z2336,Z2336⟩,Z3546⟩,⟨⟨(R u7 Z723 7),(R (R Z4965 u78 78) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5609,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R (R Z7594 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3803⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4318,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z917,(R Z5246 u127 127),Z917,Z917⟩,⟨Z1911,(R Z5816 u127 127),Z1911,Z1911⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4663 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1129,Z5392,Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R (R Z6955 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3376⟩,⟨⟨Z548,Z4860,Z548,Z548⟩,⟨Z1384,(R Z5517 u93 93),Z1384,Z1384⟩,⟨Z2404,Z7298,Z2404,Z2404⟩,Z3595⟩,⟨⟨Z764,(R Z4987 u78 78),Z764,Z764⟩,⟨(R u35 (R u1 Z1674 1) 35),(R (R Z5650 u56 56) u120 120),(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨(R u35 Z2623 35),(R (R Z7695 u28 28) u92 92),(R u35 Z2623 35),(R u35 Z2623 35)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z803,(R Z5024 u78 78),Z803,Z803⟩,⟨(R u114 Z1754 114),(R (R Z5714 u56 56) u120 120),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u84 Z2702 84),(R (R Z7783 u44 44) u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4419 u93 93) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z1009 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1971 u118 118),(R (R Z6727 u44 44) u108 108),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R Z3069 u127 127)⟩,⟨⟨Z452,(R Z4740 u78 78),Z452,Z452⟩,⟨Z1182,Z5432,Z1182,Z1182⟩,⟨(R (R Z2160 u44 44) u58 58),Z7059,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3439⟩,⟨⟨Z615,(R (R (R Z4902 u56 56) u120 120) u127 127),Z615,Z615⟩,⟨Z1554,(R Z5555 u93 93),Z1554,Z1554⟩,⟨(R Z2451 u127 127),(R (R Z7419 u44 44) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4084 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5051 u56 56) u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u35 Z1822 35),(R Z5752 u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z328 71),(R Z4466 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1062,(R (R (R Z5337 u56 56) u93 93) u120 120),Z1062,Z1062⟩,⟨(R u71 Z2007 71),(R (R Z6819 u28 28) u92 92),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z486,Z4794,Z486,Z486⟩,⟨(R u57 Z1248 57),Z5465,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z7134 u28 28) u92 92),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3491⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4947 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1585,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1585,Z1585⟩,⟨(R Z2503 u108 108),(R (R Z7518 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4274,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u114 Z897 114),(R (R Z5219 u56 56) u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1879,(R Z5788 u127 127),Z1879,Z1879⟩,(R (R Z2873 u120 120) u127 127)⟩,⟨⟨(R u7 Z344 7),Z4590,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1104,(R (R Z5370 u56 56) u120 120),Z1104,Z1104⟩,⟨Z2061,(R (R Z6878 u44 44) u108 108),Z2061,Z2061⟩,Z3333⟩,⟨⟨Z523,Z4826,Z523,Z523⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z5500 u56 56) u120 120),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R Z2346 u125 125),(R (R Z7234 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3563⟩,⟨⟨(R u71 Z739 71),(R (R Z4970 u78 78) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1646,Z5615,Z1646,Z1646⟩,⟨(R u114 Z2589 114),(R (R Z7627 u44 44) u108 108),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4336,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z938 u3 3) u20 20),Z5263,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z1921,(R (R Z5832 u56 56) u120 120),Z1921,Z1921⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4700 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),(R Z5402 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2097 57),(R (R Z6988 u44 44) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3384⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4868,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1389 u92 92),(R (R (R Z5529 u56 56) u93 93) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2408,(R (R Z7328 u44 44) u108 108),Z2408,Z2408⟩,Z3611⟩,⟨⟨Z772,(R Z4995 u78 78),Z772,Z772⟩,⟨(R u65 Z1695 65),Z5665,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,(R (R Z7719 u44 44) u108 108),Z2635,Z2635⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z778,(R Z5003 u78 78),Z778,Z778⟩,⟨Z1714,Z5673,Z1714,Z1714⟩,⟨(R Z2663 u99 99),(R (R Z7740 u28 28) u92 92),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4366 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z948 84),Z5275,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u54 Z1930 54),(R (R Z5847 u56 56) u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4711 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1149 7),(R Z5417 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R (R Z7000 u28 28) u92 92),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3413⟩,⟨⟨(R Z593 u92 92),Z4879,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1459,(R Z5534 u93 93),Z1459,Z1459⟩,⟨Z2420,(R (R (R (R Z7358 u28 28) u44 44) u92 92) u108 108),Z2420,Z2420⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z808 u78 78),(R Z5029 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1760,(R (R Z5729 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2719,(R (R Z7792 u44 44) u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),Z4432,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5319,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1977,(R (R Z6760 u44 44) u108 108),Z1977,Z1977⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z459,(R (R Z4750 u78 78) u127 127),Z459,Z459⟩,⟨Z1210,(R (R Z5440 u56 56) u120 120),Z1210,Z1210⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z7085 u28 28) u92 92),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3451⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4933 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1560,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1560,Z1560⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7444 u28 28) u92 92),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4112 u56 56) u78 78) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z5195,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1837,(R (R Z5765 u56 56) u120 120),Z1837,Z1837⟩,Z2825⟩,⟨⟨(R u71 Z333 71),Z4506,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1075 u93 93),Z5343,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2023 71),(R (R Z6839 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z491 u78 78),Z4802,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1277 121),Z5476,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R (R Z7159 u44 44) u108 108),Z2310,Z2310⟩,Z3505⟩,⟨⟨(R u7 Z710 7),(R Z4953 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u127 127),Z5598,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2518 57),(R (R Z7561 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z4303 u56 56) u120 120),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R u84 Z904 84),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1899,(R Z5801 u127 127),Z1899,Z1899⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z365 71),(R Z4618 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1116,Z5377,Z1116,Z1116⟩,⟨(R Z2077 u120 120),(R (R Z6913 u44 44) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3352⟩,⟨⟨Z540,(R (R Z4835 u56 56) u120 120),Z540,Z540⟩,⟨Z1358,(R Z5508 u127 127),Z1358,Z1358⟩,⟨(R u126 Z2386 126),(R (R (R (R Z7253 u28 28) u44 44) u92 92) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3572⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1656,(R (R Z5629 u56 56) u120 120),Z1656,Z1656⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R Z7656 u44 44) u108 108),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3974 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z783,(R Z5010 u78 78),Z783,Z783⟩,⟨Z1743,(R Z5686 u127 127),Z1743,Z1743⟩,⟨Z2674,(R (R (R (R Z7759 u28 28) u44 44) u92 92) u108 108),Z2674,Z2674⟩⟩,⟨⟨Z269,(R Z4386 u93 93),Z269,Z269⟩,⟨(R u84 Z997 84),(R (R Z5289 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1951,(R (R Z5863 u56 56) u120 120),Z1951,Z1951⟩,(R u57 Z3034 57)⟩,⟨⟨Z436,(R (R Z4724 u56 56) u120 120),Z436,Z436⟩,⟨(R u71 Z1165 71),(R Z5421 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R (R Z7027 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3425⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4885,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5539 u56 56) u93 93) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2431,(R (R Z7388 u44 44) u108 108),Z2431,Z2431⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4058 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z5038 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 (R Z1787 u3 3) 35),Z5736,(R u35 (R Z1787 u3 3) 35),(R u35 (R Z1787 u3 3) 35)⟩,⟨(R u54 Z2729 54),(R (R Z7839 u44 44) u108 108),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u71 Z320 71),Z4450,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1032,(R Z5326 u127 127),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R (R Z6789 u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3123 u92 92) u108 108) u122 122)⟩,⟨⟨Z463,Z4782,Z463,Z463⟩,⟨(R u84 Z1225 84),(R (R Z5451 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2189,(R (R Z7103 u44 44) u108 108),Z2189,Z2189⟩,Z3458⟩,⟨⟨(R Z651 u93 93),(R (R Z4938 u78 78) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1569,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1569,Z1569⟩,⟨Z2488,(R (R Z7451 u28 28) u92 92),Z2488,Z2488⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4204,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z885 u20 20),Z5206,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5772,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,Z2840⟩,⟨⟨(R u7 Z337 7),(R (R Z4544 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u54 Z1080 54),Z5350,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2045,(R (R Z6847 u28 28) u92 92),Z2045,Z2045⟩,Z3319⟩,⟨⟨Z512,(R Z4812 u127 127),Z512,Z512⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5480 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7169 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R u7 Z719 7),(R Z4962 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5604,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z7591 u28 28) u92 92),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3793⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4311 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u114 Z908 114),Z5236,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1905,(R (R Z5811 u56 56) u120 120),Z1905,Z1905⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z369 71),(R Z4646 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1126 u118 118),Z5388,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2081 u120 120),(R (R Z6936 u28 28) u92 92),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3372⟩,⟨⟨Z545,Z4855,Z545,Z545⟩,⟨Z1378,(R Z5512 u93 93),Z1378,Z1378⟩,⟨Z2401,(R (R Z7283 u44 44) u108 108),Z2401,Z2401⟩,Z3591⟩,⟨⟨Z759,(R Z4982 u78 78),Z759,Z759⟩,⟨(R u35 (R u1 Z1663 1) 35),(R (R Z5644 u56 56) u120 120),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2613,(R (R Z7689 u28 28) u92 92),Z2613,Z2613⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3988,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z794,(R Z5016 u78 78),Z794,Z794⟩,⟨(R u114 Z1750 114),(R (R Z5702 u56 56) u120 120),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2695 114),(R (R (R (R Z7764 u28 28) u44 44) u92 92) u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4415 u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1003 84),(R (R Z5307 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1961,(R (R Z5869 u56 56) u120 120),Z1961,Z1961⟩,(R u121 Z3058 121)⟩,⟨⟨Z446,(R Z4735 u78 78),Z446,Z446⟩,⟨(R u71 Z1172 71),(R Z5429 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R (R Z7043 u28 28) u92 92),Z2145,Z2145⟩,Z3433⟩,⟨⟨Z603,(R (R Z4895 u56 56) u120 120),Z603,Z603⟩,⟨(R u126 Z1544 126),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2440,(R (R Z7401 u28 28) u92 92),Z2440,Z2440⟩,Z3666⟩⟩,⟨⟨⟨Z35,(R Z4071 u78 78),Z35,Z35⟩,⟨(R u1 Z825 1),(R Z5047 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,Z5748,Z1818,Z1818⟩,Z2761⟩,⟨⟨(R u71 Z325 71),(R (R Z4459 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1049,(R Z5331 u93 93),Z1049,Z1049⟩,⟨(R u35 (R u7 Z1995 7) 35),Z6805,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z480,Z4789,Z480,Z480⟩,⟨(R u57 Z1242 57),(R (R Z5461 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z7128 u28 28) u92 92),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3472⟩,⟨⟨Z663,(R Z4942 u78 78),Z663,Z663⟩,⟨Z1578,(R (R Z5580 u93 93) u127 127),Z1578,Z1578⟩,⟨Z2500,(R (R Z7475 u44 44) u108 108),Z2500,Z2500⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4262,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z891 84),Z5211,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5785 u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,Z2863⟩,⟨⟨(R u7 Z341 7),Z4582,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u54 Z1089 54),Z5364,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z2055 u56 56),Z6854,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3326⟩,⟨⟨(R Z518 u3 3),(R (R (R Z4823 u56 56) u93 93) u120 120),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1320,(R (R Z5491 u56 56) u120 120),Z1320,Z1320⟩,⟨(R Z2342 u125 125),(R (R Z7198 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3547⟩,⟨⟨(R u7 Z725 7),(R (R Z4966 u78 78) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1634,Z5610,Z1634,Z1634⟩,⟨(R u121 Z2548 121),(R (R Z7595 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3806⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4322,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z928,Z5249,Z928,Z928⟩,⟨Z1914,(R (R Z5820 u56 56) u120 120),Z1914,Z1914⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z392 1),(R Z4670 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1132 7),(R (R Z5394 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R (R Z6961 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3378⟩,⟨⟨Z551,Z4863,Z551,Z551⟩,⟨Z1385,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1385,Z1385⟩,⟨Z2405,(R (R Z7303 u44 44) u108 108),Z2405,Z2405⟩,Z3596⟩,⟨⟨Z768,(R (R (R Z4988 u56 56) u78 78) u120 120),Z768,Z768⟩,⟨(R u35 (R u1 Z1675 1) 35),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u35 (R u1 Z1675 1) 35),(R u35 (R u1 Z1675 1) 35)⟩,⟨Z2626,(R (R Z7696 u28 28) u92 92),Z2626,Z2626⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4002,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z804,(R Z5025 u78 78),Z804,Z804⟩,⟨(R u114 Z1755 114),Z5715,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2706 114),(R (R Z7787 u44 44) u108 108),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4420 u93 93) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z1012 84),(R Z5313 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1973 u118 118),(R (R Z6738 u28 28) u92 92),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3071⟩,⟨⟨Z453,(R Z4742 u78 78),Z453,Z453⟩,⟨(R Z1203 u20 20),Z5433,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7064 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3443⟩,⟨⟨Z620,(R Z4925 u78 78),Z620,Z620⟩,⟨Z1556,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1556,Z1556⟩,⟨(R Z2452 u127 127),Z7420,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4086 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R (R Z5053 u78 78) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u35 Z1824 35),Z5753,(R u35 Z1824 35),(R u35 Z1824 35)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z329 71),(R Z4467 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1070 u93 93),(R (R Z5339 u93 93) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2012 71),(R (R Z6829 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z487 u78 78),(R (R Z4796 u56 56) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1265 121),Z5469,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z7135 u28 28) u92 92),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3495⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4949 u56 56) u78 78) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1600 u93 93),(R (R Z5586 u93 93) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2504,(R (R Z7522 u28 28) u92 92),Z2504,Z2504⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4276,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z899 114),(R Z5221 u127 127),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1882,(R (R Z5793 u56 56) u120 120),Z1882,Z1882⟩,(R Z2874 u120 120)⟩,⟨⟨(R u71 Z361 71),Z4602,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1105,Z5371,Z1105,Z1105⟩,⟨Z2067,(R (R Z6879 u44 44) u108 108),Z2067,Z2067⟩,Z3337⟩,⟨⟨Z525,Z4827,Z525,Z525⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5502 u127 127),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z2347 u125 125),(R (R Z7244 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3564⟩,⟨⟨(R u71 Z740 71),(R (R Z4971 u78 78) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1652,(R Z5616 u127 127),Z1652,Z1652⟩,⟨(R u114 Z2590 114),(R (R Z7639 u44 44) u108 108),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4338,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z5265 u56 56) u120 120),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1923,(R (R Z5835 u56 56) u120 120),Z1923,Z1923⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z418 65),Z4702,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R (R Z5409 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R (R Z6992 u28 28) u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3385⟩,⟨⟨Z573,Z4869,Z573,Z573⟩,⟨(R Z1390 u92 92),(R Z5530 u93 93),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2409,(R (R Z7333 u28 28) u92 92),Z2409,Z2409⟩,Z3613⟩,⟨⟨Z773,(R Z4998 u78 78),Z773,Z773⟩,⟨(R u65 Z1703 65),(R (R Z5669 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2646,(R (R Z7723 u44 44) u108 108),Z2646,Z2646⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3899 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z779,(R Z5005 u78 78),Z779,Z779⟩,⟨Z1723,(R (R Z5677 u56 56) u120 120),Z1723,Z1723⟩,⟨(R Z2664 u99 99),(R (R (R (R Z7744 u28 28) u44 44) u92 92) u108 108),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4370 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z950 84),Z5281,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u54 Z1934 54),(R (R Z5850 u56 56) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4712 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R Z5418 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2121 121),(R (R Z7005 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3415⟩,⟨⟨(R Z594 u108 108),(R (R Z4880 u56 56) u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1461,(R Z5535 u93 93),Z1461,Z1461⟩,⟨Z2423,(R (R Z7359 u28 28) u92 92),Z2423,Z2423⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4030,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z809,(R (R (R Z5033 u56 56) u78 78) u120 120),Z809,Z809⟩,⟨(R u35 Z1767 35),(R Z5731 u127 127),(R u35 Z1767 35),(R u35 Z1767 35)⟩,⟨(R u54 Z2720 54),(R (R Z7793 u44 44) u108 108),(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4434,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5320,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1981 7),(R (R Z6769 u28 28) u92 92),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3119 u92 92) u122 122)⟩,⟨⟨Z460,Z4772,Z460,Z460⟩,⟨(R u84 Z1213 84),Z5441,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z7091 u44 44) u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3452⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4934 u56 56) u78 78) u120 120),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1562,(R Z5564 u93 93),Z1562,Z1562⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7448 u28 28) u92 92),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4114 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z5196,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1856,Z5766,Z1856,Z1856⟩,Z2836⟩,⟨⟨Z334,(R Z4510 u127 127),Z334,Z334⟩,⟨Z1076,Z5344,Z1076,Z1076⟩,⟨Z2030,(R (R (R (R Z6844 u28 28) u44 44) u92 92) u108 108),Z2030,Z2030⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z492 u78 78),Z4808,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R Z1282 u93 93),Z5477,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7163 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3506⟩,⟨⟨(R u7 Z713 7),(R Z4954 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5599,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2524 57),(R (R Z7563 u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3763⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4304 u56 56) u120 120),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z5233 u93 93),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1900,Z5807,Z1900,Z1900⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z366 71),(R Z4619 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1119,(R (R Z5379 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2078,Z6923,Z2078,Z2078⟩,Z3353⟩,⟨⟨Z541,(R Z4837 u127 127),Z541,Z541⟩,⟨(R Z1363 u28 28),(R Z5509 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2388 126),(R (R Z7254 u28 28) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3575⟩,⟨⟨(R u71 Z749 71),(R Z4979 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1657 u92 92),(R Z5631 u127 127),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z7674 u44 44) u108 108),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3976 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z784,(R (R Z5011 u78 78) u127 127),Z784,Z784⟩,⟨(R u114 Z1744 114),(R (R Z5690 u56 56) u120 120),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R (R Z2689 u20 20) u50 50) u56 56),(R (R Z7760 u28 28) u92 92),(R (R (R Z2689 u20 20) u50 50) u56 56),(R (R (R Z2689 u20 20) u50 50) u56 56)⟩⟩,⟨⟨Z270,(R (R (R Z4411 u56 56) u93 93) u120 120),Z270,Z270⟩,⟨(R u84 Z999 84),Z5294,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1954,(R (R Z5866 u56 56) u120 120),Z1954,Z1954⟩,(R u121 Z3046 121)⟩,⟨⟨Z440,(R (R (R Z4726 u56 56) u120 120) u127 127),Z440,Z440⟩,⟨(R u71 Z1167 71),(R Z5422 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z7030,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3427⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z4886 u56 56) u120 120),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5540 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2432,(R (R Z7392 u44 44) u108 108),Z2432,Z2432⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4060 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R Z5744 u56 56) u120 120),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2735,(R (R Z7844 u44 44) u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z321 71),Z4452,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1041,(R Z5327 u93 93),Z1041,Z1041⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6790,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,(R u126 Z3202 126)⟩,⟨⟨Z469,Z4784,Z469,Z469⟩,⟨(R Z1232 u120 120),(R Z5453 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u35 Z2207 35),(R (R Z7114 u44 44) u108 108),(R u35 Z2207 35),(R u35 Z2207 35)⟩,Z3469⟩,⟨⟨Z653,(R Z4939 u78 78),Z653,Z653⟩,⟨Z1571,(R Z5570 u93 93),Z1571,Z1571⟩,⟨Z2489,(R (R Z7452 u28 28) u92 92),Z2489,Z2489⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4243 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5208 u93 93),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5773 u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,Z2842⟩,⟨⟨(R u7 Z338 7),Z4554,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1082,(R Z5351 u127 127),Z1082,Z1082⟩,⟨Z2048,Z6851,Z2048,Z2048⟩,Z3321⟩,⟨⟨(R Z514 u3 3),(R Z4813 u93 93),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5485 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2325,(R (R Z7178 u28 28) u92 92),Z2325,Z2325⟩,Z3524⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4963 u56 56) u78 78) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5605 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R Z7592 u28 28) u92 92),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4312 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u114 Z909 114),Z5240,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1908,(R (R Z5814 u56 56) u120 120),Z1908,Z1908⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z370 71),(R Z4647 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1127 u118 118),(R Z5389 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2082 u120 120),Z6937,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3373⟩,⟨⟨Z546,(R (R Z4856 u56 56) u120 120),Z546,Z546⟩,⟨Z1379,(R Z5513 u93 93),Z1379,Z1379⟩,⟨Z2402,(R (R Z7287 u44 44) u108 108),Z2402,Z2402⟩,Z3593⟩,⟨⟨Z761,(R Z4983 u78 78),Z761,Z761⟩,⟨(R u1 Z1666 1),(R Z5646 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u35 Z2619 35),(R (R (R (R Z7693 u28 28) u44 44) u92 92) u108 108),(R u35 Z2619 35),(R u35 Z2619 35)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z801,(R (R (R Z5018 u56 56) u78 78) u120 120),Z801,Z801⟩,⟨Z1751,(R (R Z5705 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u114 (R u84 Z2696 84) 114),(R (R (R (R Z7765 u28 28) u44 44) u92 92) u108 108),(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4416 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1006 84),Z5308,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1963,(R (R (R Z5870 u56 56) u120 120) u127 127),Z1963,Z1963⟩,(R u121 Z3059 121)⟩,⟨⟨Z447,(R (R Z4737 u78 78) u93 93),Z447,Z447⟩,⟨(R u71 Z1174 71),(R (R Z5430 u93 93) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z7049 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3434⟩,⟨⟨Z605,(R (R Z4898 u56 56) u120 120),Z605,Z605⟩,⟨(R (R Z1547 u78 78) u93 93),(R Z5549 u93 93),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨(R Z2448 u127 127),(R (R Z7407 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4074 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5048 u56 56) u78 78) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u35 Z1819 35),(R (R Z5750 u56 56) u120 120),(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z326 71),Z4462,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1053,(R Z5332 u93 93),Z1053,Z1053⟩,⟨(R u35 (R u7 Z1996 7) 35),(R (R Z6808 u28 28) u92 92),(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,Z3231⟩,⟨⟨Z481,Z4791,Z481,Z481⟩,⟨(R u57 Z1244 57),(R Z5463 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z7132 u28 28) u92 92),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3488⟩,⟨⟨(R Z673 u30 30),(R Z4944 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1579,(R (R (R Z5581 u56 56) u93 93) u120 120),Z1579,Z1579⟩,⟨(R Z2501 u108 108),(R (R Z7485 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4263,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z892 84),Z5212,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1870 u108 108),(R (R Z5786 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2864⟩,⟨⟨(R u7 Z342 7),(R Z4586 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u54 Z1095 54),Z5366,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2057,Z6855,Z2057,Z2057⟩,Z3327⟩,⟨⟨(R Z519 u3 3),(R Z4824 u93 93),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1322,Z5492,Z1322,Z1322⟩,⟨(R Z2344 u125 125),(R (R Z7211 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3548⟩,⟨⟨(R u71 Z733 71),(R (R Z4968 u78 78) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,Z5613,Z1640,Z1640⟩,⟨(R u121 Z2550 121),(R (R Z7596 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3821⟩⟩,⟨⟨⟨Z189,Z4330,Z189,Z189⟩,⟨Z932,(R (R Z5255 u56 56) u120 120),Z932,Z932⟩,⟨Z1919,Z5821,Z1919,Z1919⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z398 1),(R Z4671 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R Z5396 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2091 57),(R (R Z6967 u44 44) u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3380⟩,⟨⟨Z557,(R (R Z4865 u56 56) u120 120),Z557,Z557⟩,⟨Z1386,(R Z5519 u93 93),Z1386,Z1386⟩,⟨Z2406,(R (R Z7310 u28 28) u92 92),Z2406,Z2406⟩,Z3609⟩,⟨⟨Z770,(R Z4989 u78 78),Z770,Z770⟩,⟨(R u65 Z1692 65),(R Z5652 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u35 Z2629 35),(R (R Z7701 u44 44) u108 108),(R u35 Z2629 35),(R u35 Z2629 35)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z805 u78 78),(R (R (R Z5026 u56 56) u78 78) u120 120),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1756,(R Z5716 u127 127),Z1756,Z1756⟩,⟨(R u114 (R u84 Z2707 84) 114),Z7788,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨(R u7 Z304 7),Z4426,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1015 84),Z5314,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1974 u118 118),(R (R Z6744 u44 44) u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z456,(R Z4746 u78 78),Z456,Z456⟩,⟨(R (R Z1205 u20 20) u56 56),Z5434,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2171,(R (R Z7072 u28 28) u92 92),Z2171,Z2171⟩,Z3445⟩,⟨⟨Z621,(R Z4926 u78 78),Z621,Z621⟩,⟨Z1557,(R Z5557 u93 93),Z1557,Z1557⟩,⟨(R Z2453 u127 127),(R (R Z7424 u28 28) u92 92),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4091 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5054 u56 56) u78 78) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u35 Z1825 35),(R (R Z5758 u56 56) u120 120),(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u71 Z330 71),Z4478,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1072,Z5340,Z1072,Z1072⟩,⟨(R u71 Z2013 71),Z6830,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z488 u78 78),(R Z4798 u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1270 121),(R (R Z5470 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2241 u99 99),(R (R Z7136 u28 28) u92 92),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3498⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4950 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5587,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2505 u108 108),(R (R (R (R Z7527 u28 28) u44 44) u92 92) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4278,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z901 84),(R Z5222 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1885,Z5794,Z1885,Z1885⟩,(R (R Z2875 u120 120) u127 127)⟩,⟨⟨(R u71 Z362 71),Z4604,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1107,(R Z5372 u127 127),Z1107,Z1107⟩,⟨Z2069,(R (R Z6891 u28 28) u92 92),Z2069,Z2069⟩,Z3339⟩,⟨⟨Z529,Z4828,Z529,Z529⟩,⟨(R Z1339 u122 122),(R (R Z5503 u56 56) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u126 Z2377 126),(R (R Z7248 u28 28) u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3566⟩,⟨⟨(R u71 Z742 71),(R (R Z4972 u78 78) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1653 u92 92),Z5621,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u114 Z2596 114),(R (R Z7643 u28 28) u92 92),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4359 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z941 u3 3) u20 20),Z5266,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1924,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1924,Z1924⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z421 65),Z4704,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),(R (R Z5412 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R (R (R (R Z6997 u28 28) u44 44) u92 92) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3386⟩,⟨⟨Z574,(R (R Z4873 u56 56) u120 120),Z574,Z574⟩,⟨(R Z1391 u92 92),(R (R Z5531 u93 93) u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2412,(R (R Z7339 u44 44) u108 108),Z2412,Z2412⟩,Z3614⟩,⟨⟨Z774,(R (R (R Z4999 u56 56) u78 78) u120 120),Z774,Z774⟩,⟨(R u65 Z1704 65),Z5670,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R (R Z7735 u28 28) u92 92),Z2652,Z2652⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3923,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z780,(R Z5008 u78 78),Z780,Z780⟩,⟨(R Z1738 u50 50),(R Z5679 u127 127),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2665 u99 99),(R (R Z7746 u28 28) u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z247,(R Z4371 u93 93),Z247,Z247⟩,⟨(R u84 Z952 84),(R (R Z5282 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1937,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1937,Z1937⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4722 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),(R Z5419 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),Z7022,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3422⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4881,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5537 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2428,(R (R Z7366 u44 44) u108 108),Z2428,Z2428⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4038 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z810 u78 78),(R (R Z5035 u78 78) u127 127),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u35 Z1770 35),Z5734,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u54 Z2722 54),(R (R Z7813 u44 44) u108 108),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 Z318 71),Z4438,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5322,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R (R Z6775 u44 44) u108 108),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,(R (R (R Z3120 u92 92) u108 108) u122 122)⟩,⟨⟨Z461,Z4780,Z461,Z461⟩,⟨(R u84 Z1219 84),(R Z5442 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2187 u122 122),(R (R Z7097 u28 28) u92 92),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3454⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4936 u78 78) u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1566,(R (R Z5565 u93 93) u127 127),Z1566,Z1566⟩,⟨Z2482,(R (R (R (R Z7449 u28 28) u44 44) u92 92) u108 108),Z2482,Z2482⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4118 u78 78) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,Z5200,Z859,Z859⟩,⟨Z1857,(R Z5767 u127 127),Z1857,Z1857⟩,Z2838⟩,⟨⟨(R u7 Z335 7),(R (R Z4542 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,Z5345,Z1077,Z1077⟩,⟨Z2035,(R (R Z6845 u28 28) u92 92),Z2035,Z2035⟩,Z3317⟩,⟨⟨Z493,Z4809,Z493,Z493⟩,⟨Z1288,(R (R Z5478 u56 56) u120 120),Z1288,Z1288⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7167 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3519⟩,⟨⟨(R u7 Z714 7),(R Z4955 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R Z7568 u28 28) u92 92),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z4306,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z5234 u93 93) u127 127),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1902,(R (R Z5808 u56 56) u120 120),Z1902,Z1902⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z367 71),(R (R Z4639 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1124 u118 118),(R Z5381 u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2079 u120 120),Z6926,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3357⟩,⟨⟨Z543,(R (R Z4846 u56 56) u120 120),Z543,Z543⟩,⟨(R Z1364 u28 28),(R Z5510 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2391 126),(R (R Z7261 u44 44) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3579⟩,⟨⟨(R u71 Z751 71),(R Z4980 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1658 u92 92),Z5634,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R Z7682 u44 44) u108 108),(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3982,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z790,(R Z5013 u78 78),Z790,Z790⟩,⟨(R u114 Z1746 114),(R Z5692 u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z7762 u28 28) u92 92),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z289,(R (R (R Z4412 u56 56) u93 93) u120 120),Z289,Z289⟩,⟨(R u84 Z1000 84),(R (R Z5295 u56 56) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1955,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1955,Z1955⟩,(R u121 Z3047 121)⟩,⟨⟨Z441,(R (R (R Z4727 u56 56) u120 120) u127 127),Z441,Z441⟩,⟨(R u71 Z1169 71),(R Z5426 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2131,(R (R Z7031 u44 44) u108 108),Z2131,Z2131⟩,Z3428⟩,⟨⟨Z599,(R Z4888 u127 127),Z599,Z599⟩,⟨(R u126 Z1539 126),(R (R Z5541 u93 93) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2434,(R (R Z7393 u44 44) u108 108),Z2434,Z2434⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4062 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z821 1),(R Z5040 u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u35 (R Z1790 u3 3) 35),(R Z5746 u127 127),(R u35 (R Z1790 u3 3) 35),(R u35 (R Z1790 u3 3) 35)⟩,⟨(R Z2745 u61 61),(R (R Z7845 u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4454,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1044,(R Z5329 u93 93),Z1044,Z1044⟩,⟨(R u7 Z1992 7),Z6793,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3203 126)⟩,⟨⟨Z470,(R Z4785 u93 93),Z470,Z470⟩,⟨Z1235,Z5454,Z1235,Z1235⟩,⟨(R Z2212 u44 44),(R (R Z7118 u28 28) u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3470⟩,⟨⟨Z654,(R Z4940 u78 78),Z654,Z654⟩,⟨Z1572,(R Z5577 u93 93),Z1572,Z1572⟩,⟨Z2490,(R (R Z7457 u44 44) u108 108),Z2490,Z2490⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4244 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z888 u20 20) u50 50),Z5209,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R Z1867 u99 99),(R (R Z5780 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u7 Z339 7),(R (R Z4578 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u54 Z1083 54),Z5355,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z2053 u56 56),(R (R Z6852 u44 44) u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3323⟩,⟨⟨(R Z515 u3 3),(R Z4816 u93 93),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5486,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,(R (R Z7184 u44 44) u108 108),Z2334,Z2334⟩,Z3545⟩,⟨⟨(R u7 Z722 7),(R Z4964 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5606,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2544 121),(R (R (R (R Z7593 u28 28) u44 44) u92 92) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3800⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4314 u93 93),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u114 Z910 114),(R (R Z5244 u56 56) u120 120),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1909,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1909,Z1909⟩,(R u121 Z2961 121)⟩,⟨⟨Z387,(R (R Z4662 u56 56) u120 120),Z387,Z387⟩,⟨(R Z1128 u118 118),Z5390,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2083,(R (R Z6942 u44 44) u108 108),Z2083,Z2083⟩,Z3375⟩,⟨⟨Z547,(R Z4858 u127 127),Z547,Z547⟩,⟨Z1381,(R Z5516 u93 93),Z1381,Z1381⟩,⟨Z2403,(R (R Z7297 u28 28) u92 92),Z2403,Z2403⟩,Z3594⟩,⟨⟨Z762,(R Z4986 u78 78),Z762,Z762⟩,⟨(R u35 (R u1 Z1672 1) 35),(R (R Z5647 u56 56) u120 120),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2620,(R (R Z7694 u28 28) u92 92),Z2620,Z2620⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3994 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z802,(R (R Z5020 u78 78) u127 127),Z802,Z802⟩,⟨(R u114 Z1752 114),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u84 Z2701 84),(R (R Z7768 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z296,(R (R Z4418 u93 93) u127 127),Z296,Z296⟩,⟨(R u84 Z1008 84),(R (R Z5310 u56 56) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1968,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1968,Z1968⟩,(R u121 Z3060 121)⟩,⟨⟨Z450,(R Z4739 u78 78),Z450,Z450⟩,⟨(R u71 Z1175 71),Z5431,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7058 u28 28) u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3437⟩,⟨⟨Z609,(R (R Z4901 u56 56) u120 120),Z609,Z609⟩,⟨Z1553,(R (R Z5550 u93 93) u127 127),Z1553,Z1553⟩,⟨(R Z2450 u127 127),(R (R Z7413 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4082 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R (R Z5050 u78 78) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u35 Z1821 35),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u35 Z1821 35),(R u35 Z1821 35)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z327 71),Z4464,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1056,(R Z5333 u93 93),Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z6818,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z482,Z4792,Z482,Z482⟩,⟨(R u57 Z1245 57),Z5464,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2238 u108 108),(R (R (R (R Z7133 u28 28) u44 44) u92 92) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3489⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4945 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1584,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1584,Z1584⟩,⟨(R Z2502 u108 108),(R (R Z7508 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4266,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u114 (R u84 Z894 84) 114),Z5218,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1871,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1871,Z1871⟩,(R (R Z2872 u120 120) u127 127)⟩,⟨⟨(R u7 Z343 7),(R Z4587 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z5368,Z1103,Z1103⟩,⟨Z2058,(R (R Z6874 u44 44) u108 108),Z2058,Z2058⟩,Z3328⟩,⟨⟨Z522,(R (R Z4825 u93 93) u127 127),Z522,Z522⟩,⟨(R (R Z1336 u92 92) u122 122),Z5499,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R Z2345 u125 125),(R (R Z7217 u28 28) u92 92),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3550⟩,⟨⟨(R u71 Z736 71),(R (R Z4969 u78 78) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1641,(R (R Z5614 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u121 Z2551 121),(R (R Z7601 u44 44) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4334,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,Z5261,Z935,Z935⟩,⟨Z1920,(R (R Z5829 u56 56) u120 120),Z1920,Z1920⟩,Z3018⟩,⟨⟨(R u1 Z402 1),(R (R Z4699 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),(R (R Z5400 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R (R Z6972 u28 28) u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3382⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4867 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1388 u92 92),(R (R Z5520 u93 93) u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2407,(R (R Z7316 u44 44) u108 108),Z2407,Z2407⟩,Z3610⟩,⟨⟨Z771,(R (R Z4990 u78 78) u127 127),Z771,Z771⟩,⟨(R u65 Z1694 65),(R (R Z5660 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u35 Z2632 35),(R (R Z7708 u44 44) u108 108),(R u35 Z2632 35),(R u35 Z2632 35)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4012,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z806 u78 78),(R Z5027 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u114 Z1757 114),(R (R Z5722 u56 56) u120 120),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 (R u84 Z2708 84) 114),Z7789,(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩⟩,⟨⟨(R u7 Z305 7),Z4430,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5316,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1975 u118 118),Z6748,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z457,(R Z4747 u78 78),Z457,Z457⟩,⟨(R (R Z1207 u20 20) u56 56),Z5436,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2180,Z7073,Z2180,Z2180⟩,Z3446⟩,⟨⟨Z625,(R Z4928 u78 78),Z625,Z625⟩,⟨Z1558,(R (R Z5558 u93 93) u127 127),Z1558,Z1558⟩,⟨Z2454,(R (R Z7430 u44 44) u108 108),Z2454,Z2454⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4110 u56 56) u78 78) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u35 Z1828 35),Z5761,(R u35 Z1828 35),(R u35 Z1828 35)⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z4502 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1073 u93 93),Z5341,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2018 71),(R (R Z6835 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z489 u78 78),(R Z4799 u93 93),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u121 Z1271 121),Z5471,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,(R (R Z7141 u44 44) u108 108),Z2295,Z2295⟩,Z3500⟩,⟨⟨Z705,(R (R Z4951 u78 78) u127 127),Z705,Z705⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5595 u56 56) u120 120),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2506 u108 108),(R (R Z7535 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4284,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z902 84),(R Z5224 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,(R (R Z5799 u56 56) u120 120),Z1893,Z1893⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z4610 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,Z5374,Z1108,Z1108⟩,⟨Z2071,Z6892,Z2071,Z2071⟩,Z3341⟩,⟨⟨Z535,Z4829,Z535,Z535⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z5506 u56 56) u120 120),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u126 Z2380 126),(R (R Z7251 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3569⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1654 u92 92),(R (R Z5622 u56 56) u120 120),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u114 Z2602 114),(R (R (R (R Z7648 u28 28) u44 44) u92 92) u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4362,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z944 84),Z5273,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u54 Z1927 54),(R Z5837 u127 127),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z422 65),(R Z4706 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1146 7),(R (R Z5415 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R (R Z6998 u28 28) u92 92),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3388⟩,⟨⟨Z577,(R Z4875 u127 127),Z577,Z577⟩,⟨(R Z1392 u92 92),(R Z5532 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2413,(R (R Z7349 u44 44) u108 108),Z2413,Z2413⟩,Z3615⟩,⟨⟨Z775,(R (R Z5001 u78 78) u127 127),Z775,Z775⟩,⟨(R Z1706 u99 99),(R Z5671 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2657,(R (R (R (R Z7737 u28 28) u44 44) u92 92) u108 108),Z2657,Z2657⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25483 ok25483)
