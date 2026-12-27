import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s38134 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 53330676293657) (lf 7822284272944942678060) (lf 53330676293657) (lf 53330676293657)) (node (lf 96114251527134608856825886) (lf 1008918475173527628) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025162911) (lf 16443031590) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1155085) (lf 3506547) (lf 1155085) (lf 1155085)) (node (lf 10846928735012479320070) (lf 8043744285419708792884) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377247941) (lf 1026943867457142880) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 1130517869235929162) (lf 1908841) (lf 1908841))) (node (node (lf 14161191059) (lf 105560230330379) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 9150593966940080570422) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388872717) (lf 1103478675124649996) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 127553416003606) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 101715094462601) (lf 8043645190834743672856) (lf 101715094462601) (lf 101715094462601)) (node (lf 9002839869819446395028) (lf 7896161332227578953792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698569875) (lf 1130496975293464602) (lf 14698569875) (lf 14698569875)) (lf 3449251))) (node (node (node (lf 1597579) (lf 3277119) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 9150539918246993887276) (lf 15100813457) (lf 15100813457)) (node (lf 106115691421881) (lf 8265123246295321624660) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709890896033) (lf 16845717546) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 647175) (lf 3473791) (lf 647175) (lf 647175)) (node (lf 11879637129) (lf 136351522422836) (lf 11879637129) (lf 11879637129)) (node (lf 15503843523) (lf 1117018060370149476) (lf 15503843523) (lf 15503843523)) (node (lf 16712016073) (lf 16443621486) (lf 16712016073) (lf 16712016073))) (node (node (lf 99516071190675) (lf 116556688949255) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 918839882200645690) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 1103464382010146836) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 127554355527716) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404369013426501148682) (lf 8043744270026546003992) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 135802505322647) (lf 8412724209487914467392) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104422856248672278) (lf 1130496975696117792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162383))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 11543593004) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933595480224) (lf 8265123247394833252438) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15369789603) (lf 1130531061630828592) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187857) (lf 864790093830291508) (lf 1187857) (lf 1187857)) (node (lf 1044936280432230564) (lf 8043645207327418089526) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14027399365) (lf 1130493675550572552) (lf 14027399365) (lf 14027399365)) (node (lf 61030076833839) (lf 104462731952136) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1237015) (lf 868363) (lf 1237015) (lf 1237015)) (node (lf 1369129474381430800) (lf 1026937269984591930) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 101553310987325458780586000) (lf 1103489670777962516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058410315284664) (lf 909834889216999492) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990879889287708812) (lf 125354526933016) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12953526453) (lf 7822338331533634011208) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 1103509462792863776) (lf 120410684874907) (lf 120410684874907)) (lf 3162395))) (node (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499043) (lf 8265006135112823734324) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734412161093) (lf 8412724223781565628506) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099005867797004452) (lf 1130511271360757822) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 11879456905) (lf 105557411708939) (lf 11879456905) (lf 11879456905)) (node (lf 94569476931722) (lf 116560447045686) (lf 94569476931722) (lf 94569476931722)) (node (lf 99739700883462732043010058) (lf 1103503963624030216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 12349243412) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 819742003801809042) (lf 810731502924365848) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3959840787) (lf 125351439925306) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 1130500273559961622) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640382) (lf 122058542137406) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805829787) (lf 7084369473998944649260) (lf 10805829787) (lf 10805829787)) (node (lf 12953559213) (lf 13422805064) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034767) (lf 16443015204) (lf 53332690034767) (lf 53332690034767)) (lf 3211559)))) (node (node (node (node (lf 286727) (lf 3522869) (lf 286727) (lf 286727)) (node (lf 10625756967207516225552) (lf 864785693569187884) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691372703) (lf 1026932873683042380) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708973726) (lf 1130531060959739942) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 9887797121270128132100) (lf 3424633) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 88859811120685952352403462) (lf 8265123228703135580212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 126458870415456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66527500738633) (lf 1103509465611436106) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 12013756563) (lf 105561572507659) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 125356540198966) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1103486371706159116) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007221) (lf 1044936278955327514) (lf 2007221) (lf 2007221))) (node (node (lf 101715631349897) (lf 864774698452910104) (lf 101715631349897) (lf 101715631349897)) (node (lf 30239992635415) (lf 116561118134336) (lf 30239992635415) (lf 30239992635415)) (node (lf 186922681647124) (lf 1103486372645683226) (lf 186922681647124) (lf 186922681647124)) (lf 3383707))) (node (node (node (lf 873787397950750852) (lf 3408193) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 123708011454609) (lf 9150548925446248644652) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691389089) (lf 123159530176596) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564941984) (lf 1130534359763107882) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 81605370723245044590002182) (lf 94561892663303) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637733513) (lf 954863182198292534) (lf 15637733513) (lf 15637733513)) (node (lf 126457663258818) (lf 1117019159881777254) (lf 126457663258818) (lf 126457663258818)) (node (lf 7181459499) (lf 1130534363252768862) (lf 7181459499) (lf 7181459499))) (node (node (lf 117110136283283) (lf 119855223881735) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 1008911876090232890) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 1130491477332590612) (lf 16040730831) (lf 16040730831)) (node (lf 16577781943) (lf 127554489745446) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 117657945423896) (lf 14698111123) (lf 14698111123)) (node (lf 9076626847213796245654) (lf 8486529200181396406336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134423) (lf 138001058627616) (lf 14430134423) (lf 14430134423)) (lf 3293455))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 11543756844) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 8412724221582542372950) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 134703329247300) (lf 1876069) (lf 1876069))) (node (node (lf 5435957261) (lf 12080021511) (lf 5435957261) (lf 5435957261)) (node (lf 1044936280432214152) (lf 105565330604086) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14027399305) (lf 1130500272620437512) (lf 14027399305) (lf 14027399305)) (node (lf 69826438291503) (lf 8191291192222633558024) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 47832447000599) (lf 9329164394) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460911) (lf 116556688949306) (lf 12953460911) (lf 12953460911)) (node (lf 114912858317001) (lf 16442884116) (lf 114912858317001) (lf 114912858317001)) (node (lf 2105595) (lf 1044942878038360132) (lf 2105595) (lf 2105595))) (node (node (lf 990895282853150860) (lf 1035911485635477528) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12953526425) (lf 116561655005256) (lf 12953526425) (lf 12953526425)) (node (lf 15101305051) (lf 1130494776941264932) (lf 15101305051) (lf 15101305051)) (lf 3293467))) (node (node (node (lf 13490004101) (lf 3391845) (lf 13490004101) (lf 13490004101)) (node (lf 11611185285) (lf 105565196386356) (lf 11611185285) (lf 11611185285)) (node (lf 97926681115943860034904130) (lf 1008926171754922074) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892455) (lf 16443228222) (lf 1892455) (lf 1892455))) (node (node (lf 14027202705) (lf 119852807700487) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131661) (lf 8486466144289054965814) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813212455107) (lf 1130534357481406472) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007251) (lf 127553281785876) (lf 2007251) (lf 2007251))) (node (node (lf 963870386419851410) (lf 7084369463003828371480) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12282388643) (lf 126450951569466) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 1130514567211335702) (lf 6107619411) (lf 6107619411)) (node (lf 17248821441) (lf 114362363281476) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671579287) (lf 100067101294636) (lf 10671579287) (lf 10671579287)) (node (lf 1548461) (lf 954875279644983372) (lf 1548461) (lf 1548461)) (node (lf 69825498701855) (lf 1130534359360454692) (lf 69825498701855) (lf 69825498701855)) (lf 3326247)))) (node (node (node (node (lf 548899) (lf 3473719) (lf 548899) (lf 548899)) (node (lf 15100813471) (lf 8043699245025388494892) (lf 15100813471) (lf 15100813471)) (node (lf 105565935485086) (lf 1117004865827848268) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 1130500274902138922) (lf 1843297) (lf 1843297))) (node (node (lf 13758472325) (lf 3539321) (lf 13758472325) (lf 13758472325)) (node (lf 15503581351) (lf 123157382692916) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 1117015861346893920) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608659657) (lf 16846028880) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 29138736029715) (lf 981896878281670732) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (node (lf 990904631520952460) (lf 1103496267310956556) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147479) (lf 1044936279357980704) (lf 8121147479) (lf 8121147479))) (node (node (lf 828746454143238280) (lf 9150485864056349065240) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11437512780695877238806) (lf 8486466149786613104704) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653364932) (lf 1130517866014703642) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3260681))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 2885984291) (lf 123156845821996) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744801) (lf 9150611997831264501844) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859683) (lf 1130511270421233712) (lf 1859683) (lf 1859683))) (node (node (lf 1695889) (lf 1035922479140667399) (lf 1695889) (lf 1695889)) (node (lf 12416491657) (lf 1026920777309962294) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 16644030584) (lf 1646665) (lf 1646665)) (node (lf 876621) (lf 82472499068936) (lf 876621) (lf 876621))) (node (node (lf 99516071190661) (lf 15301640203) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040583343) (lf 1116998268757737530) (lf 16040583343) (lf 16040583343)) (node (lf 1827023) (lf 1130494775867523092) (lf 1827023) (lf 1827023)) (node (lf 206716307161192) (lf 12349472816) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12684894363) (lf 8486484142194890063896) (lf 12684894363) (lf 12684894363)) (node (lf 12416639157) (lf 1026926276613275712) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 1130511269347491872) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3277077))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 100067638165556) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235326147) (lf 125358687682646) (lf 15235326147) (lf 15235326147)) (node (lf 7047258149) (lf 2007224) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288604689) (lf 864791188308672523) (lf 3288604689) (lf 3288604689)) (node (lf 58827831877675) (lf 900819989488533558) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107132035209) (lf 1130507969201946632) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040902830) (lf 81373255860236) (lf 16040902830) (lf 16040902830))) (node (node (lf 84023517546408279781031942) (lf 7895981166252251250712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460881) (lf 1008926169741606970) (lf 12953460881) (lf 12953460881)) (node (lf 114912724066449) (lf 1130531059751780372) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105565) (lf 1044949475108126800) (lf 2105565) (lf 2105565))) (node (node (lf 4228128799) (lf 10201579544) (lf 4228128799) (lf 4228128799)) (node (lf 9150449853405433594008) (lf 119860189937736) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101305045) (lf 1130500274499485732) (lf 15101305045) (lf 15101305045)) (lf 3244321))) (node (node (node (lf 106507) (lf 3342697) (lf 106507) (lf 106507)) (node (lf 15369281669) (lf 109963242962996) (lf 15369281669) (lf 15369281669)) (node (lf 117111747289283) (lf 1035947768177016922) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012188368994) (lf 1103509464806129726) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1812111379) (lf 7114014731) (lf 1812111379) (lf 1812111379)) (node (lf 26941055082509) (lf 8412697182392592056374) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 1130488178260787212) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023635) (lf 91269531746326) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 100065759117336) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347856932) (lf 8456585274) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430150867) (lf 16845553686) (lf 14430150867) (lf 14430150867)) (node (lf 3219847) (lf 122059750096976) (lf 3219847) (lf 3219847))) (node (node (lf 14966579351) (lf 918828887084318764) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244511) (lf 117661435084876) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364418639) (lf 138001058676774) (lf 69825364418639) (lf 69825364418639)) (lf 3260715)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (node (lf 10805780625) (lf 9150503889449974857772) (lf 10805780625) (lf 10805780625)) (node (lf 35738356162593) (lf 8265105231896812109908) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 1130514568553513002) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 139271) (lf 3359103) (lf 139271) (lf 139271)) (node (lf 12416508069) (lf 1026919679543509044) (lf 12416508069) (lf 12416508069)) (node (lf 15503794371) (lf 1117018059967381604) (lf 15503794371) (lf 15503794371)) (node (lf 15638257865) (lf 1130534362313244752) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801122309) (lf 13690830859) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243495) (lf 100064014712886) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 1130525561656688652) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 93469494558756) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738740763) (lf 112160387203096) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107859607) (lf 8265123235300205346880) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653250196) (lf 1130534358689366042) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (node (lf 11208532131) (lf 125355869110316) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 1117009263874359380) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913024067) (lf 16443113520) (lf 6913024067) (lf 6913024067))) (node (node (lf 1433759) (lf 11543863340) (lf 1433759) (lf 1433759)) (node (lf 15637881009) (lf 100064014319670) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874249) (lf 1130485978969063432) (lf 57729796874249) (lf 57729796874249)) (node (lf 630829) (lf 882806691161735176) (lf 630829) (lf 630829))) (node (node (lf 14295408773) (lf 15435874311) (lf 14295408773) (lf 14295408773)) (node (lf 35737416605713) (lf 1026932871938015290) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523156041) (lf 134702523645972) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905775456441) (lf 130853695766576) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805747853) (lf 123155503644696) (lf 10805747853) (lf 10805747853)) (node (lf 136902151184567) (lf 105561572851776) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558297154224275530) (lf 16442982432) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3293463))) (node (node (node (lf 188423) (lf 3277151) (lf 188423) (lf 188423)) (node (lf 10773348923200854310916) (lf 12080070708) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161633475) (lf 1035945570495938646) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425541) (lf 134705745166440) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10805715085) (lf 100064887128118) (lf 10805715085) (lf 10805715085)) (node (lf 90068884532267570048622602) (lf 112162400469046) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979623499) (lf 1103496267042521096) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 12349177868) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 118208171548823) (lf 94568200896536) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 119855223881786) (lf 3959857203) (lf 3959857203)) (node (lf 941365585509941392) (lf 1130493676490096662) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1810621) (lf 1044957171689521246) (lf 1810621) (lf 1810621))) (node (node (lf 6375596059) (lf 98967589650476) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814629402) (lf 9150611991234194735176) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1810645) (lf 1130507971080994852) (lf 1810645) (lf 1810645)) (lf 3227941))) (node (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 125906229436549) (lf 918833287144243252) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 119855224012890) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 1130514570298343492) (lf 16577798375) (lf 16577798375))) (node (node (lf 5570256915) (lf 136348770959418) (lf 5570256915) (lf 5570256915)) (node (lf 97318390292621) (lf 9150566945342316298294) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 1103473177566429196) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 104463671476246) (lf 2056371) (lf 2056371))) (node (node (lf 84122774184073) (lf 10201022488) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973740181) (lf 8265060184905422045248) (lf 101716973740181) (lf 101716973740181)) (node (lf 14698602707) (lf 1130534358420930582) (lf 14698602707) (lf 14698602707)) (lf 3293443)) (node (node (lf 35736342749209) (lf 94565114003500) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638576148527) (lf 119860458373196) (lf 34638576148527) (lf 34638576148527)) (node (lf 105785658223678075989245982) (lf 1103492970520854566) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244337))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 155653) (lf 155653)) (node (lf 53330676293649) (lf 7896071249239915102252) (lf 53330676293649) (lf 53330676293649)) (node (lf 96114251527134608588390430) (lf 1026932872340865100) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 122610245099727) (lf 16845684774) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10847144907794593103878) (lf 8265105214304626065460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 125359358771296) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500755045) (lf 16443326538) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403111059) (lf 105562445267008) (lf 10403111059) (lf 10403111059)) (node (lf 846773498580123788) (lf 1008906380545622070) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724082885) (lf 1130500272888872972) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040053) (lf 130851950936086) (lf 2040053) (lf 2040053))) (node (node (lf 88520954912905) (lf 8265006119719660945432) (lf 88520954912905) (lf 88520954912905)) (node (lf 9002857884217955877012) (lf 8265096213702441074752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 1130500273828397082) (lf 1744981) (lf 1744981)) (lf 3457285))) (node (node (node (lf 1335443) (lf 3309887) (lf 1335443) (lf 1335443)) (node (lf 15101075617) (lf 954857687458938924) (lf 15101075617) (lf 15101075617)) (node (lf 106115691421873) (lf 119860995244116) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345375905) (lf 1130525563669954602) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 385055) (lf 3506559) (lf 385055) (lf 385055)) (node (lf 15637815463) (lf 12080627764) (lf 15637815463) (lf 15637815463)) (node (lf 15503909059) (lf 15435907174) (lf 15503909059) (lf 15503909059)) (node (lf 1117020816129425608) (lf 16846274670) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 117108257235091) (lf 1008926169741606919) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 954868679756480570) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 1130485979774369812) (lf 14027448523) (lf 14027448523)) (node (lf 16712130775) (lf 12349390886) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957989897410068490) (lf 8265105198911463276568) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 8486511185782886891584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1540295949585891350) (lf 1103478676466827296) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3211535))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 12013854883) (lf 1116987273641803820) (lf 12013854883) (lf 12013854883)) (node (lf 9445602264933327044768) (lf 8412697199984778100822) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007363) (lf 1130534360165761072) (lf 15504007363) (lf 15504007363))) (node (node (lf 1140957193) (lf 1026919677798285319) (lf 1140957193) (lf 1140957193)) (node (lf 1044931881714614408) (lf 8265006136212335362102) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15638012101) (lf 1130494775062216712) (lf 15638012101) (lf 15638012101)) (node (lf 69826438324303) (lf 107761266884616) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 47830433718291) (lf 1138794) (lf 47830433718291) (lf 47830433718291)) (node (lf 1369129474381414416) (lf 116555346772026) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12396576851988690042896) (lf 1130514567077117972) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1121531563521933496) (lf 936856486981271620) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990895282853200020) (lf 9150611964845915668504) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 136902151184565) (lf 112163608428616) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956933029675210) (lf 1130531060557086752) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195163))) (node (node (node (lf 9740205138888510980100) (lf 3440993) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565667) (lf 8412580087702768582708) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 1008926170412744794) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003056068993060733092) (lf 1130514569895690302) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14026940553) (lf 105562444922938) (lf 14026940553) (lf 14026940553)) (node (lf 95668988559498) (lf 9150539923744552026166) (lf 95668988559498) (lf 95668988559498)) (node (lf 99740291179273090748661770) (lf 1130525561388253192) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023669) (lf 104463537258516) (lf 2023669) (lf 2023669))) (node (node (lf 963857191877664914) (lf 98966247473176) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12282405043) (lf 15301640250) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 134702523662358) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563509310) (lf 127556100358206) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805829783) (lf 8043600165833586163756) (lf 10805829783) (lf 10805829783)) (node (lf 1581245) (lf 8265096220299510841420) (lf 1581245) (lf 1581245)) (node (lf 69825498701915) (lf 1130525563267301412) (lf 69825498701915) (lf 69825498701915)) (lf 3227943)))) (node (node (node (node (lf 286731) (lf 3359031) (lf 286731) (lf 286731)) (node (lf 87046201075363972919787536) (lf 105564659515436) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 864796144030826654) (lf 1035940071595622476) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 1103512761730449446) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 11611021453) (lf 3449251) (lf 11611021453) (lf 11611021453)) (node (lf 12282290339) (lf 119858847760436) (lf 12282290339) (lf 12282290339)) (node (lf 7822338331541218279556) (lf 15033253984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621353597059760200) (lf 1130531063375659082) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161240211) (lf 13422362631) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 9150611981338590085174) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989769924) (lf 1130507969470382092) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023543) (lf 8781587012478017601562) (lf 2023543) (lf 2023543))) (node (node (lf 6789122479188201341064) (lf 105563317338136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638307581975) (lf 954868682575216704) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531270608053633044) (lf 1130507970409906202) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624741008) (lf 8265123224305089069100) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197744825) (lf 1008922873220038740) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005126304) (lf 134702523875376) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1187979) (lf 918828891312324652) (lf 1187979) (lf 1187979)) (node (lf 12416589989) (lf 963870381587251254) (lf 12416589989) (lf 12416589989)) (node (lf 126458200129730) (lf 16643981418) (lf 126458200129730) (lf 126458200129730)) (node (lf 7181262891) (lf 1103512766159634536) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268876933) (lf 119856096591962) (lf 10268876933) (lf 10268876933)) (node (lf 16040452267) (lf 1026926274868150330) (lf 16040452267) (lf 16040452267)) (node (lf 1695947) (lf 1103472078591655956) (lf 1695947) (lf 1695947)) (node (lf 16577650871) (lf 96768432144426) (lf 16577650871) (lf 16577650871))) (node (node (lf 981871590588432522) (lf 963853891597418520) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9076653869361651826838) (lf 1026926275271098432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577716439) (lf 1103486373048336416) (lf 16577716439) (lf 16577716439)) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 819754092120686644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1614019) (lf 123159664394326) (lf 1614019) (lf 1614019)) (node (lf 57731139264549) (lf 138002266783818) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 2214731785) (lf 12080021515) (lf 2214731785) (lf 2214731785)) (node (lf 1400875) (lf 9150449851752004452406) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 134702523547656) (lf 15638012041) (lf 15638012041)) (node (lf 13503516619794991923246) (lf 8781587002582412951560) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84022336846697872777953286) (lf 16643981319) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460909) (lf 1026938369496236090) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573325) (lf 1103503964429336596) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056413) (lf 1044946176573243466) (lf 2056413) (lf 2056413))) (node (node (lf 1302559) (lf 10201415704) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 9150539933640156676168) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 1103475378200330276) (lf 14832853205) (lf 14832853205)) (lf 3326235))) (node (node (node (lf 13490069641) (lf 3457383) (lf 13490069641) (lf 13490069641)) (node (lf 15369347237) (lf 9150449850652492824628) (lf 15369347237) (lf 15369347237)) (node (lf 112713432342723) (lf 1026940568922259546) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029942616163) (lf 16845881406) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 7674638256168252833928) (lf 119856096297018) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288703019) (lf 117659958689846) (lf 3288703019) (lf 3288703019)) (node (lf 120410416455883) (lf 1130484879725854732) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007219) (lf 7010483406417541988374) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 7896026202248525037592) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 15435874362) (lf 12282388627) (lf 12282388627)) (node (lf 5839151171) (lf 1103496267982045206) (lf 5839151171) (lf 5839151171)) (node (lf 141303889002688) (lf 8191291225207982391364) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12819095707) (lf 819749698637578284) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 8043744298613848326220) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 1103475378334548006) (lf 69825364451415) (lf 69825364451415)) (lf 3162411)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 8412634126500250615852) (lf 106113677910169) (lf 106113677910169)) (node (lf 864796144030826654) (lf 136353133035596) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332689952801) (lf 134702523826218) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503646887) (lf 1008905281033994292) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167501956) (lf 126459138850916) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15638257893) (lf 1130525566220091472) (lf 15638257893) (lf 15638257893))) (node (node (lf 46732801122323) (lf 1026932871938015239) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 1035927978309894198) (lf 3154468903) (lf 3154468903)) (node (lf 990906280989720716) (lf 1130517865075179532) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121147447) (lf 104464342564896) (lf 8121147447) (lf 8121147447))) (node (node (lf 828750302635278472) (lf 900803496814116888) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101717107957911) (lf 963875880487796800) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364884) (lf 16845586458) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293449))) (node (node (node (lf 4630585349) (lf 3227973) (lf 4630585349) (lf 4630585349)) (node (lf 6644080675) (lf 1008900882987483180) (lf 6644080675) (lf 6644080675)) (node (lf 106115557105825) (lf 1026937271729553492) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913040483) (lf 1130514568956166192) (lf 6913040483) (lf 6913040483))) (node (node (lf 1302667) (lf 1035922481624170540) (lf 1302667) (lf 1302667)) (node (lf 15637880997) (lf 100062672142390) (lf 15637880997) (lf 15637880997)) (node (lf 57729796874309) (lf 1130480481410842632) (lf 57729796874309) (lf 57729796874309)) (node (lf 876589) (lf 7010483398720960593928) (lf 876589) (lf 876589))) (node (node (lf 117108257235077) (lf 15301959780) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 105561572507706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1958095) (lf 1130496974890811412) (lf 1958095) (lf 1958095)) (node (lf 25233924214) (lf 1044936280431722544) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403094669) (lf 981868288764755992) (lf 10403094669) (lf 10403094669)) (node (lf 101717107974297) (lf 126456722931776) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794139) (lf 1130514567882424352) (lf 1794139) (lf 1794139)) (lf 3162391))) (node (node (node (lf 13221798021) (lf 3391835) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338053) (lf 819754096684089396) (lf 29140078338053) (lf 29140078338053)) (node (lf 1663171) (lf 9150611998930776129622) (lf 1663171) (lf 1663171)) (node (lf 57731139018789) (lf 2056376) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5436088337) (lf 918834388870463542) (lf 5436088337) (lf 5436088337)) (node (lf 58827831894059) (lf 8043699250522946633782) (lf 58827831894059) (lf 58827831894059)) (node (lf 1044949476249731208) (lf 1103489669972656136) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407076245678) (lf 90169349013516) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 100615582834835) (lf 8043555118842196099096) (lf 100615582834835) (lf 100615582834835)) (node (lf 864788446912544912) (lf 1026940568519524410) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 1130534358286712852) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105533) (lf 14899675230) (lf 2105533) (lf 2105533))) (node (node (lf 6375612447) (lf 7527082324569524437036) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115755) (lf 123158724870216) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305037) (lf 134702523777060) (lf 15101305037) (lf 15101305037)) (lf 3277089))) (node (node (node (lf 221195) (lf 3244399) (lf 221195) (lf 221195)) (node (lf 99517413499013) (lf 9150485879449511854132) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311491) (lf 126458467762266) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400238713586335782) (lf 1130531062570352702) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 5570207763) (lf 9329000506) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 8486484158687564480566) (lf 3288703013) (lf 3288703013)) (node (lf 981897982156300426) (lf 1130491476795719692) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023603) (lf 96767089967126) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 819738703521300504) (lf 18143619751945) (lf 18143619751945)) (node (lf 169328347856916) (lf 1032250) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698586323) (lf 1130525562327777302) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 127557308317776) (lf 3227907) (lf 3227907))) (node (node (lf 14966841503) (lf 954857684640153644) (lf 14966841503) (lf 14966841503)) (node (lf 69823350956091) (lf 8265123241897275113548) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364418591) (lf 1103486373450989606) (lf 69825364418591) (lf 69825364418591)) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (node (lf 12953329817) (lf 918828890439909420) (lf 12953329817) (lf 12953329817)) (node (lf 175926223028272) (lf 963886875604074580) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556703776) (lf 1103496269324222506) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (node (lf 11208532105) (lf 126455917625396) (lf 11208532105) (lf 11208532105)) (node (lf 14430101705) (lf 125352782151780) (lf 14430101705) (lf 14430101705)) (node (lf 136904835899593) (lf 16443490398) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10182836929063844724740) (lf 13691347020) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 1103509461450686476) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 96768029491236) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707987) (lf 8043735262827291246616) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642841239) (lf 981890278997311552) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 1103472079396962336) (lf 1761367) (lf 1761367)) (lf 3244301))) (node (node (node (lf 2483200005) (lf 3178833) (lf 2483200005) (lf 2483200005)) (node (lf 11476967587) (lf 9150611975841031946284) (lf 11476967587) (lf 11476967587)) (node (lf 7121298999747529801888) (lf 116556689129556) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7181459523) (lf 16845766704) (lf 7181459523) (lf 7181459523))) (node (node (lf 1695903) (lf 1116987274916986924) (lf 1695903) (lf 1695903)) (node (lf 15637815433) (lf 7527136373262611120182) (lf 15637815433) (lf 15637815433)) (node (lf 1477237857751474244) (lf 1130488177992351752) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1957999) (lf 936849886690279432) (lf 1957999) (lf 1957999))) (node (node (lf 14295670933) (lf 15435874315) (lf 14295670933) (lf 14295670933)) (node (lf 11215908654132681342992) (lf 112157300195386) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395977) (lf 138001058529300) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956185273) (lf 12752191550) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14832378005) (lf 1008889887871205400) (lf 14832378005) (lf 14832378005)) (node (lf 12416639129) (lf 136352327729216) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224275482) (lf 16845635616) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408153))) (node (node (node (lf 319495) (lf 3293535) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 98964502691892) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 14362165334) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 138004280049768) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11879456909) (lf 12214255627) (lf 11879456909) (lf 11879456909)) (node (lf 90068884532267569981440010) (lf 918834387998048310) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829174300739) (lf 1130517864806744072) (lf 58829174300739) (lf 58829174300739)) (node (lf 974931) (lf 1044936278015803404) (lf 974931) (lf 974931))) (node (node (lf 118209782161559) (lf 9150359763266782461976) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187619) (lf 123152416636986) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322190992) (lf 1130494776001740822) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1153058959936684220) (lf 1071984267011932264) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 4228112407) (lf 9150395803058917769260) (lf 4228112407) (lf 4228112407)) (node (lf 1414164371814563866) (lf 126457259802696) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1810637) (lf 1103489671851704356) (lf 1810637) (lf 1810637)) (lf 3260709))) (node (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 8412526040113556504708) (lf 112162266251316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 136354072559706) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257831) (lf 1103496271069052996) (lf 15638257831) (lf 15638257831))) (node (node (lf 10134659219) (lf 9329164346) (lf 10134659219) (lf 10134659219)) (node (lf 95119232770189) (lf 981884782781349942) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448843) (lf 1130494775330652172) (lf 5436448843) (lf 5436448843)) (node (lf 1859795) (lf 114359276273686) (lf 1859795) (lf 1859795))) (node (node (lf 101715094462613) (lf 83571339903000) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973625493) (lf 8412634137495366893632) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 1130491477735243802) (lf 14430134467) (lf 14430134467)) (lf 3318163)) (node (node (lf 53328528793625) (lf 11543199788) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823216705591) (lf 981896877409255500) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195735) (lf 1130514568285077542) (lf 123710025195735) (lf 123710025195735)) (lf 3260721))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 286725) (lf 286725)) (node (lf 10625612834976808763408) (lf 8265006130714777223212) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 96114251522628260181950494) (lf 125358016593996) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245099679) (lf 1130525563401519142) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 9887797105876965343236) (lf 3375481) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10847144912192639614982) (lf 117659824472116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907840311429) (lf 9150612004428334268512) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273498697) (lf 16845979722) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013723795) (lf 12885426183) (lf 12013723795) (lf 12013723795)) (node (lf 846771849111306380) (lf 8486529194683838267446) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082829) (lf 134702523580428) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 882806692369694746) (lf 2007269) (lf 2007269))) (node (node (lf 101715631349909) (lf 8412580072309605793816) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002857885867424645268) (lf 8412670166292385923136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 134702523695130) (lf 46734814781461) (lf 46734814781461)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 8043744281021662281772) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421857) (lf 981901275455766612) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214564942032) (lf 1103509463463952426) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 647199) (lf 3539327) (lf 647199) (lf 647199)) (node (lf 12416508041) (lf 864791188308705334) (lf 12416508041) (lf 12416508041)) (node (lf 15503909071) (lf 136354877866086) (lf 15503909071) (lf 15503909071)) (node (lf 7449960523) (lf 1130531064717836382) (lf 7449960523) (lf 7449960523))) (node (node (lf 12147925139) (lf 119853881704455) (lf 12147925139) (lf 12147925139)) (node (lf 16040468655) (lf 963875879145439290) (lf 16040468655) (lf 16040468655)) (node (lf 1712335) (lf 1130488178797658132) (lf 1712335) (lf 1712335)) (node (lf 16712130743) (lf 104464745218086) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579283) (lf 8412679151501408124952) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925158) (lf 123158187999296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1540295950055694358) (lf 1130500274231050272) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 3244303))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 94566456573996) (lf 15235080355) (lf 15235080355)) (node (lf 9445602263833815416992) (lf 119861129461846) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15504007331) (lf 134702926594110) (lf 15504007331) (lf 15504007331))) (node (node (lf 2214731789) (lf 1026919677798285323) (lf 2214731789) (lf 2214731789)) (node (lf 1044936279761125512) (lf 8412580088802280210486) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490495625) (lf 1130496974085505032) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 8191237149027105013768) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 30238650343447) (lf 136348770959466) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702701) (lf 14227767354) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 1103496267847827476) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153058410180968632) (lf 13154844740) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 990895282853200012) (lf 1026904286380720152) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12416622745) (lf 9150503904843137646664) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 1130534359092019232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244315))) (node (node (node (lf 9740205143287027277830) (lf 3490145) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125906229436579) (lf 8486367063997741006900) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 123159932829786) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099004218327990436) (lf 1103496270666399806) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11879587985) (lf 112155286781959) (lf 11879587985) (lf 11879587985)) (node (lf 1417261) (lf 954863185017077814) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385855918090) (lf 1103509461182251016) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056437) (lf 114359142055956) (lf 2056437) (lf 2056437))) (node (node (lf 963870386017198226) (lf 9150395792063801491480) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12148170915) (lf 1117018059967332410) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 138001058545686) (lf 6107603027) (lf 6107603027)) (node (lf 17249018081) (lf 130854635290686) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819112095) (lf 8412535047308448284716) (lf 12819112095) (lf 12819112095)) (node (lf 12685058221) (lf 116561923440716) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 1103509463061299236) (lf 69825498701911) (lf 69825498701911)) (lf 3260711)))) (node (node (node (node (lf 286739) (lf 3408183) (lf 286739) (lf 286739)) (node (lf 10805829785) (lf 864785694911365164) (lf 10805829785) (lf 10805829785)) (node (lf 105565935550638) (lf 126457528238156) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926440472734) (lf 1130534359494672422) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 13758505101) (lf 3473785) (lf 13758505101) (lf 13758505101)) (node (lf 15503515811) (lf 981883683269722164) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 136354475212896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1621361843598311496) (lf 1130534361910591562) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 7748434236364146507923) (lf 13422362635) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 1026920779055136822) (lf 3288719399) (lf 3288719399)) (node (lf 936861435992506508) (lf 1130511268005314572) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523817079) (lf 7674638256163890004000) (lf 8523817079) (lf 8523817079))) (node (node (lf 720660063086346376) (lf 864774699795087384) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11437512784544503578662) (lf 8265105220901695832128) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 186922681532436) (lf 1130511268944838682) (lf 186922681532436) (lf 186922681532436)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 981879283881033772) (lf 1335331) (lf 1335331)) (node (lf 106115691323553) (lf 1026937270387376212) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564843680) (lf 138001058758704) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1302673) (lf 954857684640038919) (lf 1302673) (lf 1302673)) (node (lf 11879620745) (lf 981884780365168694) (lf 11879620745) (lf 11879620745)) (node (lf 126458200178888) (lf 1032298) (lf 126458200178888) (lf 126458200178888)) (node (lf 61030076604459) (lf 1130534363923857512) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12147957909) (lf 1035953265466703879) (lf 12147957909) (lf 12147957909)) (node (lf 12819226791) (lf 105560230330426) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 1130493676355878932) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 12349423658) (lf 2039929) (lf 2039929))) (node (node (lf 10805797013) (lf 8265123213309972791320) (lf 10805797013) (lf 10805797013)) (node (lf 9076653868811560468630) (lf 125357211287616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967038103) (lf 1130507970812559392) (lf 14967038103) (lf 14967038103)) (lf 3178773))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 7084369478396991160372) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 9150593984532266614870) (lf 13624713411) (lf 13624713411)) (node (lf 6778806309) (lf 134704134553680) (lf 6778806309) (lf 6778806309))) (node (node (lf 3288473609) (lf 100059450884103) (lf 3288473609) (lf 3288473609)) (node (lf 32438747504683) (lf 864791192469504054) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455598217) (lf 138001058430984) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503584176538181550126) (lf 122054918258696) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 84023517438318590189256710) (lf 16644137080) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686289) (lf 14362001466) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573321) (lf 1130525562193559572) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056381) (lf 13960151120) (lf 2056381) (lf 2056381))) (node (node (lf 2214846491) (lf 83571340296216) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184537) (lf 954873080621727816) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853197) (lf 1130496975964553252) (lf 14832853197) (lf 14832853197)) (lf 3178785))) (node (node (node (lf 13490135177) (lf 3228009) (lf 13490135177) (lf 13490135177)) (node (lf 12148056197) (lf 864790092957876276) (lf 12148056197) (lf 12148056197)) (node (lf 117111478853827) (lf 125358956118106) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 1103503967247908926) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1204243) (lf 125353654517818) (lf 1204243) (lf 1204243)) (node (lf 24741897609229) (lf 963870384271835190) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 1103464381473275916) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056439) (lf 87970996813846) (lf 2056439) (lf 2056439))) (node (node (lf 18143619768341) (lf 8264961083723387158552) (lf 18143619768341) (lf 18143619768341)) (node (lf 819754100241744018) (lf 868410) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5839151123) (lf 1130517865746268182) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 122058944790596) (lf 3187075) (lf 3187075))) (node (node (lf 14966579355) (lf 864785690750566444) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244535) (lf 8265105227498765598796) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451407) (lf 1130496976098770982) (lf 69825364451407) (lf 69825364451407)) (lf 3195179)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 123705863954585) (lf 918828889097732140) (lf 123705863954585) (lf 123705863954585)) (node (lf 105015575691422) (lf 13691240524) (lf 105015575691422) (lf 105015575691422)) (node (lf 193520556818512) (lf 138001058709546) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 13758734477) (lf 3219847) (lf 13758734477) (lf 13758734477)) (node (lf 1035927981531652258) (lf 8486529193584326639668) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893181635) (lf 1035953267077333092) (lf 13893181635) (lf 13893181635)) (node (lf 136904835915977) (lf 1103509466014089296) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 29138736029701) (lf 112159515033676) (lf 29138736029701) (lf 29138736029701)) (node (lf 4228243499) (lf 12214681654) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 16442818572) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 122056528871456) (lf 8523800679) (lf 8523800679))) (node (node (lf 828750302635262088) (lf 7896125281440327368728) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015777091751) (lf 117660629778496) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 1130525562596212762) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326217))) (node (node (node (lf 1409392645) (lf 3457353) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 8486529189186280128556) (lf 2886000675) (lf 2886000675)) (node (lf 106115288670369) (lf 126458065109076) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 1103496269726875696) (lf 7181475939) (lf 7181475939))) (node (node (lf 1433739) (lf 94567328989228) (lf 1433739) (lf 1433739)) (node (lf 15637717129) (lf 12214288438) (lf 15637717129) (lf 15637717129)) (node (lf 44535120437257) (lf 1130484879457419272) (lf 44535120437257) (lf 44535120437257)) (node (lf 827469) (lf 87970057289736) (lf 827469) (lf 827469))) (node (node (lf 117110136316053) (lf 125352782102535) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 13422362682) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 1103478675661520916) (lf 16040845519) (lf 16040845519)) (node (lf 25233924200) (lf 114361021104176) (lf 25233924200) (lf 25233924200))) (node (node (lf 12684845205) (lf 119856968712216) (lf 12684845205) (lf 12684845205)) (node (lf 12953526455) (lf 12885770304) (lf 12953526455) (lf 12953526455)) (node (lf 52232909905947) (lf 1103496268653133856) (lf 52232909905947) (lf 52232909905947)) (lf 3227927))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 864790088797077556) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 1026938371241181270) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 134705074077790) (lf 6778560549) (lf 6778560549))) (node (node (lf 5436219409) (lf 981884783653765174) (lf 5436219409) (lf 5436219409)) (node (lf 90067113590792198824411146) (lf 8412634131997808754742) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 1103492968507588616) (lf 1663051) (lf 1663051)) (node (lf 16040706222) (lf 93467883945996) (lf 16040706222) (lf 16040706222))) (node (node (lf 118207768879251) (lf 8486276976612030644248) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466419) (lf 119853881704506) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 1130488178931875862) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007261) (lf 15570763880) (lf 2007261) (lf 2007261))) (node (node (lf 2080595991) (lf 7822230229749414133804) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 8486529204579442917448) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843421) (lf 138001058660388) (lf 1843421) (lf 1843421)) (lf 3178789))) (node (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 125906229502117) (lf 900818889976905780) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 1035947769519194202) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257891) (lf 1103512763341062206) (lf 15638257891) (lf 15638257891))) (node (node (lf 1812127763) (lf 475143) (lf 1812127763) (lf 1812127763)) (node (lf 3288702989) (lf 981884781439172662) (lf 3288702989) (lf 3288702989)) (node (lf 981896882577490058) (lf 1103472078054785036) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056419) (lf 12349259798) (lf 2056419) (lf 2056419))) (node (node (lf 1261025489527668744) (lf 864774695634288664) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1387137825643986964) (lf 136347898544186) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916739) (lf 1103509462121775126) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 127558247841886) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843104918) (lf 981879282807029804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356211759) (lf 8412697194487219961932) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 1130507971215212582) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178801)))) (node (node (node (node (lf 1204363) (lf 3211583) (lf 1204363) (lf 1204363)) (node (lf 15100813465) (lf 8043735273822407524396) (lf 15100813465) (lf 15100813465)) (node (lf 175926223028256) (lf 117661971955796) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025113761) (lf 1130517867088445482) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (node (lf 15637733541) (lf 12080463924) (lf 15637733541) (lf 15637733541)) (node (lf 15503843529) (lf 136354743648356) (lf 15503843529) (lf 15503843529)) (node (lf 16712016101) (lf 16846143582) (lf 16712016101) (lf 16712016101))) (node (node (lf 10182981044251920580612) (lf 14227767303) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7449600047) (lf 12214845494) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 1130531059214909452) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 12349374500) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404224882845061103626) (lf 954846691000483864) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 100617327796375) (lf 119859653066816) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641470487) (lf 1130493677161185312) (lf 52232641470487) (lf 52232641470487)) (lf 3260685))) (node (node (node (lf 4630814725) (lf 3293521) (lf 4630814725) (lf 4630814725)) (node (lf 12013838499) (lf 1026915281496997932) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545776) (lf 136353669906516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504023779) (lf 1130525564072607792) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695919) (lf 94566456066055) (lf 1695919) (lf 1695919)) (node (lf 15637880969) (lf 7822284278442500816950) (lf 15637880969) (lf 15637880969)) (node (lf 1477237857751474184) (lf 1130491476527284232) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 69826438324327) (lf 12349145096) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136283269) (lf 15436177510) (lf 117110136283269) (lf 117110136283269)) (node (lf 1369129474381430828) (lf 13690830906) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535388905489) (lf 1103486372243030036) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153058410315284712) (lf 1044939579503476798) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12684894349) (lf 8486529178191163850776) (lf 12684894349) (lf 12684894349)) (node (lf 16711622839) (lf 12885934144) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 1103503965234642976) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490073))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 12148056227) (lf 7896071253637961613364) (lf 12148056227) (lf 12148056227)) (node (lf 1613893) (lf 14362329174) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 134706147819630) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14026940557) (lf 12214951990) (lf 14026940557) (lf 14026940557)) (node (lf 783720904639398026) (lf 8043735279319965663286) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979639883) (lf 16442785800) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 82473304375316) (lf 974899) (lf 974899))) (node (node (lf 118209782145171) (lf 7084360455804573614104) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 15033172026) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322158224) (lf 1130496975025029142) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 69826438225983) (lf 114361960628286) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375596055) (lf 810742499382820908) (lf 6375596055) (lf 6375596055)) (node (lf 1414162721943142426) (lf 13422641224) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1826911) (lf 1130514568150859812) (lf 1826911) (lf 1826911)) (lf 3309861))) (node (node (node (lf 1400971) (lf 3391859) (lf 1400971) (lf 1400971)) (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 14630764634) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 16443277380) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403094675) (lf 981890277923356679) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 1008906379203444790) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 1103475376589717516) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 8781587010278994346006) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929289) (lf 7822284261949826400280) (lf 88520954929289) (lf 88520954929289)) (node (lf 9002857885867424759972) (lf 112163071557696) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 1130493676758532122) (lf 14430134419) (lf 14430134419)) (lf 3350935)) (node (node (lf 53330676293663) (lf 1116987273641410604) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823216705567) (lf 8412724216084984234060) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025195727) (lf 1103496269055787046) (lf 123710025195727) (lf 123710025195727)) (lf 3309873))))) (node (node (node (node (node (lf 548869) (lf 3506485) (lf 548869) (lf 548869)) (node (lf 10625756950164884619280) (lf 8412580083304722071596) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115691372719) (lf 9150611993433217990732) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708973774) (lf 1103509463195516966) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 81000834017446539126980612) (lf 3408249) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10847144912193109417990) (lf 963869284760207412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125908377182341) (lf 1026943868799320160) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755017) (lf 1130525565817438282) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161207443) (lf 12885426187) (lf 14161207443) (lf 14161207443)) (node (lf 846773498580074636) (lf 1026920777712959542) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 112713566560397) (lf 138001058463756) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 12349292570) (lf 2007253) (lf 2007253))) (node (node (lf 101715094446217) (lf 8486367048604578218008) (lf 101715094446217) (lf 101715094446217)) (node (lf 1499191) (lf 954868681233039424) (lf 1499191) (lf 1499191)) (node (lf 186922681647172) (lf 138001058578458) (lf 186922681647172) (lf 186922681647172)) (lf 3547567))) (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 123708011454617) (lf 117659287601196) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691389105) (lf 8412724220483030745172) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714698912) (lf 1130531061228175402) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 647215) (lf 981868287690473479) (lf 647215) (lf 647215)) (node (lf 15637880999) (lf 918834384642457654) (lf 15637880999) (lf 15637880999)) (node (lf 117661570236610) (lf 15436071014) (lf 117661570236610) (lf 117661570236610)) (node (lf 7449960491) (lf 1103512765488545886) (lf 7449960491) (lf 7449960491))) (node (node (lf 14295408787) (lf 119856096428122) (lf 14295408787) (lf 14295408787)) (node (lf 11745452199) (lf 981890277923356730) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 1103469879568367636) (lf 14966989007) (lf 14966989007)) (node (lf 16577781975) (lf 8781587019075087368230) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698143899) (lf 963853890255241240) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651925142) (lf 1008911878103760960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038163) (lf 134702523744288) (lf 14967038163) (lf 14967038163)) (lf 3260687))) (node (node (node (lf 13221568645) (lf 3490133) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 136350985551916) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 9150566962934502342742) (lf 1597507) (lf 1597507)) (node (lf 1035953273856082082) (lf 138001461477438) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 3288473613) (lf 1026919680415924276) (lf 3288473613) (lf 3288473613)) (node (lf 1044936280432230536) (lf 864791191127326774) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15638077641) (lf 1103478674856214536) (lf 15638077641) (lf 15638077641)) (node (lf 69826438291535) (lf 114358336749576) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 47830836387863) (lf 8456585227) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783085) (lf 1117009263874179130) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502259728) (lf 1130517865612050452) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056411) (lf 999906881764573252) (lf 2056411) (lf 2056411))) (node (node (lf 990895282450497676) (lf 126454038577176) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 16711622837) (lf 8265096218100487585864) (lf 16711622837) (lf 16711622837)) (node (lf 9224362949183415074970) (lf 1103473179177041956) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277083))) (node (node (node (lf 10268778629) (lf 3514795) (lf 10268778629) (lf 10268778629)) (node (lf 12148121765) (lf 864790091615698996) (lf 12148121765) (lf 12148121765)) (node (lf 55531042086981) (lf 9150593986731289870426) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099005867796758692) (lf 1130517868430622782) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 14027071633) (lf 112159514787898) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131685) (lf 8043744286519220420662) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 1130531058946473992) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007267) (lf 122055723565076) (lf 2007267) (lf 2007267))) (node (node (lf 963870386419859607) (lf 819738698957897752) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12148170899) (lf 125352782102586) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 1130507970141470742) (lf 5704933443) (lf 5704933443)) (node (lf 17249018049) (lf 8560289153779092930622) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966595743) (lf 819749697295401004) (lf 14966595743) (lf 14966595743)) (node (lf 1548469) (lf 9150539935839179931724) (lf 1548469) (lf 1548469)) (node (lf 69825498701903) (lf 1103512761596231716) (lf 69825498701903) (lf 69825498701903)) (lf 3309863)))) (node (node (node (node (lf 548883) (lf 3424567) (lf 548883) (lf 548883)) (node (lf 12953329823) (lf 109962706092076) (lf 12953329823) (lf 12953329823)) (node (lf 105565935550622) (lf 13691076684) (lf 105565935550622) (lf 105565935550622)) (node (lf 1004422578034032798) (lf 1103478677137915946) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 11610988677) (lf 3506553) (lf 11610988677) (lf 11610988677)) (node (lf 12282355879) (lf 8486511179185817124916) (lf 12282355879) (lf 12282355879)) (node (lf 8412670170696942895236) (lf 15033417824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835916005) (lf 16443375696) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1220629) (lf 13422911560) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 1035927976967716918) (lf 4228259887) (lf 4228259887)) (node (lf 990906280989769868) (lf 1130514566540247052) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147495) (lf 12349341728) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302635278484) (lf 109961363914776) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11437512784544503578646) (lf 8412679173491640680512) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 117112149942421) (lf 1130514567479771162) (lf 117112149942421) (lf 117112149942421)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 2617548835) (lf 119858310889516) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744817) (lf 125358553464916) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214430625952) (lf 1130507971886301232) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1433745) (lf 1026915282369413164) (lf 1433745) (lf 1433745)) (node (lf 15637815461) (lf 1008906378532044854) (lf 15637815461) (lf 15637815461)) (node (lf 126458200178882) (lf 136347898544234) (lf 126458200178882) (lf 126458200178882)) (node (lf 876645) (lf 81372987424776) (lf 876645) (lf 876645))) (node (node (lf 14295441557) (lf 15301640199) (lf 14295441557) (lf 14295441557)) (node (lf 16040452263) (lf 12885426234) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 1103473178103300116) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161192) (lf 1044936280029069354) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805797005) (lf 8412697165899917639704) (lf 10805797005) (lf 10805797005)) (node (lf 106115288719541) (lf 9150611986836148224064) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577650839) (lf 1103489671583268896) (lf 16577650839) (lf 16577650839)) (lf 3195157))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338083) (lf 819754095341912116) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161584323) (lf 8486529212276024311894) (lf 14161584323) (lf 14161584323)) (node (lf 7047258181) (lf 138002669437008) (lf 7047258181) (lf 7047258181))) (node (node (lf 5435957257) (lf 100064886734902) (lf 5435957257) (lf 5435957257)) (node (lf 58827026571307) (lf 109963377180726) (lf 58827026571307) (lf 58827026571307)) (node (lf 128106595131529) (lf 1103486371437723656) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040902862) (lf 127552476479496) (lf 16040902862) (lf 16040902862))) (node (node (lf 84023517546408279848181766) (lf 1032199) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106114751766673) (lf 117656200593466) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556937) (lf 1103509461987557396) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105589) (lf 999913478834339920) (lf 2105589) (lf 2105589))) (node (node (lf 2214846487) (lf 136349643374616) (lf 2214846487) (lf 2214846487)) (node (lf 16711622809) (lf 117661166649416) (lf 16711622809) (lf 16711622809)) (node (lf 1810651) (lf 1103478676735262756) (lf 1810651) (lf 1810651)) (lf 3211553))) (node (node (node (lf 900803498022609028) (lf 3309929) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15369412773) (lf 8265042163909842763828) (lf 15369412773) (lf 15369412773)) (node (lf 125907571876035) (lf 1026940570264436826) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808365607) (lf 1130525565012131902) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1543675923) (lf 7114014727) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 8265123229802647207990) (lf 3020251173) (lf 3020251173)) (node (lf 120410416439491) (lf 1130485979237498892) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023651) (lf 90170020102166) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 819738702179123224) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 136347495776314) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 16442900502) (lf 6107586627) (lf 6107586627)) (node (lf 3195139) (lf 127556503011396) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 900814488306401324) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244527) (lf 8412679180088710447180) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451359) (lf 1130500274633703462) (lf 69825364451359) (lf 69825364451359)) (lf 3244331)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 112161729380396) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 8043744303011894837332) (lf 1581121) (lf 1581121)) (node (lf 193520556818464) (lf 1130507971483648042) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879637157) (lf 125356405981236) (lf 11879637157) (lf 11879637157)) (node (lf 14430052547) (lf 15301689444) (lf 14430052547) (lf 14430052547)) (node (lf 16712016103) (lf 1103512764549021776) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801155093) (lf 13690830855) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 1116992771199942710) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 16845471756) (lf 5436465227) (lf 5436465227)) (node (lf 8523800663) (lf 127554087092256) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 8043699234030272217112) (lf 1269787) (lf 1269787)) (node (lf 105015777091735) (lf 963875881829974080) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 1130531060154433562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (node (lf 3422871587) (lf 1026915280154820652) (lf 3422871587) (lf 3422871587)) (node (lf 141300197695649) (lf 14227947604) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181492323) (lf 1130517867491098672) (lf 7181492323) (lf 7181492323))) (node (node (lf 1695883) (lf 11543085067) (lf 1695883) (lf 1695883)) (node (lf 12416589961) (lf 1116992771199549494) (lf 12416589961) (lf 12416589961)) (node (lf 57729259970569) (lf 1103464381204840456) (lf 57729259970569) (lf 57729259970569)) (node (lf 827437) (lf 96766150443016) (lf 827437) (lf 827437))) (node (node (lf 12147925125) (lf 125353654730852) (lf 12147925125) (lf 12147925125)) (node (lf 35737416622125) (lf 981896874993221690) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 1130500273425743892) (lf 1712209) (lf 1712209)) (node (lf 141303956299961) (lf 127555160834096) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14832328845) (lf 981868290106933272) (lf 14832328845) (lf 14832328845)) (node (lf 106115288719513) (lf 1116998268758081600) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909840411) (lf 1130517866417356832) (lf 52232909840411) (lf 52232909840411)) (lf 3277079))) (node (node (node (lf 73735) (lf 3211615) (lf 73735) (lf 73735)) (node (lf 10773132750418740527108) (lf 98963160514612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1859779) (lf 126458199326806) (lf 1859779) (lf 1859779)) (node (lf 13134550210374361710628) (lf 138003608961118) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 9731940489) (lf 100062672109579) (lf 9731940489) (lf 9731940489)) (node (lf 90068884478223274941366282) (lf 8486421108292781178934) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50032947060803) (lf 1130514566271811592) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407076245678) (lf 96766418878476) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 100615985504407) (lf 774702705905336344) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 14630469690) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 1130491477466808342) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007229) (lf 15973417070) (lf 2007229) (lf 2007229))) (node (node (lf 4228112411) (lf 810742498040643628) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629418) (lf 125357748158536) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832804045) (lf 1103486373316771876) (lf 14832804045) (lf 14832804045)) (lf 3195173))) (node (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 125905692565637) (lf 8412634130898297126964) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747322053) (lf 14630600794) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 1130534361105285182) (lf 16040927463) (lf 16040927463))) (node (node (lf 5570224147) (lf 1138746) (lf 5570224147) (lf 5570224147)) (node (lf 97318390292645) (lf 119858981978166) (lf 97318390292645) (lf 97318390292645)) (node (lf 981897982089117834) (lf 1130493675819008012) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056403) (lf 1044936278686892054) (lf 2056403) (lf 2056403))) (node (node (lf 88520954929301) (lf 83569997725720) (lf 88520954929301) (lf 88520954929301)) (node (lf 169328347742228) (lf 109964048269376) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295916691) (lf 1130531059885998102) (lf 14295916691) (lf 14295916691)) (lf 3260675)) (node (node (lf 1318945) (lf 1035922479140782124) (lf 1318945) (lf 1318945)) (node (lf 69823350956087) (lf 981896876067078220) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 1103489671985922086) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211569)))) (node (node (node (node (lf 1335435) (lf 3244351) (lf 1335435) (lf 1335435)) (node (lf 12953329809) (lf 116559775957036) (lf 12953329809) (lf 12953329809)) (node (lf 175926222913568) (lf 963886876946251860) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490593) (lf 16443064362) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 385035) (lf 3441023) (lf 385035) (lf 385035)) (node (lf 12416589991) (lf 98964503085108) (lf 12416589991) (lf 12416589991)) (node (lf 15503909065) (lf 15301853284) (lf 15503909065) (lf 15503909065)) (node (lf 15638241481) (lf 16443572328) (lf 15638241481) (lf 15638241481))) (node (node (lf 10268876947) (lf 14227767307) (lf 10268876947) (lf 10268876947)) (node (lf 11879702699) (lf 1116992771602710582) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 1130534357749841932) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 104464611000356) (lf 7986667575) (lf 7986667575))) (node (node (lf 10404368998033136959498) (lf 116558433779736) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015642742935) (lf 981890280339488832) (lf 105015642742935) (lf 105015642742935)) (node (lf 1540295950055694418) (lf 1130494776672829472) (lf 1540295950055694418) (lf 1540295950055694418)) (lf 3293453))) (node (node (node (lf 78582687194285503361908741) (lf 3342673) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 14228111444) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369789635) (lf 1103509463866605616) (lf 15369789635) (lf 15369789635))) (node (node (lf 927837191354318986) (lf 94567329153068) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 828759099600830600) (lf 7896071254737473241142) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12101532530700077006856) (lf 1103472077786349576) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 61030076833871) (lf 1044936277747367944) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7822230218758660702340) (lf 868359) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369121227842879504) (lf 112158642372666) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750363153) (lf 1130507970007253012) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445854497302812360888) (lf 1071961177267748926) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 846764701211852940) (lf 1026904285038542872) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 136901614297241) (lf 1116998269160849472) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066907) (lf 1130525562998865952) (lf 122610245066907) (lf 122610245066907)) (lf 3522841))) (node (node (node (lf 9739988966106397196292) (lf 3342687) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281699) (lf 8043645206227906461748) (lf 15369281699) (lf 15369281699)) (node (lf 46734143692867) (lf 1117010363788755030) (lf 46734143692867) (lf 46734143692867)) (node (lf 1099005867797004484) (lf 138004682702958) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 10805715081) (lf 105557411708935) (lf 10805715081) (lf 10805715081)) (node (lf 95669055742090) (lf 954863183674900534) (lf 95669055742090) (lf 95669055742090)) (node (lf 58829979607107) (lf 16845438984) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 87970862596116) (lf 679987) (lf 679987))) (node (node (lf 118209782210711) (lf 8486313005409049673752) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840803) (lf 123153758814266) (lf 3959840803) (lf 3959840803)) (node (lf 1008921229187940496) (lf 1103478675795738646) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1720444884563640414) (lf 8781587032269226901566) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375858207) (lf 819749694074175532) (lf 6375858207) (lf 6375858207)) (node (lf 12953559221) (lf 136352864600136) (lf 12953559221) (lf 12953559221)) (node (lf 53332690034775) (lf 1103496268921569316) (lf 53332690034775) (lf 53332690034775)) (lf 3162407))) (node (node (node (lf 1663115) (lf 3424627) (lf 1663115) (lf 1663115)) (node (lf 56628540137507) (lf 954862085505450036) (lf 56628540137507) (lf 56628540137507)) (node (lf 125907571875973) (lf 1117012562812010586) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266394278) (lf 1103509465208782916) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013707411) (lf 105560230330375) (lf 12013707411) (lf 12013707411)) (node (lf 846773498580123812) (lf 123157516910646) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436448837) (lf 1130496974353940492) (lf 5436448837) (lf 5436448837)) (node (lf 1728691) (lf 122055857782806) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349911) (lf 7896071238244798824472) (lf 101715631349911) (lf 101715631349911)) (node (lf 9002857885867424759956) (lf 918839885556187200) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569923) (lf 1130494776270176282) (lf 14698569923) (lf 14698569923)) (lf 3416479)) (node (node (lf 35736342700049) (lf 94566456180780) (lf 35736342700049) (lf 35736342700049)) (node (lf 96111964126363120197550110) (lf 1008918473831350348) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025162959) (lf 1130517866820010022) (lf 123710025162959) (lf 123710025162959)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p38134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43463da90c391061e9285fcccd00b20c440668da91b0e42fc0b880f50f4e3f3c0a550b1865a42c485a8079215a3a8c3a687490822105405f8417088a0e7c0d790c305ca43423bdc77b0ff94346868853121a7434c6ca81dd1aa9434e0ea81d91ae5434671690cb0a2a433c292829b2191433e1888747067641743fa800900b21db46ae87eb1fbe0b5c866c6ad1ad1432e03980751b01432606a80cd19b5430e11c804b00f21d3437c86f70dea1b9404b81b906fe043413d8fcd053a11cc32f50b5865a01e48568ea30e9a1d2485a8411082a105c1ca839f2162111405f81af218638546b28e2d1b0e0c5c0ea80730a2a016482e80d5218f149472750c59b0207546ae50c39c5a43066ea82e71c2942d61968079215a3a8c0e581f303de07ac0f290bb00ea0c5c85a8dd11ab235f46ce8de301a2148484081711baa0a9466050b59d460cb403c90ad21760c5c03a81e503de07cc0e590b51b4a358471e8521217a4304664508180b24202860c2a51c5942f602c8031019605c482dc05f0152416c3c550b59d460cb403c90ad217608c418b807503ca07ac0f781f3039602ec3a682ff0e8e0b9c85a90bd072a103420b833b0fea3f7c3b687eb05ae1ab46b48059215d42f685e90b580f21d1c04c80d101aa42d46db906f1b6542f618b8075217a1fd43b687a1217f359472b80590a4202a285ec317067d42ee0f281eb03de07cc0e58e111b0235747118da1062201cc02c852101a202a43d0876d0fea385418883952173103485bc417068142d618b80750e8e147c3568a2d05ae1fb43b887a3015203446bd85b71b7d42ce2db8c76a1631d343a480ad01b2412a857c31700ea38cc6ee8db31d0e0b9c068852120b942b612082e2a157130424650a9884e429e1ca840ca14b0e1c20b8fd6a1470c3402d80a920ba1e9420b8775081a1f8c1c38280a143418484fc417070e1032839d0730fbd41963a3905920ba3a648299064a13b0cb41d44fd786763f5c140509b91261f7a84cc8950f85425e2db819ea12b1d34181830700fa0ca48485093860e424611d82e2a11f22543d1508d83ca0c8c2168410a1171f341035089882202fc20b8515040a02a482d87cca10f10541918444a10b1db43c5805ea10707942148410a10303d405487a10f461e943b687710eea1f343e187b5040e067c2ef814ca0ff07ac822507d81f6058283dc28120f31edc43a87e4a0ef052c02f90758f6641ce449878aa0e313e4270506780fa419a837c50509e53f1603f8fc4a0db1ee411a828120d71dec3f350698fce02a43bd87a8a0bf1d1c82f506786520b7a832cfa11d51418e03d905ea0c308d4140505f820606aa82ec33b01521fd482dc8930f4141663a380d506761fd43b687a10152145c82850578c1641563088208a0a71d1c28e90519fbe3a32827c0ad209b02bc20a504b888a1042824cf890e5d411e1378fdca08b1d1c821c07b03553e363868f8c881f1bdc37684a9095614c42d8440d881e02e4206504186621b6405d841090271c1c23b85d70b211e1e3c388129ff73fec40a503f8e0e1d02121c243048a1c0281ec7030d2a1cf281dc141032540e62c49037908e1ccc3c2c785111d40d680687898f122262819c15b075140c60468512a05f1174289502d908e0d643c2880706e540ae38687629feb3fd440a502986e6409e4439025912e2002811c8870e65408638490208f0322243c0882b08351e263c488850e6540861b1837ea03f07cc20880bd0c1940760878372a0371c94381876707721d0280cc6df06e5405e3868732a02b3f2c01450138f12209a808c6170ac6218c4228588a01f21943c2882d0839402638185712011403638c8762a017080420e50098276164a803c789104e1072802c8271017226c40550038c2a4006421889710c13ffe38385710bb204bc2c94803900610743c0882a9ffb22647fdc89b0ffd3fe61ab83729fef05241c7487f90fe1b82422c88b10891ef63c287bc9feb226c4424ff38f02203c1c74ff18b3e2104425c89b10953fbe44588029fdb0f8c3ad4feb864e0b727f4c6150abf222444588628aaf155c058855e9fcf1c1432f4fe58e320fdc1c64fe38ac6161a7f0c017004a122a7efc07f0a56114c27b4fdd8e120f041ef837c9fb730147eccc130d0630323a2c7650e893f5e3ef8fd591261fd27e9c3e10eb53f462548727094d060e06f818300dd3f3e43a87b68cf314ac33ac4a90cea19e43804fcd816e00a27e5c23d047e1c027e4c52b094d3f1e03f8ce31f8b14b427b4fc38e7a1c8439184ae9f8314d405f4fbf8ba6143a7dec6ef0df616c27ddc7670e893ee639087428c33178c30c4fb78ba6144a7dac7030e893ece30e8fb18a4e15727d7c0e506a53eb6449883a9f570c9436b46218c4618843ad4fa999ae16dc6714fa78e1209bc3334fa58b621c9c7d1c5250982182622584a88c0f182405d86069f3714947cd4fa183ce1874293860a9f3f149426484a89f3b038c266806e9f3713242ae4f9984f209940144f978dee1ba47cac5db07d21d6a7c9c5db0eb521a644b88689f231bfc37883bb05260ea27c7c54d0aaa02fa7c6c7311f171d847c4c8851f0f226c44c4f858e221cca7c1c7130e653e062ba857700513dfe7bf86b304de2a727bfc26b04de27627bec35d07da0f5a7bdc241064e0a527bcc5df0ad216e27bbc53b0975) (ReplayFast.packedGroup 6 0x19b4141433d9d4638ec19e80770a3e1dfc7299029222a446c88b906721ca016c18880a10dea1bb40f29083085202f42068387077643140d781ad19fe34cc1788dcd05660ac433f8e27198a19b40b789c6a18b01dc3a390c51b0202a43d187a50ee21dd43e187b5033e05442db859b0c1e388a88dd0670182034406a80cd018e368470e8cc519fe07942148189008201bc03c80970a9e08aa88bd0672236073c86291171b41446e02d91198622433a88bd06703d6411407e8d33062206bc67f910d806a020c8868798a22b40a4729877f00b63a8c28f8077067a38ec188874d05ca425488a82ff0562331406690cf039e43140d78da0a22b425403c82e52052394c3bf8ea30a3e01dc19e8e3b01421d1c37a86ed06520b8c4398023045a41fc88990a301a2033465e82bd0cfe370c3368c731946136404a8c0ca227073c0ea8d7aa053394c3bf8ea30a3e01dc19e8e3b014240a46ae807d06520b7c171887305ca008c1168d5720fe03446aa81cd214540a603b83110d5a08d481482bd056632e46ac80cd05ce0b5c888c7ed221b436c19f50298dea1bb433f8d771c1319b46514dc985ce33da0c1c04303051dfe050877f1be1255e017805e8eff3a8c0508e3b067a44346f686ad1ab61d341f591111b3e10a420683bb077a0ec43bf8681057a0acc66182ff1b920b9c5228a4313f2255c4eb870d02de0d64400d0290e611dfe37a86ed0dca19fc7048ca316da32ac54e90d50d060d6420e8c97105219843bf824d10020dc2888cea3014238ec19e910d1bda1ab46ad80590a3e01dc18880d1039e02a43d0876d0fea433c1a082e7082e372420682b10776330c887c171139544366ad80590a3e01dc188807d06520b7c17182e5004641fc6bf81d510e6367c492c0d1219d21ce37c86ed03ca420c1d48414867b028449280a10e8e0cf443991079fbe37ea825c8950f3121ce75180a110e60cf48258e3b0e8e19b47ef91071d160b9c6ee82b31c95442e1c39060a1671d1c7ef8d8e867b07bc45f8d931d46412c35681ef01420cf485990e91c0944263a380d101aa367c7d08dfea1671d1c859433d9d46412c0f788bf219638ec175833ca20b43a4749433d846a016c356831105ae1fac3f6876d0ee21fd43f09061070e103420b833ca09707bc45f90cb10e63a8c71d831101421d1c6f68d8100b63f7c87491051c32388c28f81d90b6e02a43d087a30f4a1db43b887750fea20dc3f1904b050242e61c390b8a0971d1c7ef8e190a3e004427386bd18f921ce0f788bf1d4638ec18880a10e8e3f7c8748873124a37b47118d811c32148482551058182034406a80cd018e368470e8cc5220a33fa825c1ef21d2388c2db81d900ee016c45f904b0152030406a80cd1c3a3314878c4c921ed412e03b805b0f461e943b887750f861f8c141800d033d24960f7807d06520b7c17190f1082a096c1cb82c1099642540f7874d0e92010406b82b5057a01bc17f817d0652412a439c1ef21d222fc7518e3b0622028443991070d5a31c46bf89251c0931c603a805b046a43b4516c2d70fc222543f649259d46028471d81ef10e6441c356851f059601d4188874d0e8e1bd437681d90b6e24946388a2d0cfe0bfc15982b5221202a43d287751be21f8c8765109819a3332883c07503de43a43a38fdf117e363c6fd8e8703b208d429090a30182034406a80cd018e36cc7408cd71a1e44160be9103808243fe264806ea187430c3f150fd84461112439d0e9117e0c4487e851f0d5a1b2c43987750fc643fc702910180b643b287fc747127e31dc87685b71afd43f6174807521d21d1c7ef88bf0622343c6c78dfb1d0e016c876852103b21f843f187710eea1f0c3d2887301521b2c06a82d121fa3a02874c53121d143f63a38fdf117e363c188852521d23a1c29081d90152067406880f11b6606e46a150fb8f42224c3cb50f180fa0ca416f90f1212943e606382f1067d43de3a6874b21ea01bc0be8179038543d63a6874b0082010c0e3506f8a4641ba3bec0a90efa1eaa879c7a5015143c603c81ef06520b7c20a82fb072e0afa877c22d05c543b611a8282a1d719b42658e40a0df01e43a3906ea1d31d1c85750bb80460b8a858c1af1b4942be2d6860ea0bf1d1c28f8fdf1c6522fe03d905e81433a8c19690b1212a42ec05081cb082210541da82931c5a341c17488b3947e43a45204229938e274435e89ca81433a8c85d90b1212a419c19680a103ca420c2088415073e0a4c7168d07082e1d1c17490af0a2a146c29088b3017e039c114860b1d2522ce45f88b50d7a22ca874c6bd14910286196874d0e920284222840d08220e7c0f98e2d062e01d468382e9018e395c6b2852100b2433e05487a10eda1fd419f40a1862e01d484a9067065a0a641ca82a5081a105420b81f303de028486790af19e633bc67b90bd1965433e6d28dd1199242f46b050af80ea0ba406390ce81431d1c050851f1fbe42ba85dd0b1212a419c1968ea31c2a0e5485d8414a1cf1ed40a550e581da03d483f8d80a1c7017c001814aa1c3035428d905ca1bf020c19d90dd8f32436e44a87f6a17f148c05f50b5956a27a41688b14a16342d414c90b5065a01e48568ea30e9a1d2485881cb03e607bc0f581e5088a10341c3829b1aca42fc71650d9a1a202a285fd0cb217d435e44187b4a1ab2ef45da86bd1765)) (q (ReplayFast.packedGroup 6 0x3344717811b1a160ba470b823b05c1046e066916b117e359c0d98d3f01de05bc4ab915b023520e68b387af83d610523b6c35d070e0d7c1b0881511361ffc1728d8b20ce459c20684151b0207bc0f28d551af6361c85c83c1084e42cc6c18cbb05ce05c41b8896086bf45b41af43d385c20b7c01180b920890d7e1e983eb06c2205444d88850ffe0b943a686f90dda1d241af87af07e620e43b6807b117e0e9c563843d06920b7c70a476d85ca36043b6807d149d1ebe1e983eb05ca25243d788bf1b021db4527c22d05c120e637286f510720ed41de83b117722edc533870d0e620dc4340824d0cc245d241cc6e50dea2c64563916907960dc458b824d04aa1c343988b070d0219821afc3d307d61be4376835f10710d8637c86ed06c20fac1e983dd06be0d7441cc3590eda22fc3d783f31072293c14c9169075a2b1a527c8bf00f61d3437287470df21bb43a483a7158e293c21f837f03c203f40d548398df21bb441c91691fba0e9c52748398e9a1b9437c8a67158e0ec41be476d85ca1d1c6c0807d05c20b7c00c80270476090405780bd06120c7c19584f71afa35fc6c18d991b1e0bc402d828100ee147c67887e7012e217427c87a91072138c2248d8d0a12364406a80a907fa32b21e9c2cd07a645cc65683f322f2361c8598299055632ec6bf8d8300ae0334830876d0fbd45e66be82e71b06361c8bbc6e50dea0ae43309175158e2c1c12a9168a2eb0ed41d88a6704aa2eaa8b9c3d307d60b943a686e50dea1d241c383fb07da25245dc91731b0e0a6415982ab07820f246bf8d8308822a7c4e6838b05d2355467881e302c2036402581b90046025c692827b022e197c2408c3aa2e71b9437c86f51afa3f741738a9f1b06095464d86610572361a1e9c3d322db0fec65650b5849a0f2c1e08caf153e0dc4404883111223e0a1e9c8bf07a60fac37c86ed0f5e0fcc8b6824d216a0a641d68ac722d20f2c58b83710e1a45c285ac8bf05ca1be437690b4a2db22fc17286f90dda45b485ac3a7216945b637c916d07623f74563516d917e1ebc3a686e50dea1d248b68a4f158e0f2c58b870d22e60b9c12a82ed160e198415c8441035e340a8b9c37122e32024418916f91221cca8b6c6e50df21bd437683ad076a0a9c33086b717551ebe37286f90dea1bb458c83a7075a0a6415386610d6e326a1b0c3d907b60d841ae8359059a1eb63d787ad22ca32ec6c390b3856e0ac46c182e71af907ee06980a903f615023d6cd8b19a222fc6b390b31a1606cc0d78d3f1b5a05b445f8d67035e36b40e781b31a7e01640a587b30f6e224c43a87ad0fca046c830803b1bea0a6c6ec50b385da0ba46ec82ad1c5d1ebe3a390b31b1601ec45f8d6722da36b40f081ab035e03f46858d3f018605bc3d7516d917e359c06581710f5d22fe0f488be8f5f45ac02b805f0f161e3444988950fbe1ebc8308df50236342c17682e91bb20a5c717411b8366046c69f516b805a00bc68581b31a7d42ce02b807522ce45948b58411039607bc0f981e51aaa36546bd80cb02e2052c3db88750f4e02a428e90b2a2d7361c8b4c3b50782293a8b2d16703d645248b28410a2cf0cc4191833ca2cb450c3a686e50df238ec213837f1539458e88b8444a29307ac45f86f90dda0cd419e8331222e10548a483a8a2c30d741fd83d899d705c40b78d29035e33aa8afc33122bb14a436a489991362264815515b8f5e22543c651599b021ab46c74fa99f5232ea2f7c5150a5e14a429a85ef20ba03547498e810b6e36422f7c1990bde36528abc5350da9455619a833d22a70cc48a8c5330da9453e29480bea29b0c2c1868deca29719a4368514985261b42820c40d052641028a3c51d220d45160f783970829450e07e907e9a5b34b40b68d58a28302ec36a513b83de44ea89fc335067944f66d981cf1ad144ee1cb81609ff70d647fd5113a22635540e68d56a273072c6d081cd039e360445f8d5ca25b0b5c054908f0fd937268968dc919fd44de3a38fdf1c31428e03e832905be0b8c172822d214544d644187e2a26735746998cc5226305bc0a5512f819a031c659512d85e20ba46e6512b8fa244a6441878e92af016c4ab51278d5a37ea892c1710409448e3a3851f220d448602c80a921a20542850c0ed01ea428288fc0a90f421db63b687f50681447606a80a89ff70dc47fd83d8a237226c40a511788220ed420a5115898a01ba19ec33d0e8e3f7c74250e59fbe35a2850d07f1afd382605d84148eff1d1c7ef47759fbe37723b8c0d1019a32f219ece3b01423a8c3bf8e53067a1ab43ba80d1019a1dc42148e09057a32f23b8c77f067a08d475186ad00b601dc71d8311081a0e1c83087e10ee21fb4814c2eb05ad1dd6751833d0d5a40a4729877f0a3e01dc71d831101421dd40e781d521420b9c17490e5222a0acc6be81af19ed445637a86ed0cfe328c3368d1d035e365a872ce0905663672850c23500b60b5c3f587ed0eda1dc43fa87e121420cea85cc3c907761032704c6f50dda19fc7048dc28eeb016c18880a90f421e943b687750fea1f8c85c9060a18b409c398433da052394c3bf805b1d46147c03b8e3b06224454833911b067a36840e780a90f4a1dd43f190c5198a0af41588e271b9a19b41178282a18b016c0e780a90f4a1dd43f187a10eda1e2c85e81711b9a017c15980051c4e) (q (ReplayFast.packedGroup 6 0x34fc03880c7006a020c3cc8797112a224c3fb87eb12920b8c184833e9293342c0388e2f1c2e0c2c16b8235046237d46ec82991c8d2406717874d0e8e1d2420b844103c206ac0d7802301fa342c69f8071018e00d40418799112a1fdc19d83090616235e1718e168bdf22fc4a3874d0e8e1bd437687490bde235c4a48a57087a11041e583c103c206ac0d7802304460c0c18382e305320acc13580bd065619fc3058901139a2a7c58c83592169273648083fb162924063a38b7116aa2dbc5ad8b6116d2178c3418ea491af251c3a686f90dda0eb41d3828f215a0a641da82ff11e117be4a3874d0df21bb420b88f107fa0eb41d3828f215a41021f8c35f1b1617bc1f883fd882e45d48ad8b7087e3046c1af8d8b0bde25248098d83061e1d343a48a57087a0fc46c090cb195e0bfc6bf82b1046a32ec16b80cd0fd63f5419d43f18e921d34809835f1b1617bc52b8441087a0f241e083f10172360c08d874b0dca1bdc193832b1afe366402d8b6d07fa2a7c4e68b19071635540b080fb145a34921fec30f0e8e0fec1fe875d11ae36548708fa11b2117be1f880b92026360c1af8d8b061e046c37c86ed070e0a3c6bf83a5075a016c1da83b1077617bc165832b1b3224046bd841917721d748748d94920336646c1830f0e8e2db45228bb907fa1d746ca8fa11b2224048704a458e961b9437b83f3153e27341ac83dd102a226c3ff8373021e28b608b8593187523c64fc8a4507e628222f7c05b1b02432c11a8a2d20c10fc61af8d8b2026046c3a6874915fa35fc1f885ef087a11041da88f095fb362c4a3874d0e9242b46578afd13f229141f98a09076a10f257ec74d15f932be6c5874d12922bf617f82991b0d295e8ba8b2c929345dc4fc45ef8236404c4a3835f0e9a1d2413e83f1082e10f422083b507960f242f749478e9a01f403c8303116923c63a381e303ce085c6aa8d9507162c6457a85e315f917be02d90131b060d7c6c5830f02361d1c47889471632235c57a91730fbe224c3fa833b0182035405f8d910bde3e846cc875d1b29251e47890131b060d7c6c5830f02361d341fd838b148a32bc6aa816100460b8c6c082ff18e20acc1358d970d06326a478d0131b060d7c6c5830f02361d344fc8ab316de0e2c6aa816100460b8c6c082ff18e20acc1358d970d062d821f8cd7f00b6404c6c1835f1b160c3c08d874d0e8e45b46bd83f116e22d544fc88f311e22cb41fb8ab322e6361c3f387e307620eec42e888314ae25dc3bc87ef05b236041718027045a08ec18381b9012a349427a8b3b022a04446c784d700250fc68b68d7b221e0d7c8b48d7f2026360c6c5811b0df21bb48ba83a507760fc406080cd01aa031c1158cbb1b2233c487b80791f1d0fc68ba838700b60c3c8bc83f307e225248b987e710ba1ea48bd8947015145ee28a80bf0daa039c6cc851b1b2145ce02d9172a2f3016c481833b0ff2220c3f19173a0c20a048778d80a2db0d7c6bf805b2026360c6c5830f0236074420c80d1165a24045dc833b20ba0fec3fc851511061f8c14386d50d8e3662887c35f22d2443c0f18d7aa2d335fc6c586f90dda35541d6838b22ab45d4559510f839635fc02d90131b060d7c6c5830f02361d1c37c86ed08320344596890117362ee48ba905d075a17b40f88d9486bf404c1af91551b05410614c82fea027046c8099167208207ac8b68410a083046c8099041081a42e62138d86a083046c8b6811b202642346bd91670df21bb420881ef1aaa41041d490b9056e443c65d5041a2ce10440f98d9503de35540e580b3211a35ec14b82a1208242b46be8cbb1d4636048658521062e42f2809cb6d2026362c8b983f31959404e5b686f90dda22fc8b4829f075a404c8ba834b22ef29141fd89e6a2eb45d41f683fb177145d658c83f3158d404e37a86e522d20aac15c8661117e1be4376829f075a3764739917320261944583501396da0cd41ae901307b145ce8b68bb4a027106c8098814a2db0d2c5205169917e2db437c86ed074e45a41a58a4522da279a8b4c6f90dda0e9c5b69169158e2ee48b6c3fb1c8d45a637c86ed074e2db472383f307da2c628b2d1510cfd456e1fb8ab2a167409c1b8411b82362db24b0c223088120e616d87ef11061f8c87687ad8cd21b3a1b0c1ef07510d7e8b381eb2292445c716411b8df21bb41b0881511361ffc1af916702361eb445f883907520a4c4b086d10679258637286f5052e0a8c33091650eda095464b47ad8236361a166c7170bca1d8a08dc35f22ce0b94833811b06c2205444d87ff0e8e445c85c9083228a072c0f581f31af635546c090cb1b2a0b348598cbb02e227344b789b3076217b44b090bd0ed90d7e08d835f06c2205444d88270f5a38bc8ad82ab1bb2106c8bb515b86be391a3d6c11b06be362c45f8d6705ca0f4c70b82cd06c2205444d87ff05ce0ba468581b31a7e03bc3d6876d86b20dc208dc35f06c2205444d87ff05ca0e1c1ae876d10720f4c70b82cd023637d458bce4705320a7c6ec82e71c5d046e1c3883905ca0f4c70b8075117e359c723811b05ce0bb47178d0b056e334458b81cb03da07847378dad217a363628e8bb78efe398a58bc0db117e359c03d8747035606bc0128dad039e42f428a80bf09ee0c94533ce630a3e39da1e9c07b07a5046e723807b05ca37641b882b10556) (ReplayFast.packedGroup 6 0x72c05d80b90166015c3a38775231a37d46cf8171228e471c8e48ded07a60b8c172802709ee37ec03b91cb112a1e640418cfb232a37bc20c830f20b9472e3d187cf01520fd410251c98016471c8a390ad03c2367c0b881eb1bea46340e5805700ea0c5482d51c7805a00bc67d81b31a61451e3a391468eeb02ec05c8775238b148436a9052a3870c7471451c1853e36928d6c6ad237143be20c83408eeb1d1c87791ad0eea0a647ef8e4a8eeb1d1c3ba51ad83d643bc5db9187235a44da8dfcfdf1cc546b603a90ef215a07840e58747062a42f48da50efa30e42b40cb811b03c207ac0e5807721de1ab470b8da1063a385414c90bd1b9943be1c390ef235a19f46f482991cbd46b605d80b9052a1b6411c8de8a1df01dc8c390ad03c207ac0e580bb0172027c73b8dc51c520c5485e50ad8016065c08d88bf1ab6461c6ae877f1ad21ab46bc8791817602e404fc67d0db1002e0f081ed03d622fc0e580b900ae027c0058d571ace35cc065831921ca1e448d680a90f4a220c3f188d1817202cc830828121de35723c8c8bf03d6002c6b3831903c2355c065809f0df21bb413e83ad032e046c02b874d0e9211046b0841911a232ba005c1e100ba002c3c880cb0ee236923c8c09f03c207b445f81cb00ae1e4418c9077208205c46948dbf036633cc03891bb0fce217485651bb817202cc830828121de368283bc05721c621743f38281001a001483b400b813e07840f681cb017202cc02b8791063246ec0058dbf02e2438c42e87e720c20a048778e22a1c7015c3c987b921c546ee3c88319013e07840e580b900ae032c0618cf3036646546948da102de03bc83090790295002e3c88319013e072c05d80b900ae46ec43a87a70fca0a04143800b0cd202a436c91bd8a42414a8ddc791013e22fc0f586f90dda09f41d691bb236646f458e50c3a1860a1a8dec1e1017602e43ae91b8a3771f4c3c8809f117e07ac37c86ed04fa0eb40f080bb01721d1c57d91b70eba23848dcc6d51b891e4604f88bf03d61be4376827d075a07840f681cb00ae1d1c8b58dad1cde032c0b8805f0f161e3c3c88893110621d43d987d12366053c57d85e5040d46de3a38afb07e62ab28dacfdf1b6546ce3e987b70396015c0b8814f0bbe081a8d7c0a908061e9c892c875104123860e59124813f027c0cb811b03c207ac45f80570e9a1d246ab8d6701960c648d78441234e106465788e107f62422657c8bf03c2355c0f58d67083207b46b990e5039602e482e82e507a635741688caf166546be45f81ed1ae643940f58d67063207846ab80cb032e046c0e580bb017202cc02b8747235a02a43d088930f2e46bc677802d010a020c27c82e509e60f4c6b48d5d0d5a46c636a8d78a10b42143d051af917e07b46b990e503d6359c18c81e11aae032c0e58057017246b405487a111261e2c0d98d23005e05cc02f51ad80ea01c46ae91aba32a33ba872c7470a3a439204fc1e103d602e402b838b22d636b4065817100be1e2c3c68893112a1e843cc91ab013e0c341898e2f1c2e0f4c8ca82e50106342a8d5c1eb03c236b406581ed1cde072c02b87471fbe398c03b91a98a3a02a28d3ce2f071635828d2c3230f5d468e07a81d500ea0f541c5819d22f6468686b87c4a33f0ff4596508f802602a4847876ea33b1ea416a885d0fe5466e6e88e1100fa42428ccd1991b310bde11d82f6a3330f547144833910620ca8cbc23b0605465603c82f905bd464e19286d4a32343ec054518f912a1e8c0544fad8152151c7d687a0a31b032c0618d9f035e33ea8c5c0f101de35fc45f8d5aa31338441ea8e2ea30f01f419351859faa107a17bc07d05ee0b82820c16f2081460e8958204a3032c441fd8ca6a2cb1bd43769164a2fb015c061917ca2ff05bc69d517d81060184894879aa2f703d40a551798bbe321a8bbc1eb22eb0c8c208516d80ea0b528b4d04501fa07228adc3f30835443e3a68307060a438618f82e2a16b22fc37c86ed0316450c1d350ad8f5202a428e877f1b65205e44b8816a12b015c06581cf040a052c86b87d099d71d343a5904501fa072404088bf19d6348c820c1731aad40e642e879ea02742346c15007844e18ba7eac88910551df63be883e864f090419382e29b2f1fcc0098d2590ba1de2657c8bf017607b436a8d730eba35e2638c041039130ee43a87a6977335c46dd817119bd2dbe2b290388f0b1e144234b698abe185a5adc42708192c66386873090a7225c4294afd8d7619fa54fc4c70ab1205680388149113222c4444a458f5202a24e6cd8b117e359a4a4d08d2129251e6b28843917e361a3f5c85110ce228a2f7c89710850fc60b6837286bf0d641b9411b8e8e046c809835f128e0fc445f85ef1c5e359c02c87eb1b5a03440e78949017202ec0f68e6f139a385c17190ad004e37d427b830d1cc601dc28e90ce939b2734516c6d51ced27362908a2c929322fc2f78d670fd636b40e780591c5e251c3a6874b0e8e06ac011802501fa07244e68e171292454473b8a2d0a2a147c27b8e62945b0c2c03a8924929338bc70b830b128e1d1c05e84f71cc625241978df50f5a31c24a4ce2f1c2e0c2c03a80d1129239da4e6c8bf1ace073c06880590e8e0f4c1718095017a0c2419584f31cee398c03b89498a3e433a3f5c9470bde38bc3a381e1035606bc01180fd1a16)))) (q (q (ReplayFast.packedGroup 6 0xc6484a8e2307aa2ae485e8ab2a12b072c05d80b901661d1c17182df004e0b9427b905d0a3e3a1a832c05706320e2c06691b716b601cc00581cb017202cc84a83ef20ca1d7429091aea0cb41948cc82e505bd2d6e18c800b039602ec05c80b316b645cc3f18883103e100c3ae86d51b310fbe3a383ef1559441e8838e6aa3ab1ab470b51b98636015c066911ea36f02ec05c86d4a20f02e40a08065001621cc6bd91b7017602e46d48427158246e284bc2e31b412b0635d833c912f01940a0800b01722b0451688971b1621cc6bd4a2d83ce07cc6d64897817205040328ac1220e105c16780bb236e28b407a80730396015c3a388971cce033c28c80a90f4622543e18fdf212e398a8e4c4a90962018a44bc8d701ea050402b91c905061f9c42e877f1cc616dc44b51c9817602e437686f70cd21b6473b866d1ce6131c8e2c5b10959225e03981cb0f92067a43ec89710fa1b82516c31b145946de1678065028202ec05c8873081a0e1c84a831b2371425602b81410396017484a51079cde21cc6df4ac1859e01940a0800b0df21bb41f583ad15822d6c8508e9ca17b072c05d80b9220e0a1c3f3885d0f5202a436190bca20f02ec05c86690d7a1b64754503980e60c6405c80b300ae0f5471182e305be465411682e51a320a04061802d010640e43f350a187160c640a081cb00ae01740f39095977245ec3db88750fca46ea5adcd9503ce35ea560c38b07d6050400585dd03ea46dc37686f707de0fcc1088b030bbe16c457643ef8bba050437686f7157217ac2d88aaa859f01940a0800b01721d1c37c86ed1afe367c43981e7075a37d470282cf07de1e3e3a391b707da0fdc5ac42cf817202ec167878e87f31d1c5608b9f07f62c9a167c0651b3e079c70280b9028221cc6fa800b1afe1d1c3ae82cf1bda0f545ac83ef8b6e441a167c0651b3e079c70280b9028221cc6fa875d063a451c0058d7f00e6072c05d80b300ae1d1c17182df004e0b9427b8dfb0b6e2e7c6f884351bde033482e4065859e0fe403283ef212a0e1c5ad8df0a12b0b3c1fc806521421fee0b890948f1f1b5470643ef87f202ec05c86d5067901960b880cb00ae0fbc8e291c90fa21f4c44188750f1e1ed43f187fb00be05c40e58057000605342cd8171019602ec05c805700ca12c48ea919b062643b433484aca3ab032c1868340a39305c406581cb040947160b880cb0396460c85643ef87de0e1c5ad8e52a15b015c85643f9859e05c400583f9239247146c551c983960fe48e4817101960c6483b51c987f2002c16781711afe471607a9094a31b0f541ff43f983ee050400581f5059e46341fc8df48f3b44a43fc43f98f3a33ec0058d7f059e05c406581cb017202cc02b82050f9e1f4c1fc83d510ea37b43fd82df232a0b9419d8dee8f3b002c6bf8073059e05c406581cb017202cc02b82050f9e1f4c1ea88751bda1e748e0c2df23670b9482047cf81ea01cc3e7819ca31b07dc00581710196072c05d80570e9a1d241c58d8b1c8e235c03980f5231a081422087d111061dcc3c787b5029a166c8d98061002612c422384a6a36700c41558dd8859f105c167918d1c05235e05c80b3045a08d446b518d870e10341c58e6aa31705c48bec0cb21cf015c03247cf8e8e1f143e18883112a1ed43e7814d21b3081c2cd86110c0d42b6018805ea08300b404148e182e2032c18690768eeb38a417b8de8859f0b3c1f7c74d0e9607dc00581c500ae05c40e583ef22f61ecc449878b0f6e21d43f281710196072c05d80b900ae41dc02f830d06260c6c002803123360a148ca86690db238a21f7c1710196002c0e580b920ee0c341898d83232a3602167c00b02e2032c0a081cb00ae1d1c6bf807301ea45ec3db87b510ea220c3d387c5033a067c883807303961be437685b71c0a07cc1d68df507fa0fbc26e80a88017072c05d80b901661d1c37c86ed117e07ac0f681e1001642b43ba82cf075a46346fa8e051b3e471c8e48ded07a60b8c172802709ee37ec03b88e1083246dc6f791b3232a21d467d879d010523860b891c7231a081484a87d3231621d4698879d0366020c67d42cf817602e48c388e120824714167504180ea01dc89b42cfa30e1dd485681e103d6072c02b82cf1c2e3684065817121b202a43d290411106000c87350d9a30e02ec05c831d0daa38a2820d0ad03c2461c6d0817101964212167d0ad03c207ac45f81cb00ae45f4167904102e236a46d691ad062a00b405487a111261e5c04182e923810b3e8be8775215a07ac0e58057059e000c8b5814b062a43628bec0c322f9474e02b905aa3a30c541858e2e859f07ac0e580bb0172015c167917d210a02a418a83171459421602b9084a35b33cc0d98d28a2fb065c08d81e1017602e406580cf1b6e33cc83791ad1b650b3e0cb811b0396015c061917d059e416a8bec0c30eea42b40f581cb0176015c041917d0f361e642588883112a1ed43d1814f0152166c18a83171cee19f425648e1a30e42b40f081ed03d6072c02b8e6f1b7e388c0658075062a474405487a111261f3447084191cae0a7c71e51d183da1d1c8e650bd8daa3aa23bad0ad001607840f681eb03961d1c3ba8e051cde36fc8c38e231cae01d418a82991bc642f48e6d1cd239f3f7c74351cd817602e428f809f1d51472e3568e868eeb42b400581e103d6) (q (ReplayFast.packedGroup 6 0x5328e4c29f0546396a8e1c065230e002c8dcc11b22b23662273c6ad09cd1f3e0058065230e36040e5805703e235740b8917b0f9e0fb410251b5862a470a8d7c74d0e960712829c1710f9d3eb63098fac945b019405d80b9145a414c717809f0141414e51680bb0172414c82f86d51c85414e0329187145a384418a800b1b060f5486581cb017602e402b874701521e8c44a87c30fda20dc7ef8e33176e027c72186ad05b30b6435c84e2976f0c541ea800f0022068c26f82da945b02ec05c86d514592c5e28f91ae945b01948c380a120ca2c5c00590cb0396015c3a38a2d176e36646e2919903c6079c6bc8ea901ea414c05487a3112a1f0c0d185b720a12ede02b800b00ca2c5c050918720ca28b45db86a7205146c63a391cea35f1d1c84a8521235d40a63529136976f432c3a3811b176e36840f38e230eba31e42db9136976f072c3a383d516e21d748148bb70fda22543d180a9212a46be0f391cea053147c05487a3112a1fb45dbc2eb05b128b68c390cb039628b46c58e771c2e39bc6c680a90f4622543f68837176e1ab42db84e7002240a258bc7490e9a07dc03280bb01721b540508441230e002c3a391af162e2ef45ce8b2f176a0b447148d811c2e1d740cd83fb1c4607c43fd8d5c962f461c20c8b171c2d46be0329187017602e436a80a120ca1d243a681f70882002c0e58057235e432c82e8bbd165e2ed436191991ced46be20c8e77235e147c5db51af801601948c390cb039646ae02b90cea33705c48bd51079cde07c46b350bd8f4202a284bc41907aa27b2832d1d1061e385a484c0a9219e1e8444987f521de385c1738dd880cb02ec05c86d500c9235e05c80b3045a08d484b421787aa2d42032c06503de085c44bc89706360c746fa48979c1a0c6473b42179d46225c03281ef042e002c3a388d71c0a39bc6ca89091c460f5483290698a3e473a832c9091c4608d40058d9500e6072c02b874701521e8c44a87ed05b6410635691ce9213002c6ca8073039602ec05c80b300ae1d1c1718027045a08ec27b8de31d0e00c428f90bc91af225c03281e303de1d343a3874920d21104820890920ca235c6cf8df51bf637bc3ae9106a1cb10645cf48d7a1ca1d243a681ef03c6110405c80b30e8e08b411788d705c6466c3ae8da11c32441e20c85b7173d439629081cb00ae01cc05487a511061f8c3d088930fea1d243a681ef03c61104140838723561d7487291071b6616dc3c751ab817202cc70b8e2f05be45ce172833ea1cb1d74883841921ca1e3a883c0730a421d1c5cf91b921cb16dc71949098e921d3403281ef03c61104290800b039635fc6c58d7b1b061d7420c89092371410603281ef03c641a4290800b039601d48208d7f1b1635ec6c18419237141a6290889700161d1c834811b1afe43947ef9158a1cb002c0e580bb017202cc02b82e3232a009c1168cf100e200b485ec0a9214323443d0866911261e2c8e45069a08201940f18e21001602e43a6874b232a0712832c0bb017202cc3a384d509ee009c1719136a083148444b81cb00ae01cc05487a3112a20dc3f6806503de1d1c7ef80730a4240e46fa88d71cc616dc167c6ad059d40e63ae83d51aab1a9c5b843ef8e8e0fbc6d64b5b8d5a2d5244bc06503c607bc10b800b01721d1c06580cd0186033c6bd8dad1b7e37146d28cf31b6e46548378da107df36cc1ea86ad0b6e2d52032c21700ca002c0e580b90166015c6aa8d5b1ae601cc1f790e5112e35741718027236e35e418d8b5b11a2033406191ab1ac12d6e05d86ed0dee19a42d884ae91a341a4141489780ca02ec05c91b100ca356c18982171ae643941f7800b1aaa01cc0e580b900ae1d1c3bf8d690b6e1ab463c875d1ace21cc6ab80cb01521e8c44a87ed106e0b3e16b86b909c9085e03281f11ab607cc6b381e71aae1be437683ad017602e410b83fd0f1e46c46b284191ac20fbc0058d5500e60c6406581cb00ae0b3c3f3885d0f5202a426e877f1ad10b3e18c82830cda0ae46bb421780ca07c46ad83ef0016355403981f31ace0c640f38d5701961be437683ad039602ec05c80570e8e085c1418669112e1b646b08d791fbe35a428f80a90f421e8c44988950f2e1fb41678d5d07aa1ab416d4897801635540398d6703961d343a483350882295c8db8d790d7e46e21f7c0b9016608b411a82e31ab9085e02b806503e207cc6b3800b1aaa356c0f38d570196085c18c87df11261fd41f78341234d0fbe0f8806503ce355c065800b1aaa01cc6ad81f31ace0c640e580570fce21743d480a90fc6220c40f87ef0f3e02ec05c82cf1aba08d41ea840105b61b0c8d842cf801607c46aa807303ce355c06580b901660b7c8ca82e5208233ba10bc0730632072c05d80b901661d1c46887e70fc6217444187a9103e02a41ff83d51aba0b8c01384f71ad2147c8d840658df21bb40a08065059e225c88383eb07160eb45ad906521420e2c1f58141001607d481c80f507160c6405d80b90166015c1f783d5042e0a1c1408669045a1b641718e290eba083c566421783961d1c3f387e310ba220c3dc881f02a2100c2f285eb07f2085c57750958e8e147c8da503987d6002c0fa8e571c7a10d481c8aa4a0cb01941678897220e0e2c0a086f90dda0fac1d68b5b00ae03348db90652142425475450a1871642845ad509580e6) (ReplayFast.packedGroup 6 0x15c18e80a90f4622543f68e052366388c35683d5046a0b6a8d9d1dd03323aa428f807303ae015c18e80a9236638f48f8c07d063a433c17282e104760bcc6f151b380fa1e84449879723ba01cc18f919505be46cc68c51ef8062018a8f5c07f23d547b622680db0a2547ae29180e9017d47a66ae8da101ea1fea8f3c0950a2547763a38fdf23b9478e0168086a3bb16dc74244d78196033426b8db2a28b10d472550a19d021d2c3a4862b1b66184c5af483980ae01f419382e31bf6009c116823b063637740548031214106663a38fdf228a066403980571d0e477429491e306120c941978331065638f47028e6f1c46033411a81d723ce137441c51e78a52479602b8b3aa3c745748eed1451d0e01cc02b8e93019e145c8a880bd06120cbc198832b1c0a39bc711823503ae2cea8ecc4271cad019602b832705c6381411d831900ca378a8a2d1510b6e07640cc80730e8e3f7c8a251cd819a030c681514586560cbc1928309017a015c70c8e331bf6033411a86cf0cd223442f68b729cef20ec2a14b3b8f5a234226bd08d1c65066e687830305d2425a0ccc199033639dc26b914506622cec73751459ae6002c59d8e6f082a10441c384170ff636fc8418e5689af135c8a2833123c145168e584d70b6e39dc0cd800b2102398c198841508220e1c20b87fb1b66420c7254e77833239dc59d8e6f0662451472b4b3b80e60f54711807d064e0cac59d82e31c0a3a1c1168319239a457474951cd80ae033c28b914b11a139de26b91e1066216dc73b91cb8a5e1b5273bce63066239da8e1c3310da939de8a28e4a89af16dc0cc807307aa477c03e832706560b8c1168b3b22ba135a59dc07d06560b8c01387470a5e13da26bc0571d0237ec29980cf0a320c6436c809f8cd2234204ec32b0da90196054803123b1002e05c80bb0016027c06180cf00ca33c46c8906f0daa470a032c0bb01721d1c04e81e503ce1dfc26b86d500ca2cec7378e871d520f545ad4b3b80ca135c3bf809d03ca1d1c59d8b5516b239dc3ae91dc9cef02e405d8d978daa3a8a59dc065013a07941ea8e6a80cb01943e7d1871c41135e3bf8e85013a079c2db8e9c8803388c67f8e1d0b6e41bc70c409d813e033406580651b4a02748548da8813b027c06580c319e6033c6db906f1b6601948c38da1236e371435687471b5a02741ea844916aa36c426b85091675027604f80cb018633cc0678db720de36cc03291871b4246dc6e286ad019a369404e800b219636b41f783d51b7e07c46ab80f508020a5c6ce440180ae00c41188d9705b5027e03280bb01721d1c2008fdf013e470a200c00b00ca461c86581cb017602e402b84010f9e078c0f281e7213e473405487a3112a1f0c3f68837013e1d1c7ef91cb145a2edc07a81a307aa398c35684e709ca004435c82d6945b35e45168e76a3971d1c70b91371c4638a4829c75d0d4a31e2516c0f507aa068a3e7c401001601948c390cb039602ec05c80570e8e28b40f981f1213e46dc7ef87cf23961f0c44a87a30152436453383d516b22d5482986c31b89472e0cf81a101ea0f546b347cf817202ec03281f3213e002c8c390cb0396015c82087cf01512ede6b38d69176e139a516c065230e472c8db80b90176427c7518317145a42a470a51cba36e019451691cd0802002c8c390cb0396015c05491cb215207bc751800b00ca461c86581cb00ae02a43d18895106e10043a391e31fbe479400780f509ce35a28f2d1e31b521d1c7ef800b00ca461c86581cb00ae02a43d288830f6a1e8c44a88370f42224c3c584011aca475c0b8859b23ca139c72551e58176015c2238007094e12c403051e380ca461c70a51cb8f46225441b87c32196072c3a381a1033e003c71083d51cee3f7c2738e62a20f1d748e54d558f5602a2200c00b00ca461c86581cb017602e402b8747080207940f391e1213e477c8e680a90f4622543e187ed106e46dc7ef8b1707aa4334743875d1aa943361ea82d98d5a2edc16c50819ae616dc6b44b179d5216dc828440180ca072c05d80b90e8e10040f981f1213e42048668fdf013e299c1ea90d920a62c5a86ccd790a3e35a2829c05720a543368c3809f2081427e84f8315062e027c73b509fa30e385c04f91b4a10310040f8800b00ca461c86581cb017602e402b874701521e8c44a87c30fda3f7c04f87cf2102067400680f505b643346bc508188021f3c3d288830f6a1e8444987cd03e617740e5874703360f5486c8dac8f9f1e9444187b50f42224c3e681f300ca461c70b87cf1b412c5e58b8dc4a08344dc28f8e288f2346d48834401801601948c390cb0396015c8ef91cd080207d43c88ea3062e02a43d087a51126220c3e687b5208235cc84f8dbea08301948c391df001610043c88ea3062e473486581cb0e8e16dc7ef8db31ad205c484047918f220192200c065239a461c8ef800b2196072c02b874703de47841ea831501521e8c44a87c30fda46dc0ce800d05aa0b6c172840120823aa2200c00b00ca461c86581cb00ae02a43d38875104228b405680b90b6e41443ae8401082e0d4a8e6c0bb01721d1c36a91bd239941463a39050a3c31d1c7378fdf0b6e398a8efd1370b6e388a8eec6ad1cc5441e70b83171ced4366883817121b2475a84fc171040a427c8bd51db815247663d088930f16018a8ebc05702e2))) (q (ReplayFast.packedGroup 6 0x3f7c0eb8073001647048299137063e20e28e0ce931c4603a43ba505383ae066400587470eba24ac2fb861120a602fc18f8e1d238212c42ae51c18c220664039920509c213e42ad5053832e1d343a580db01ca0712748c1d700e6015c05487a3112a1f0c0cc9242976f075c003819900e6015c3a380b7017a2edc44b80a90f42224c3cb85251d263a643ae8b5907aa38748e0921a976f001c2948e90800f001c735409f912a20da003c0070a2a146c28b919320a1001e0eb80070a6e0664039800b00ae1d2c3a38749013e183c305859b2326225c05487a3112a1f0c3f688371d46380c7ef90e923e62edc31791fd01ca1dd603e831f017d111e03f84f2813f14c4003c19900e6015c3a38007239e1dd47378df503b23f7c7319193112e3a8c05487a10f46224c44a878b106e414c2238011240a12c404f51cf8e8e146428b91ce8eeb075c003819900e6002c02b87472326225c05487a710ea21643ba8e051c1a1d745ac892b0bee0f543098ded1b3e0c7c07280be8eeb1d1c7ef807303ae015c05487a3112a20dc0cc9237248e1dd41ea8b5924963a8a3bac7a710ea21643d18895106e075c0cc807324921dd2923c4b100e6075c02b84470022027e04f84a8a46f1e8c44a87c303ae066403992372482491a925c4e72495491e3a38fdf0f46225441b819900e61dd491a924680cb015c05487a111261e2c031800511a1001e0cc807300ae1d1c05b80bd0a2a019473781d91fbe14cc73188971d4602a43d087a3112622543cb87ed106e414c0038011249a0b3c70b524da32a0b7c68582e509fa021a829c4e709c2385c27e91951a15019628a819900e6015c3a381d70a66225c05487a30f4e225443a883710b23f7c032924520a649241ea84e716b2492e3ae8e86a49314dc3a58747248e1d742fb853b09c22fec89b91950a1d491e7438e2309c2465427e8d18a0a7015c0cc85330a2a01cc0eb8897015249143d3887510b21d1c7ef905300ca12c43d288830fc6111c00892470b3612ac3348282a48f075c28a92391d39414e3a38e051bf6414c70640658e8e3f7c3d18895106e066491b9245246a075c28a80bd016e06640398064a48b1e8c44a87c303ae066403992438eea49061ea81a080cb019474384e71c4548e63ae85f8a46f1e84449878b240948d63ae8c7c842f14dc3a4874b0c5606643a38ea91b8a1dd43098216a443342c8ca8e16801f003c0cf4ac18a4e02fa0ccd23524720664560517381ea475a0ccd239246e0664005922122e6065c3a6874b245a48f4191923f81d202fc03c81c4a46b488491a8ea2a2c73a8c198800b08221d1c3a687491f42458a91bc5370332002c910923724720cf491ec7470c161d2c3a4908d0c5d48ee05490d1029948e68b98e6aa4671d1c9195237a44248d68b991c31cd548ce7338fa11b5948c60cb81cd222636b4917c39f082948b63a38fa1211a399a915c747244b01fc27b52218a62066290fc6ad16d945ce0cc800b0e8e1be437683eb22e6030406580cd0186033c90f921d07aa488403c853124461dfc9128fa11b66367c8749193075a355c6e292298716489e3568ab2a44b14c41f585dd0df21bb47409105241a37fc1d6838b23262acc3568e98a4470c8405f52218e8e344c7d08cf2a43f1d1c6d28fa11c6d48763a3921b1f4236848ca8cf2a437344c8ca8e1ca43338a48ca8d1e85b31f0c3f6883705b145ce3a38fdf22e5485e28d9215a3f64142909c6b305a9481e03f874709ee1134279832123d602fc06d8fb6a2e745cc74247c58f6a220c3e2819ca2e706648b992070a2a0f5428f851709ba484c8fd8ea2a427002c28a83eb0df21bb4909919324123834874838b075a2aca909c3eb00161d343a386f90dda1d2487483ad07fa2cb42208fa11d21483e20c8b2ca40f45cc18a81d700e6015c05487a3112a1f0c3f68837240e06642988ea323f6483a908c3210da9483e3a38199001614c4307859b22e60c5403981d71c0608d48f991e5241148368828d6ca417015c04f5209a1d235e28f9c1d700e647ca903c2d91d09481602b800700c50b661ea831503ae01cc16c51ff8a6a47ea36cc6d91d4547be29385351d3145ce3a38fdf03ae0664005874723f247fc8b9851b0a3e41048748e8100fa0c9c86c8fa122460e2c6d988e1240a38ca8b9c7cf23fe06648fe92070332075c0398e0300fa0c7402b80a90f42224c3fa800b21d238ec8f7917305c147be3d288830fc61e84449878b00ae009c116823b05060a04334838b081e356425891eea40f01f40cc800b240b0c7c901c74b0e8e1d24298860b017e03a4072862ea3fb0c7403981d700161d1c6f690e90a6247f46ae52018a4e183a8ffc19923f23a8a8fec60f01ea0e2c2cd91208eeb1e9444187e30f42224c3c58e2900fa0c9c70683eb112e002c02b8775063e08bc85682e3050205ac0118387071605846bc51fb865e1b528fcc535013a38828fbc30f063237ba8fac535232547ce07a838b224106663a38fdf0331477635e8b6ca19b13e42a14199833247747548e87219a032c06680c31b7e38f468c908d1cde465471191d98d5a0f545b65195863e4652866d1dd1d0e4334737819923ba0cf48d9c00b0646476420850cd83324774754851f00e6015c0eb831d01521e8c44a87c30fda20dc8d99187219a388a8d9c19923ba3aa428f807303ae) (q (ReplayFast.packedGroup 6 0x3a8c63e8d978e8e1af48618b549257004410b8a4f000e0664005874d0e8e1d241998e2915ea47f4272875d125602fc073844121ca36823d6ce1d1d3201943348b5a80cb01f405487a111261fd45db88d1070e08b43c782e105ca0cea008ca4f2052001c03985330022474403287ad1be90196039805701521e8c44a87c303324902008c5330022027470b40119b2e293c8148533042e0c3c04e91371bda0194258807300ae02a43d18895106e14cc0cc86d50d9e02bc9058559002241c2814c1d7039a48cc5334d97842e293c6ff8e1d1cce0c6403e832b05c60b7c0eb822d05ca441a63ac67f18e9293e52785150a36145c82892172386146c28b9051239e14540cc800b0e8e1be437686d5065644dc7ef90e91cc637ec1d68d6918f30f541c58aac949f001c814833d205206643a38a4f230e431c5ab83d51c41293e63c800b0e8e365c8148897042e0664039805721b23a8c6fa90c716b601f433490cf11a20b9452750d9a052225c039805701521e8444987f5042e06643a38c7d16ae430e1f9834098f340a40cc90c3230e31e4863c7471d46385c7ef8e9098f3461c8148199032e1d1c29884e518f2431a861c53114ce1d1c0cc9029042e3f7c44b80bd016e01cc02b90c31d46398c63b90cf0d5a0b9416f8e16a18706648148531017a02dc86c82e305be08b417291071c1a430c702510780e6015c05487a511061f8c0cc905d05020e1c3c750d9a05206640cb874709ca430c863d19916ad430e3a39234a053454c81490538a6647ea814c00b0e8e14cc8148d9783ae07546cb5029a05214cc03990531bea027418687ad1c2d414e814830f03321d1c82985330d9e1b5419580650cee12e47135029800e01cc71781d70a6602748fd8e111bde47dc3d6c23523c901960398ded0f5a0192748ce630d5a31da5adc74718fa31dc35e8c72924f45341898dee842f38ec003c19900161d1c0038321042e14545ad86d5237a3a8c28f8e9101d202fc49586c3124d3a463a38e931d02481c3054b5b8a2a146c28b9214842f001c190800b042e2d6c0eb9231211a48b45334b5b842e001c190918700e6065c00580570e9a1d2c5ad908d0822105420b8387073e40a436a8ea323d20c5c05487a511061ed491f8e90a05301cc02b909f21520c5c05487a511061ed42928e9180ae36dc8cd8d6c96b7085c0038321230e06640058af50daa3a445ad902921853a467338ea301d247ac74880bea0531d1c81450c38e8e38a470b8e1d0eba03a449580be95eb14c4299909f21522bd427290af8e8e0f543ae8b58a15314cc2928e98a13f149470e502987aa2d64475875d017e03a474c47918a6a14a47494217800e0c8400587470f22085c0eb81d5246242346cbca67215e359a10bc217000e002c1908415073e0e1c854908d0f22461c8148d96842f1e4400383210332002c3a3821723f62d6c7518e6f1fbe480c748ce911cc52d6e19091870332002c3a384e51c420f54475920289cb1d1c7118ea91fbe0f545ad8e86842f01cc02b8791000e0c8484f80a90f46225441b918703321d1c86184e50f22001c19091870332065c0058747042e039405f88eb12561d748cc42178f4e21d442c85dd000e461c0cc8747042e1d745ac85f707aa184c6d050c38f224844003491189fa24423c8c0070642461c005879107d6423420a90a924620e1c1cf85331d4640a603980571c2a0c5c05487a511061ed46b2917b02e236a23c8c7910a62299a3c8c007230e14cc3c8819900e6015c3a380a90f46225441b902909cb385c7518fdf1cc61ab427d84e4a053001c8c385330f2201cc02b80a903321d1c9228c792052414e1ea8b56a05314c47114c79a30e1d1c3ae8b5918f20f548144a6783ae0764737400780161be437680070646104420a84270752299c28a905323260c8c75191bd0a3e44148f590e91d0d414e28a8537247a473a533c0070332430c53391931d460c8c0058411084e1d1c7278fdf01d2392c05f807d124e1ab470a4a67a186001c005908d03321d2c3a387490a6e48f43158a671b3e38143098c6494cf4234533832320a6365a861d0c3000e0c8c0058411084e431a861c0b7000e0c8c005908d2186480c53350c3800e14cc75180b70646002c20884271be20c8c005920320a741a429b800b064610541c3908d0e961d243159053236541a600583230822109c8468da8a0a701cc02b831b03321d1c3098c6918c61af45dbd0c30151299e0ec81cd1b7d20e61899060800f1d1c41c80070a2a464c167cfdf14cd001e00388391cce01cc00580570e8e0b3c73792330a4e07348c9860f112e166c05487a521d2220c6b387b522e50b3e00388391cce03a46fa819900e6002c02b874703b22edc8c988971d4602a43d188950fda20dc7ef8e631d2202fc18f8e17046a0b3a748c74700fa47544934bb7800e20e457ac5251ccd20e60cc800b0e8e1be437688390a2a2edc8c98fdf21d20eb486c8ea322460e2c57d86c315e92ede3a38bb7237a41a47544bb78a2a464a41cce031072001c29881d700e6015c00581992326225c05487a111261f343a3860b0c22183c2cd85dd00ba1be437691f3241a3e8487483ad1aae2ee43c7820a9073075c0398057000e2edc8c9889701521e9c43a88590f46225441b87a111261e2c0cc87471fbe3a4441c83d516aa441c5ac48398e8e) (ReplayFast.packedGroup 6 0x1b5419591f700ae41946f691c71ab634c4702807502de451c82d5065814a14cc04e807b117e002c6788747035603f436a832b23ee417c3679065046a01d402b8669241643b428e87e71ae6353442e838b02de438a82fcd3320be357204ec0071b1e001c04e906f9b021aac08d506d9bf641966b48d4320bf0e2c0b7907699e3032c06690b123991b360038d9289ef47448328e1089e71e446ff8d6d1a8e05bc4ab40a5800e046c3a3896109e63a8c05286ad237d029627980a5063e385a279c96100161d2c3a386cd20be461c19082cf19e22d6429b807f09e613dc8f69222a0bf1d1c7ef8961112e1b34003811b00161d1c82f807b117e06ac16780ed01fa0c7c820906d0d5a3a12836c8bf1c3235740ed9068a083015c6bc8e291c1a076c1c5906d208141a63a3807b001606ac07e80ed117e001c08d805700ee147c3568ded1a6635740b7838b02961edc43a87a70152032c0618da1035e33fa82fc00b16b201f418f82df1b330d3405f42cf8e9a1d2c3a382ce96b3001c8dc46cd800e046c3a386cd16b2461c854909f0d5a3f7c2928e809afb35743fd8da099e3001c08d800b1b2236648f5915896b3001c3668b5900ca02f405b896100161d1c44b8cf1117e06ac01180ed01fa0b8c7ef8d7d0a4a1e42678c5251b212d6605e80b7000e046c00587470a4e47bc2968d911d0206ac356802305c63872366c0bd016e2584003800b0e8e14c4032905f230e46d467888bf0356008c07e8b590cd2461c8da800700ca033c28a811b00ae19ec24e906900ea02a43d087a9112621743c5887720de1ab48d8875d0d9941be06780571af2354c756802f02de12e403050699c52388c713875d09722f8282fc0070a6201944b08897019e02f405b800b0e8e33c445f81ab004603b407e82e31fbe35f628a80070236015c6be807501521e9444187b520821ab46fd8d691cee350a820c0571af2354c73b8e0c9afb145405e80b700ae01740608ded1aba01dc1c580a921a244ca678c0cf0a2a02f405b80070236015c3a38d991fbe45646c782f7232a0b7c03b8d7d19e20b94054803109fa43ec043502983b635e46b48e918d5a357273bc38b22612ee605487a1112639da5acc6f90dda0a54527c29f074d28b618c8dec859f01ec0d580fd059e02fa4b0c32522a11e4600380cb0186033c6db8d13035e3642273c02f02de017a167c0db01ca07220ccc52923250296003800b0e8e362c70b807b01490306003800b0e8e363c70c80a5a17606aa032c1db03be35cc45f8d94800f002c00380c1019a033c03280a5239a38dc03c833d0662453a052c065000e032c8344065859e066400380cd0186033c03280a50e8e139c6858ea320de3a42273c2cf0596066400380cd0186033c03280a501961d1c1ea8b551fbe139c85786ad09ca3e846d944e78e8e3f7c0cc82cf07aa01945aa86ab1d190b3e00380cd1c76001c0619221000e030c06580cf243a019490c800b03321d1c167923523810b3e0cc8007019a030c06780650a4a02963a38e371cce3a6490d83d516aa1ab42734065800e03340328529232638ea032c007019e030c06680c1001638dc689832500f2003e29980be800f001c032833d00ca003c28a91c280cb003c00381990e9a1d1c3a48065014a46f410b8791059e0f545aa8b590d863aa47d084411b8a24ae20c8b26859f003c0528747059d029600780a50f1f0cbc28a86d4814b28b4032800f014a029c28a8a4f0016015c02e87470f1e36346fa8e6f0c1e48cc7d085ad0b36359c5dc80f523ae1ecc3db889310ea1e2c3f2805f21da00cc334892a8f1f28b4003819900161d343a386f90dda1d243c789609faf0fe4730d0e90759258674e806507aa06643a38b59001e179c5a89147000e1d343a48e6112c20fe2730c199014a029c0398057070e41843f3885d0f9206826cbc2e913e928b6032800f0a2a293c0cc800b0e8e1be43768e6723f60f546ff8fdf1d021474906910507160eb4556478f9f4243a422083ad07f31e3c1fc4065801e001c0cc800b0e9a1d1c37c86ed0e9201948de82170f223a8c28f904100fa0c9c8d88fa1088242547ef90e9075a398c41bc41907f11eb61dd83a48f23003c52787471d32147c273cfdf1d01085e82f8e4280cb003c00891370a3a47e471140118a2a0272007c007001e0cf40078331149e00448ae90531bfd004610b80110616002c0078331082a0e1c527807300ae41843f3885d0f5202a40ec87910da9004610b8a4f001e0cc48af800b082a0e1c208841700ae387403e832720ce0b8c6ff82e5045a0c347eb400f842e293c003819900e6015c3a390290022461c83280a90f4622543e1883700ca1eb45168ea31fbe398c00784e6945b40a451647ad8f9e0042032ca4f205201cc02b8217000e00448c3906501521e8c44a87c30f5a365c0328e669b2f0664516c07324811eb68c38e1d00cb14a48fd4011949e40a410b819900e6015c3a38011112e02a43d087a30f4a224c44a88830f161fd43e188370fc601943d68e671bea3a8c7ef8e6321da139c334844912573e8c73047ad8332225c3a383d516aa1dfc3d691271c191eb6527902900e606641ea81a3000603b43a38b590016015c83090ed00be0e1c6cb816b02c228b2032ce6b1c06293c814807300ae004444b80a90f42224c3fa821703321d1c3d6892b00ca))))) (q (q (q (ReplayFast.packedGroup 6 0x43c431242cf85a625848dc90e909e6038406082cf1cc6478475186ad21e239bc6d6874b0e8e1d243158e670c26318a167d0e92372432c3c882cf207246c2167c3d521d205043a3851f0d5a23bc5aa85b705b236fc44a87a30152034c90684c9059d1e4687480e1162e43c4366cea90e961d24366478f82fa038437c86ed086a0e940b0801d0eff0d2405f46cd8c561b3474c44e78162258416984f30efe139c24d90f68eff0b4c4b090cb21d214943bf8e631d0e3a341ea875d21411dfe3a4874b0c561454060877f1cde38147548dbf1d26016c069918f05b11dfe3a385b715ea1b346d68ea30c261ab463146cd8e8e0f548578b510c263712279c0070e8e334466b8ce907aa1ab45aa90e91f51139e0be86f90dda059c1cfc2b707490b6e3f680071986334411a83d50d560b6a184c007197a034c66d42d3800e331415b8e14859f038487b40c181820c541898df4818328b470b40a599760adc6c3409d8b6e395a04dc2d5001a08d40d18dfb0b6e3812005d1650da1001e005809d0182026c1968411082a105c1c3839f000e0294846911305a614b416740a58612001e04e80a52292026c04e80070142002c052807b065a10443a4874d082a0e54222821f017e14d41cf80c11ac2077471e4007814a027404d800b065a10541cf83870822105c8c3908d059e001c16985351d45029604e809b00160cb420a839f230e030486991ff16b1026e052809b0613027419e809d0662472a04dc09b014a0274184833c89af21d43d840078182001c08d91390d5a44f2184c09d001622fc1988411082a21cc20b838722ae0b4e3a3807b001606ac07688bf01820b4c3fd81dd1b7d0b4e6ab81d31ae5026e05280c10136028c04e80070016015c6bf8d8305a601f4833832905c60b942088415045a4292169c09d22a62d62060c77f013a001c08d800b0e8e0c248c3832d0822105420b8387073e03043c884d709ce01ec0d58cf101da42340cc8d7d0d5a3a8a060c09d0612002c1968415073e0e548c380c105a602848a9809c85a71d1c279807b001606ac076809d082a0e1c2088417000e046c02e908d19d642d46be82d312f113ce8a88b5881830274184800b065a10541ca841100ae1d343a3874909e601ec0d5914301da1b34222821f017e14543c780a900ea01dc060478f813a002c1968415072a0e1c02b87a511061ed43c7917f02951e3e04e800b065a10541ca8007128d1b363a3807b001606ac076809d22860cb420a839f070e104420b918700ae42341678ceb1afa02c428a8075211202a4694802f210913ce04e830900160cb420a8395000e361a184c09d0df21bb418484e7117e33c48bb91a5084e0ea2273c0cd0196027400390131af50c2604e800b0e8e1be437684e70612104420a8417070e13cc03d88bf035621cc1d4802301da109c17189271af913ce04e800b061210440038d7f061a42e46c144e7814a027419e84e70a2a470c04e44e7813a139c8b3874700f6002c0d580ed004622fc04e80570822105443982e3082e0e1c6758d7d00ea02a43d087a51126220c3e687b5040a052c6ab44e7814a02740038d831b1e35fc273851d0a3e145c6ca91631b21139e0038d8f00ee027400580570152428c3d28b591b02220c19887e322161052052c09d000e002c37c86ed0646104420a842710860ea204ec747013a46fc003809d139a362c3a3807b001606ac07e8d3f02de0294678916b023601dc2738df5230e385c27b86ad1d461e3c8e981dd23fe39ba273c077000e02744e68d8b0e8e01ec00581ab01fa34fc0b780a519e245ac4ab878d112a1e6427381dd039e39bc6d69233035e342c27e808489cf029404e8e2f000e27346c5874700f6002c0d580fd1a7e05bc67889570f16224c3d987a1061a01dc07680570152053428a851d0b36183c737409d8e8e3f7c003811b013a13cc8c38b59117e40a404e84f3230e2d643a3807b001606ac07e80a519e222fc003811b1ae246d402b805d0e9a1d2427390511ad2350c70c802f02de01d484280a90a2a485c8de86c31d023a1c7d08441212a10640c6898c89cf0274279918716b21d1c03d800b035603f40528cf1117e001c08d8d71236a015c02e874d0e9201dc74884e70152147428f84dd0a2e354c7548e9902de3e842208dc5031a10644c044e7800e046c8c38e9100ae1e84449878b0d9a1ab42738d328d9b1e84449878b00ae139c6a944f38d9a22fc69880a5013a225c366874700f6002c0d580fd19e222fc836809d112e0294366904109e6147c75144f387a601dc3a3807b001606ac07e80ed19e222fc02b80a90f4a220c3da8e7700ee13ca73bc0571ac234dc73b8deea0831d1c03d800b035603f407688bf20d24102748ce911af135c67198e110d5a390a279c2e52355027629991fb0a66027445f84f31a63076c6b844f3814a14cc04e807b117e002c6788747035603f436a832b01da47dc02b90650c1e166c82f8ded1ab634c46fd807502de05343d987b7112621d43c587a709e602a282fc5330d9e14cc3a3800b20ca183c2cd80a5013a01ec45f8cf1035603f436a832b01da47dc02b866920be43b403a82350fce482c42e87930f7213cc6b4907187160542279c6f90dda0eb4052800702361d343a387490a2e137427983f91f421102832c0a50a66027403d88bf001633c43a381ab01fa) (ReplayFast.packedGroup 6 0x284417f82b11be113f66f78ded1bfe1d343a583030a1e33ec27e82e913e11fce4218e0483eb15046f683d5014a37bc3a6874b0e8e1d242208d9f08322c9c2db81f51c09150605282cf23ee075c039874d0e8e016c43989270a6a182c2a08e2107aa08d450882e505fe255c16a82b10fe621743d48e4f145b145c88e4a11808201e406f874b012e087488a850a92af1d3417f82b11c59150629a87470c1e166c305861123ee1d343a583030a1e38841ea85411c6e344c17489f913ea13644f845419a2e145c1ea80df00b6075c03980c909fa02a48f989f10f420ba417688931ac2374441d817d008a1504258806e924f016c8fb81d7124e255c1ea88431d26145c5084843924e010403c80df0e9a1d2c2db896103120ac403782ff1086025a508c0731c7a035405487a3112a1f0c0dc84e51a99255e020807901be47dc0eb80730e9a38447118e1d01aa14742db80a912c21e840c482b1112601bc17f883b0962433404b49278e9a1d2c3a383030a1e249c1ea898112ae38dc74982e90b6e27d24c0c74d06061d1c6818d190b6e27d46e482b112c31d3437c86ed0e920e9421e83f892af1d1c27e89f1166e0ba42db8e3c924f1d3418187470df21bb47088cff1c4638742db84fd14222cdc5fd8dc907f60ac41d28ad290e7029416791f70e9a1d2c3a38749088246bc0fa81a180b6075c03987b107aa08d449387a3112a1f0c3f682d505ca21cc0d0819d01ea4202493c8971c6e36dc74980d12351225e28b80a901aa034c6d248738082035c03c874b012e43dc421c4c50a151ec63a4874b0c561d1c7088da11c46387420c85b70c262e62167d1f703ae01cc0038cc319b63314664805b01aa145c1ea823501521e8c44a87c30fda0b541748cb3059e06e465a84e581e20672167c3d50e961d1c3a488d503eb14d4317860a814b364c46680a5000e335c15b8e4a814b02943a6874b03ea079c43982ce85b33a6468f8ead09fa3f6a167c0a503ea079c37c86ed05b20eb44ab8897015a1d343a482cf09ca13248d7804100de05ac15b843f1c2a0f543d887c58d5a467a3d8ce0d1af2016c8d144e5859e0aec27283d5243e38346bc838b156913967148ded124e19b471341f58df21bb416c83ad12ae02940e580b901661bd40fa84e505960bdc8ca82df05c60b9401387b10f220aec33f8f9e8f23001c3a38cc3197233a47d48ce307161e423d8c0730dea1bb43e282bb0cfe210a272c7b107aa13944b047b19c5237b46ae838b0f610b664ab80a5015a078c0f882d921e20e7a4b0c74715662ab4488c6ad162d0e7e003874d0e9633a47d48ce3215e21cc66242d9814a07c40f18957112e072c3a6874b12c20e7c439807312220f543668ea91b7e3a4c28f86ad05b2034c44a87a311de02a2366c5b7215e1b321cfc6f90dda0e7a4b0c7490e9618ac003874719d23ea46718cdb197a1d743098c6892af46dc052492783ce01cc0e58e1d1b4237b46ae851701a6016c1c58bb692231d243a5862b0e8e38746d091df1c46184c5778c6907f62d4246ac7490e9618ac00387471f52338c66d8cbd0c262d42467c74715662ab426c8aa6919b001c3c74873a32a071204ec09d07f11ece1ea9226859f001c66283d510e50296167800701490b3e46782cf00fa0c7c00388cd19a23a8c90187b323c22d6a466c073119e0b3c03e831f05be0b948ca82f705961be437681d7240623ec48888d5075a1ecc15d88431d1637ec74691b10cda1d7465348438e96143c421892711b223345ad48d991b22c544a3c6bd1639249e706838b124d1ece37a86ed0f65249e3a38e9924322c5c27e8ad29223001c3e28cd691f703a4471c525017d2356167807d063e0b8c01191950e9a1d2c37c86ed11a91f160038ce90a3e330c02d87c491b31d1c5798b0f09b22b5a46ac2b7074a05840bc81c691a703a456048cf859e14cc18f86d490871d2c2878747210235b467784fd166e2fec1fd8ad28f8b001c6618cdb198232cc18c803709fa0324169d191010d0b3e16782d32372075c0ea8a6721d2359a169c2d31b1647d403242d3a3ea299a167d0cb000e0b3c16991b910861e3c37c86ed075a03043a383d50f8a37ec6b48e8d00b608d407a838b15722acc3ae86bd1d0e0a24298860f0fce166c42e87b902a11f1637c86ed075a0f5443987c51c060e2c15b8d6489cb233427283f9215e10d472f48cd8b6e42041c58e048f8b0f543a388cd155a2acc2db8e910d5a03d475485310c1e166c3e281508f1f1e3c6684873800e330c65c922919d1210e16991b90df21bb416783ad0182001c3a38cc51c2e37b46ae8e2900b603d41c587b10a62183c2cd81510f6e21d43f282ad1b9a08bc14047b3857619fa3d8c7471c46477c3c8c75d15f50b4e169906f1b1d0b4e0cc83250df21bb416783ad0e961d1c3a482d30a661e44901860b00f2143c3178e6b0e8e0f5446788fb11d623cc47383f709b24514471479183320c9437c86ed075a1d2c3a384e701c202fc03c850f0f22398c8f08e671222342a3c8c74707aa233c47588f311ce420426c838b1bf51e3e15b8e4689cf1be437683ad000e1d1c6618cb919a23ea463c42d383320c9437c86ed075a001c3a58747198a385c70c8ded1aba03841c58533017e01e446c88d50a1e136446942cf8e961d241698961237213cc27380e121d20b3c0be878f0456)) (q (ReplayFast.packedGroup 6 0xeb41fc820905be10041f78d9f1b8a355c1c587b107fa136410b43ef85ca1be437683ad07f247dc0eb807307de10640688a5709ba1a94272ce0d00b641721f7c6f90dda0eb46f78e43234e1ec41fe86b1042f2ad41f9809515b5082637c86ed075a1d243a6844123ee068c1048d9f1b4237146ab838b0f6508261fc81d700e610640688a5709ba3a4402c80a90f4e21d441086a503ae3834714838b2319068e6b89189233d05463a4874d014a1104008800702a213946648def1b4a085c7218e3d00b608220a8c7490e9a0294220801103460b3c1ea85ed02a237141f78dbe82a310640a845ed8e8e2c9c4888b2c82a335c410b8e431c7a23bc10440819d0a1d243a680a5002247dc0eb8073000e1d2c3a3808102a213948d785ed1b3e32f46e2804101ae36a43e1860b0c5e1324037818703851f0e02d909500fa02f429382df1b6e0b9406a90ce8f631a9452b45eda3ee075c0398747083203442f68e0d224614c430590550fa621d43d380a90d9b01648748d5a8bdb034420c81d700e61d1c02d85ed0a3e02a43d088930f9a415c02d807d017a0b7c172905c8bdb016c068841903ae01cc3a385390c16183c2cd90550fa2220c3da920901ea41c229cc05b00fa02f48f782df05ca4162272c7490e9a029422080110e8e13942f684190a7238348918e050b6e23f410445ed8e8e37146df85b7246914e63a4874d088214e4068805b0a3e1d243a684410412147c02d81d700e647c229cc0d100b647dc0eb80731d5246f42db80a912c220dc3d2838711061f8c1588281045e37a2272c0070e8e33a465e8fa919c610643ae8b9e82a31d243a6844123ee075c0038747199237bc6d282171c86016c1048e3d09ca14c4307859b0a7243a46b091a701ea41ec0a8453980fa08b411782e105f6374227ec05b050513963a38d03018a100405e860f0b3647cc8748d60880301f43a6909305bd08268fb81d700e61d1c37c86ed0b6e1d744b083f9173e0eb40c089b7040207fc2fb80a918762162040c7490e9a029422080110666066c04081a1235e01e406b81f58a6202fa0d0c00719d2331465e86ad07aa483a040c0a500221d243a684410336068c16791af07aa068404081f4834346bc16791f703421b34702419b8df21bb46b891891c862dc4596875d07fa398471e4011814a1d340cd807d06560b7c171823b060e004406c8209001d0b5615e8e4a8413066c19591408023066c195807d05be0b9405291f703ae01cc1048dfb1c6636cc02d841901a2004482e4209814a066c19591410e9a01f419582df05c608ec18382e523ee075c03980070022082429a80bf01ae0b5466442098e921d3422091f703ae01cc10482d501ae003a16ac007198632f43b8805b08324172104c0070e961d1c3a48cc91b4a38f406b85b7017e14a43158e370c262e645a883f318d1066e8db819a83eb38142db840083471d243a680a5088237b404087b0833702948fb81d700e6001c3a687470346335c6fd8e1900b608d41ea819b03ea082429a860b1f42284417f82b11c9508260038cd700820f546fd805b1c6647dc0eb80731d0e082444a87a305aa3a0427284e78312392a272c0df21fd0b5606a85190151082603987c3037213946a141f59c3238cc0038cd70e9a1d2c3a383031a1e0ba406389f505aa27fc3f688950f4602a42f68e871f423a0428789f10a7214044f784c51cf1066e70c83d51bf608d40038cd71c6647dc0eb80730e9a1d2c3a38749088236cc20c80d1165a066c06b804103ea14d430586110c5e1324037816b04161f4c43a87f1242507d63a38b2716661d2c3a48e870bc618a4594419b9c3238cc3a6819a834702943a381f504123e8407384fd1c7615040d1804105b625840c490fe85b716dc3a38fa11d39068e07387471f4202948fb8073000e330c2738fa900b608d44b082db02fe22543f0881d0346442c1fc41a380f20f540eb8073000e1b9437a8417231a0e1c0b08023002e03b40d187c710ea1fc416a82e505ce025c660850905660f0432f827a8a830f5405291f703ae01cc3a68747060615044c082e9018e27d445489f90b6e137470280a9046a46722a0c0070e8e3ea46cb8cb289fb039c3a38fa123ee075c0038cc51c2237b4711805b0a3a16dc4b081892206001c662807319fe031c05487a10f46224c44a87970f86031c039819f0562000c6e48082841307d429480a523ee075c039874d0e8e1d2422084fd1bda37bc6cf83d50832034446f8b2d164e13742db80a91c0a1e8430588930c221f3410444fd8e921d34052844103ea47dc0eb8073010238841ea82350a8213f46dd805b0a5210640688b2d09ba2cea421c00719bd15060528e3a89fb1be43768fd681371e9c054408180b61d243a680a5088247dc0eb8073059e46bc04083d509fa10042db8dbf0832034459684dd01521e8c44a87c30fda026c1738de30562395a200c0410e921d3422086e50e8e1be437a86ed12c20fe459383ad083206047ce82b1057a19946d88d9d0802370a27ec0410dca1d1c37c86f50dda38f42db896107f20eb40c08f9d05620af471886651ba23904200c65316a50206020808101c61d243a684410a6e1be43768e111b42100441b8961075a060487f42cf800e1d1c6628cc9197a3ea41ea892a83eb02943a68747059e15046f683d503ea1fcc29a860b09fa) (q (ReplayFast.packedGroup 6 0x2fa0d1c007053e333204ec09d0022001c0d0ccd1054a391a04ec7490e9a08242208011230e02747198db31c3210641ea8b2e813b1d243a68209088200448c386f90dda068404e821701c60b5426482a505360bfc87b83a7034615046e28de905ce425a199c15302190b560eb87490e9a11048c384f7219638447148da10a3e034420c829b120a242210bc09d002208243a4874d088206848c386e50dea43d4154829b05fe1984199821701ae0b52199c5170a3e3a6216ac74d0e9601e404b850b03861314225806f025e123a10bc011230e08243a4874d0882027416a83d50e961d1c287821711d223bc26c88e4842f1d34008918704121d2422081a10536027416a81d709ee432c10b42fb8a82397a16ace111c52368420c86a51769085e10b82cf1b4a031c67942cf81a20314681421781521e844498797042e3744681803705da020a10bcdc9219d0276008832f04121d243a68441034247ec29a86d105260a9404e41a1a30e001c66482cf23fe0682104c011000e0bec0088007042e082400882a1000e33a4003918705a90826008832122ae0044003820905f70a8466842178542335a104c01104120a841cf42098022461c0cc82a1000e33141ea88d4802300446c9419b83e243a2052c22f01aa145c186805b167502060238f9c802339ac03980a5000e1d1c0eb91f70022020410481e71f42066c66b8dfb1c663a34740805b0a36035405487a111261fd441d821709ce037c2724217a16e38ca0cdc011014a1d1c04082091f42079c37c86ed042e14e40cd83a505f61a941fe42fb965e2ef41fd8ac88337029400880810412079c3a38fa1042e14e417d851f23ee075c03980070666066c66191091bfe037c0c4822b21ea184403784b10a8e20fc41287ab145a23d41f9894e833701cc0eb80a523ee0044040874704123e843a4821703ce14e428f819b05f60ccc3a686e50df21bd4376884303120ac415e867f0e7a0fbc0dc83831cc20f421f7c05b00fa075c039874d0e8e100418380bd05c222cc307822d0672166c46891f30cda13ca199c6f50dda0fbc15e867f21a90bee17d8e2c83eb233c1f98ada8337029400880810412079c3a38fa1042e14e437c86ed0666066c0fa83a51c2a15061ea87c483eb1d1c7d081e70a720b6c06f874d0dea1bb415882ff057a19fc4598dc900f207d229cd1f703ae01cc7218e0d1d32016c28b80d501521e84449883b1cbe03540038ce901be0624272c22b21ea184403784b10a8d085e3a487471f42079c8fb81d700e61d3437a86ed082e10f410b851f05f60fbc15e867f09ca44246ff83410ffa21743d486cd1459139637a86e505620af433081e707960ed42728cb1193e329c58e8683071613ce8748d7689cb13941fd91dd16d5139658884038d7a2c521f7c0071986432402d911e85f7001c37286f50dda33246f782b1057a374433f86611c8219b43288c9285b7001c16ad1d91989085e20b87471f42079c0038ce91c86383474c82b10a2e03546f484e505ce38a411185390c15082600880070412335c7468e870eba0b547468dfb0dea1bb416d42098412020400880a5000e0fbc71d821705f6338c20182bd1cad100e70286f50dda19fc752866d21aa2dac1f98ca685f7147c8fb81d70df21bd437685b70eba25841fc83ad03c605fc17d8073000e100c06c822b0372184465a85f701e2217c0cf88250f95100e3a38929080244bc05780a904561e9c308887510b217da10bc0a50022020410483ef0e8e100c10b8e050a82388a10bc0a50022020410483ef0df21bb42db90af12c20fe46f6821703c60eb2201c007198a3ea48578ce287df47dc0eb8073000e1be43768ce91c1a3aa406f805b237a16dc4b083f903120ac41c383ad1bd2078c117822b050218443f3885d0f92216c0cf85f501da166c0b1420980220294003874d0dea1bb43a4843d0412335c6fd8e8d1d0e1d7415e82db8cfe3a2c3368ca684131d24052874d087a020400880070dea1bb410483ef05b6330c70282fb857a19fc27942db87de105c37a86ed00b60b6c17d82bd076a19fc2798ea50cda46045b542fb800e3ea4671875d076a1e440bf81e30e8e26dc03e80070e9a1d2c37286f90dee058401180fb05c232d42c982fb184a0e0c08b8a8c85b7147c16d91f703ae01cc37a86ed080202e420182b1057a19fc2798de31a320bc4063905c89e716dc5ad4403800e3ea4671912f0eba02a43d38875104221642019239070e166c3c8817f02cd0fbe16d841723ee075c03980070e8e33a47068ea903120ac402d91bd0b6e0fbc68f8041076a2bdc1c58d7903c6001c67480df00de01f40b0802305c20b9482c84c91d310fbe6f480c705e2139216dc07d000e33247218e3d01be062415885b70eba0b6c00c8041221e0b8216dc0071992390c6f787470dea1bb403782bd21d631d2104c749014a1d3421e80810022001c71d820907de085c6618ded1c0a1fcc16d90ae87df083c0404217814a00440408e3b04120ccc37c86ed042e01e406c83ef075a1e44471892687df020410b80d900f2004405283330e8e02fc1f784f30a830f54356892705b62d521f7c007198a14944934217814a38ec2a08e208413001c3a6874719d238a48cc8ea9056216dc17f8de902a30b9c4fa40819d0a020405c80b30e921d34052844100221be4376815103e2) (ReplayFast.packedGroup 6 0x82c6d4909101a2106482e80a9154a1e9416888831a661ed40fd420b80221d2c0d9850f0a22020409686d505f5030645f8d571ac2034465740a5917e065c08d81f523ee068406283f909ba0a2403d874d0e961b943a386f90dea06ac01180ed01fa07241bf80d7012a09ec32f850908f201bc0b58d6503b6052c86882168113002c00888bf000e022466b8e631c6635a415282b123ee01646fd8ddd071608bc14087e710ba1e7c05281af1a1e01c406382f1006e020a052c011001602240038cd7054a37ec1588ddd045e398c8fb88bf1ad201641c582810fbe224c3fa86f90dda0eb4719819702361d343a484411b66034420c8aa506760b4417283d31c3102260cb811b117e01ec3a686e50df21bb403b820b054a0af415883ad018a02940f081af03120c1c0d683d30706030414180891b920b3c20b8223120201dc3a381db05b2417428a851d09ba182c702838b13c50b6637a86e50cc203540638cfb1a26347467b838b010227943298d0c859f1b9437687490e7a0f42044c0c10e9a0c1c06286f90dda0eb403b87471bde34dc6818dd11c22469c01d82ed045e0a044f187e709b221743cf8088850735846778d231b92031c88640a5917e03141058077032e003c4e68df51b5a38bc7398dd9039e0c34068822f014a411405c80bb03da39bc6c688d10cd219b436c40a5845e0c3403b81970236009407680fd1a7e00ec05288d10506136c18440a580ee19a43368ea30a663e7c0528e66801f1d243a68441117e031437c86ed075a01dc0cb811b23ee0fe426e84df09b20b540ed82db01720b3c6d28d9f1b3a0e2c46b91bb0fce21743d487790152031c8d680ef001d0b3e0ed91f7117e031416781b305b10b3e1678401064e10646e4905c864f340c6e88e1105da00dc16942db917e03148fb82d500f61d1c0d580ed01fa0b6c6cf8d9d1a520e2c117803b05020c260098d250fcd0b6e3a3807b035603f40ed91f7117e031416cc2d901a21064054905d0f420b9444983d30f9a08140b68d2d05ce34ca16cc0c51bde34dc6e891a7045e41ec0fd42d5917e355c6b08d5903a2034420c905d05ca0b9c1e98d5c841701dc0cb811b117e01ec003874d0df21bb43a48cd1199232e401a830f00b2076c2208771197a082c20c83d3064e0b941d6905d09ba20da01ac077035a06bc45f80070e8e332465c912f196632d4187805903b600d416a80830f3222543d18a2d0152336c28e8fa119c50b5600382e505d20f4c662422da30e23fc8298e90841701dc45f800719921dc465c8cbd00b2076c20c822d196a03bc0b682d503da338c28e80a90f421e9444988830f9a1ed4105814b029a0e1c2ef83f885ab001c45f8cb900b201dc3a382050fa21f4c44188750f6a1e9c0a680a90b36145428e860f19c508b60038cc519921d340d98cb306060ba435588f0842f01dc44b80a91c6e03446db41fb81de05b40a5400b800e002c14f82a1199905460128490813b01ec0f688d2801f00ec009400b802222fc00386f90dda0eb404e878f00f61d1c0f081ab0046438401280e5035e065c08d88bf0dea1bb40a881990576002c007867f1f3e1d2c287822c80171b943a488bf032e046c0f081af00f61d1c0d5802321c20544376819905761cfc37a82ad0cc2068400b80e50692086c05f800b22ca01bc72581fb0a92236472f41fb8e96143c46c82d882a310d415b8150801f01ec192800e8347068c1fc41a1834235920ccc007199905461fc80070e96330c66b8cb9198a0e2c26c86ad02a233a40cc850e813b001c3c78011032e22fc37c86ed075a046c03d874d0e961b943a4809d01c20a2415b82ad087e0df40fd9195063e0b8c0119045017607b40e4821705b601b4314855c842f1d2c287821683eb07d41fc41fb8e92004445f86f90dda0eb404e82b70e9a0ab421f80e105aa07ea17dc6ed0dea19fc14488bf0dee03f482280bb03da0b6c03691c485b71d2c37286f70102164409f42d5813a0ab415b80e1117e0b540c7828921fd0b563a681b301fa0c1482280b906a50a260218288845b08b472542898e9a1d2c638422d87f23a4426c8151071637b43568e0c83f71d343a4843f002222fc37c86ed075a030472586f50df2092c1fc88bf018a065c08d807b0e9601dc26e84df09b238546b281db03420544287850b036601046f8823520c21f9c42e87a90ef220f4116816b00de12c4235802901da004c0fd8d29007636720fdc1fb1c9d08b63d487b90152052c0778d2901a6351a10bc3f91c9607d626c8d65034205420d1c4d902a106861c58df082a307d455d40c580b2016c6ad409d832e046c45f807b000e1d1c6618cd7197a32e402d831900ee07441c5809d19d2147c3568cc507a60bdc8ca831f05c60b946608cb30046031401b82d3208a13640f68afb0eba338a04ec07700b6001c192819919b60c2428b80a90f4a220c3f1809d051208b411a82e319890276192914a8023001c008809d19760a946c3409d8022001c0d0809d0022461c3a686f90dda1d240d1821702a20a9414d843d05fe392c16a91ff05b60e9c17d42db83ce43a216ac3d50e8e38b472b85b713ea0b9c6ea4151842e0f540d18011230e001c16a82db02a20a646664151800e33243a6874719820bfc0a842db800e47fc7d442d5800e335c16d8ce8842f1f3c00841a380220a840d1420983c6)))) (q (q (ReplayFast.packedGroup 6 0xfec81a49f58bb602540e449f18fce111247fc2270ba223fa3f3c7e70c5d27be2b18588908b158c42249e58bca0b344e6c6170cca228a422c2cd0b12211444f4981869611124b0c3cb09b9255e1338288929f174416d492b8af20f4a494c4791fcd249e16d89118df63f9a484c573102524162b982da9203114c25448ff8c5e18a422287e7087d124e04a83068913122400d849291fb037404b48f58dfa0c9a478c5e30c2d23be2e5857307dd23a62b982d891cb09d41c148e38e560e9a470c57105f5237e2f2861691b30f7c13782ce91af01b40ca48d586ae0fdc1c748d18ae20fba467c3df05a922fe2ee902a9167120419348a990323fbc1af489b8bba0f4a44bc223087d21864308614912b1cac0ad85b0912711ec7f3488b8c8200a2444c5d905b5220e03684d2910304e416c487f8c8218fc014487b8b12161c087845d0392144c0fb85370c3521e62b9838490ef1c143ad48759faa1072439c13b070521c609783ee90df0d641ee486d84760b72435c85510cf2224399486582760fba3d7c3290f5d217e03c80d9017d21762e6839e90b7111c912844d1f6d21660f380e71581214601980cd096e018a427c5d50391180e3018579070918b605880af0da9189e31687510c4d211e0ed838b029520fe2bc85c90bf60e123d8c2e704621ec241ec1e5045520ee01880629073191c38048378bb21d6a41ac32306a520c622b84550e0120be1f38288886710e4219875a904b14942544823827e17640e248218ae20b6a18ad1250629207e3778282903b0d8c144481b8a6212ba407c4c30951187630e822a90130c941a947fd8bae1d6a3f9c0db05fa0d4a3f8c3e906091f9e19181f311a51e660f987e685af08c416b879904b11fbe2b888128fdb03ec0b447e786623f023f1c531094d1f7e1ac83d68fbb175c1f747d98a4a129a3ebc371204a20a420d4547829a3f3c2a347d3815e02b4208442b88561d6a3e7c44b09151f36013848c8f97008c13d47c9824a097401447c78db2422a3e2c14d2342067a3e1c44b095d19d62d486748f833f2c13d4539a0e614e23dfc5330c111ee6384870307a11ede19886d68f6b008c0b147b383de41f23d8c30b22220b5a3d5c44b0986123a3d4c6630b251e9e0e6802f03811e96225848e8f471b3420e445188a2113c38047a18662104a3cfc80b0ffd1e6637087ee8f2f0c34063803705e21e3a041d04b01051e4689a853887571cac1d243a387461bcc1d5478f80e2437a169c07105a51e0e02d88d08cf3114c33c4779861e43ba3bbc31923e51dce3818fc28ee3073c8eb476f839e23823a2c07123c5138e3a38fc680c7015c031405f80ae017a030c05700c10676039819c8503016c140408780e2021a16bc07505ad067e039819e810701c4041407780ee138a142c05b05090a1e02d8286829b01640a6414f80b2053a0a5c0590295138603b84e0810b01c404240ed8e0603b23a1c88b10fd1d06445884e8e7f222c40745419106150239ec88310d91b8644187d88db3224c85e46cd906220ba355c83110351a9641888088ccf20c43df466590ce2192331c86710a119864338846807f21e401f465f90f221aa307c8791069164644d85908bef209443845ed904a217a2e3c825107d171642e88768b872174437459990ba1f722cbc87510b10ffe44a83fe8b2b22543eb459391021b822c8c87b0dc100fe3c1803e80271de400945478eee004a2a0c77300250ffe3b780128383032c02b81c0862b0f540eb831507fd14e602d883889ef459c88b44f58e4240f2279c5d9201113c6391903e89cf01f47f544e58e061d1226fc7031f7113763818fba89b7038c7cd446b81ce3eca04bc079012d110e382866087031c241c043838e120e0a21dc07f09e10ff603f84f485c701f417142dd80fa0b7216fc07d05bd0b8603e82e087f31c0c39e43ef8e0e164a1e9c7470b890e7e3a385c6870b1d1c2e1437f8e0a199a1bec7050cc50c9e382866486131c1c2cc42fb8e0e165216dc7070b210b66383859685ab1c241bf42cf8e120e12144c70906f90a0e381873e845b1c0c3a142178e061d02105c4531f9107ee0038cc883eb001c673417f83c605fc0b041c1a306017a0dfc1e302ee41f20d5c76b0eb5068e0e08759037d06861f282fe81db1c8c39e40c5861e034420c833a8183436c3f640a98c1618342bc85c6814b217441140658632016c0eb918d00ca4182044c7510eb210f2032c7e31106207a01ac4430ea610ea008c1db20ed003e44987c080170224725800b0112391a005c00f002206b40d78077032e1be437688bf01120e9c08d874900161d3421e803507f2137426c8065230e13dc6b2805903b6029414d8dc91baa34ec683803b018e0b4a052c00b011238b2032c011032e1be437688bf01120e9c08d874900161d3421e83f909ba003c01a874700f607840d580ed035e01dc3a580c5034247dc0d1850f0a223e84040806502d635940a587b710ea1e9c0548e3b018e341a007c0891c8e00440058089033201dc0cb86f90dda22fc1d3811b0e921d3421e83f909ba003c8c3829b09ee029427b8e2d1b52076c02c80d10832430482e40a580ee22fc6ab8d6105aa1064116400f8022065c37c86ed117e02241d3811b0e92002c3a6843d07f213740cc807700f603140d091f703ea003c15a80a5017202ec0e580c11c5a) (q (ReplayFast.packedGroup 6 0x3f6e10680be9faf043c0cb81c690f7176c443888f0bde199443d4fd38aba039c0e24dd18c6e1c3c6e84fc987e62c647fa87de84930d7c8138b188477092411d84429a670b8c013922490d71c344358d329a2711e46894e4f8e66221c81285ef1c9d3f1e66885889f87039c2ae4fc1a1661cd27ddc69d1cf139ce1a58e7297b71af45ed4fb98d7a32227dbc6bd1869305e2f185e5182d3ece2f18c729f5337244434d338aca34ca7d0c0d517713e7e59d8ebc8f1f0c3c3c74f9da06e1632717ce2f032525de08b89769f370d3c1834edd817208aa2d5c5ab0e653ab61f98b4c9d530fcc5b24ea586960c1a751c1410b413a6634984429d271abc64e4dd98d5e3142424cdd91f051a9642486a51ff13a462428e8d84ee0c9a745c1e1017d3a1e24285129d0b09ac1934e8187e63fea73cc26b06fd39de13584429ce709ac1834e6f80da0632735c69f06fd399e5da8e638d5e2eb2730c6af1905397e3578c2e9caf2a6c35e8aa29c9f40642c44e4b952e390e3578a9c9ac317546b049f98e3227e23e4c26d0f911e3e063878e97ab15e444a4b9f80b62e7a043c71117a900de01b80869ab31c1c6ac4b7180622dc2596c68316592cde0748b368f4f05cc3d3477981a21de2720c5db23cd05de0f181769afb07bc6be48d987ee40323a2c3c111b1138e0618744800f001c271410b83da042a691c3e51a4538f63b28c3a9a8704b46a1404b809609ea71dc711206e363a71bc2231a8d38ce34783f892c31a844b04e3186e21b7c2c34e2f82ce1fb40ca452f8a5e0cac3694e2d83e6182a356cf4b1eb61ab47974c0f9952325c35a8c0e99531ac43578c0497ab158c2d148998ba20fba38dc71b0e221c5c65445bf97b222645ea4083805a020a085c10b0b7d053e83c814e9c5308bc18c828085a715cc1e940c98192146c1694e278e021144711c6450051364638690490ebd35fe22587d889cf19dc6bf42418482139a041c0c30105170608585c120852b4e1f28d908da300bc569423984720a52367c6cf017a1b42710c6b90a8538762ca87e09c33176c0e44e178bae0b6270ac5650b0d1e263c4875e9c23073c0688aac9c1b1c146a947858e6a15943c24e058b320962701c1cf038137fe2ec88d09bf73f9c6fac6fb05b1021e17880868efb17bc2c545458efa15126f8c22f050137be1688f7c8f0b1e142c34deda106002a0fdd13f03f508d611a87829bd30c4c8804de38b562c623fbc5950fed37768b8835e9bb3221c8128ff89bab17bc2c64dd18e5e16444424dcd8c7a110a6cac7091b29372681283769b8b175c4684dc3805a416a6dfc7851fc536ee0b88edc9b6f1c343af4b6996d21cd26d9c3f3205522d645a87349a4b07dc0c543b98e4a0ee46924db1822e16323ebc3570fad36b63ce833e9b530fac1d64da58d4208b26d0c3f7201a367e20d8d9d8d9a22924fac3e913e9365e81283729b2b0f9c7c94d938b9e1d6a6c8c27511eb23d41444d8f822e27ba6c6c5cf0391362e117831b09f9361e444813e9b07010406b806e9b033f342544d7f8a6612a26bec32d245d16fe2df90429af715ec6bcc45b0e0105de0bb81628c07173427586029aef075407a816d0f8935ce243804f064d21d610088750e6935c63588ad89adb3e3c3124d69981e1ae45204d678d6230326b2c6b117c935861f481c5109e03f48214d5d8d6226626adc6b117e135662b88d578e561c026a9c7691fa5353639283bd042d336e39585b08db71b6c36e8cda9a8f17543154d438766295a69fc1e515e5344e31e8d129a6f0d9c09483829a67178c2dc4d3187d20254181446f88de11fc0144151802e0542696c3f7083934a63908d258ece0a0a68fcd1f1985348e03c807d04ea0c1268fc07900fa0d2c13383009a3b099c1674d199096168268bc6f1042d344e3488fe69a1f0f7c1444d0d821e1622657c0b7015601fc03c8cae9a17089c2224d078a9e18ba681c06d032533fe2ed850e922b1ae448a48b5910e40941af48ab916a22aa67dc11719ef45c41b948b58d6222d2675c3e300f201ec6754cf38ba22342678c887204a1db2677c0b5016601fc20a800a99d7175411181c499d31a0422149158d662452673c5650b11338e38f8ff699bf159408b8cdb8b12335e1b98cd18d4a2122411c079003a005403d88230345333603c807d0605332603c807d06093316155830299770f9465d4cc392861acc45c4cc186960c0a65ec9330d5e250a65dc267060932d63898cb499733fcc44f4cb399660e3a65ac38f0e6632ce3c38890995f15742874c7980fe01ec63ac579073d31c610d843e98c701e403d85d5043a071261dc723042d2fee3a1889e93030f844c0414ba0ea052a5dbc24704921c0247ec3e911f9203e225880e973f0c640ef90f296e308bc12b4b5b8e2a1d825acc1e5017d2d4607281e7017d2cee7a284b51e992cde2928558966701140374b2d8d122f6a593c6b7193d2266343868317ad16ae44c888488af15ec2d584570e0121962ea857110c92c5e43a8f828f631ab43d84b0f809e04fa57dc7650eb501de356807695eb412c0424af380fa0ca405f4ad3819a017a560c32308252ae608490428107017c041878c955b016491d40c186160cec060916c954b07a4081816894cf14c425649018a56240252bc36307ce0b52205c1eb0652102a516c0db012d28467f7882a93f3) (ReplayFast.packedGroup 6 0x404608b9010a3df02c405d822aa3db0dac1d251eb83ce18327edc2191fb547a60f28410a3cf176c28851e58b9e0e128f1ccf11631478604581c4a3bf16041e94c598e1e31628eeca4d07f629528ecc3e9012a09ac18251d7843a340e0ad83bb1a05343600e8d0ca39b24248e651d58e4e19fa563cac7131205245c951d38e1a1c4462e51d18e1a1c4c58e51cf8d062a6a8e6c5d508ee153c40983090aea144c28581b91f8a189a8e5c6f105b5471e3b28d4ca38b112c25546858d0a32926d4c7171b514446888872ea38315942b18c44a37f052477a51bda34e0a228ddc3f708352f162338bc49a1b005409f9106909b291c12a8aa08ebf1c5c3f5875e8b77158c38f81490b7616840cb884d038617bc68651b99b3a1d823d1c3f70f463faa81ec7210eca40f28dac7651a0d2f162328bc4a367154c2a580bea36317641f751af8caa385250dc6b5143546b637d91ab8aea437a711c7270e02190e3218e229b53212c7c385690bd616843b181411b5146a638b814911b21fae3f585a09c4f1c9c71345ab8e1a16aa433c2cd10ce227a68ccd191109469e12e826d005146961ab87190e8544e63959138a34728ec3598c9894831adc3578a40a3431adc521c6af1485446606a9118a0471c4c81145bb8e3e05242dd485588ce11945e145bb90aa16ea8cfc09b0b2e17d2634caef07ee31a28cec0911c313ee67dc8c8ea3370d5c08b8372a333065c0e149cd939a1d8a3e5c04f0f95464e1e58d28a3231764410518f879e3692868c3cf045928e686886b30d5e28e28c6c5e30bca31128c4c8d91ffa300a4d0c5e30bca26828c2c3bf042d4606805917f94220dca80cc019004604fa42ac8550b4115262a49018a2f7043c2c651738d4203b28b8c5df0c2d45b62d885310c15335e08b8cd6a2d7070c0e29165809204fa8b1c117213d3e2e7c58732a2bf041c0b2515d81ce08ac8acc0bb0ab5455e137837ca2a704dc13c8382a007118429d90031c2945461e684dca29b14ec5e440d981b2452e02681c6a29311bc7f35147877a08b28a2c47f06f9420e08b9082866f0ce419b809aa283045c1bb452d8a5a10ea89fc4611fc544f62bc90dea2730eec81951378c7a0df27f4c3c90329275e7f4873293a7274c4eb4991822e264206cc1c3038e036404b51338032009c2455131808e0b0a435c4d910d544be2ee90a2a24f09c41bf512388e60c9a88fcc370d66287a743c5db01223a1a88ec5db00360244242905aa22f0d5c389838ca22b06fc7d251138a5a18327bacf731e2e184c7ba503181ce40c2008cef51e463af47988ee11e760c641c5816f019a0042888c70d0e261c3c5894a8d82c60e8a543c64104be0c9a540ca81151a177c5434a818bca178c540510f887e0aac220510d8bb20c22885c0ab016608ac41151099e263d743098f60a20f01ec03c81c68497190412551058e261c4455f510384560712880c1c3038e0364115505ba0b6144287fc51121f703742ae50f7863e0b7287ac27106f943c6226843a9ef31c3467b4d69995a1acc52448618bbe21847bc4a179ad21ac43598a16a1df14ec5e850ed98ee1acc5174a7999561acc5234a15942a29e2875c68f045943a635989e8a19b176486650e58e520a4c31e86930cfd40762b086df2039438e1aa83709b3f367c3b050e18d02249a86fc67f0a66129a86dcfeb07ee367a80ed01d05b128c63598a308b7b065c2de42838d2e0a0a694c6971a51436634b84de920b172c48250d5889a0ff242ac74110a9434e64b868917b9434664b86b7148143360978308a0b3178c82c50cb87ee0b32864c7290c8a1c02626c5eb0bc63132863c35719ed430e29d8614a183043c82f50bd8bd6312285dc051091942e6320825f088542de3938700a16b1ac45f750b180a6013c16c47818f021cc2857cfe916311f5e1fb87d6a1030cd484050318bb640c2854c1170b11429608b905ea1471af438a875ea0470d5c43e902297eb1ac45fa50a1822e1b6a84fccd70b19425e2f2875ea12b1a1c399888d0cbe19c2842c6af2109424e1ab871d0b21422e31b86bd0ce1222e1bf8443090a222a331c6630e2e422a848cc0305e6106a845c5630bca167a844c72907513f1e2b18fc71ff141b68368f82a10b1acc503508399ae363a840c1f7083d35e61de828298070d5c1b84a1988b235e250ac6b10d6628624e9c6b30d62274a509ca1318061adc35a8a14980728dc35c8c029823043c36d4a7994861ae46084a138d621abc3598a1293af275c35c8a789c9f0cd417f46db8db6393a5ffd08119021ad45ff50818d621abc5fe4b7b8d621abc5bd507b8a4610ea808c5e5202141de229852b087541d635e8b5aa0e31a046f147a38f462292837c26b05fd41b61ab90b2a0d31abc49850658bae140c29182db0aea15cc91250618a461572752c3e11d49417e7d48732a0bb1a24538505ba44a148c28944138176104a2afc6170abe1cba82cc5e51885415e2eb84831101415640c88678e1a219a829c3b507453a4e7498caaa0a30fb458b504987ee2c5a699c0b9017634ca820c1eb082121864298860a07f065c4375039804a006c09f50378aca40d604a83e910f61cd2815c6af18d940a63578c9e86eb0d5c1ba50198aa202fa809c3e9012a39ca804c1f708392bee3818afa9ff715ec0144ff7a30a1cca7f9c10f13e93fae38c83f70ec1))) (q (ReplayFast.packedGroup 6 0x1134005530d99e61744985c05105b53fc67f185631fe140061fd835d07ad186667390010c3120761d8881ca6131d5c3aa81c2a60f0c6414351fb8de247ea982c0c300c54c0e19582e2a603149425652ff85260b0297ec5d706114bee39f8741071e4be636f85a29b3b36746964ead972a3ab462e52f787be0dec22252f59d7a05c477a414d81ea05320cfc0f5033d4bce1f1843ea5e30f8c0e252ef8daa19fa976c79d0675148e2918558a5d713046bf52e9820e05a2878c52321e14b9600b92e487b30d741ec52e783e2059a060c23105ce0302972c02509194b8e013802506da1142970c0810c5d369639283bd1b494b7e3508d82a5bb037c0f1822aa48f18f43478442a20344040f181c28207040c92352db808604fa96cc0df04554b5e0b38165015a005c03752d58a56114c25752d38a42146c30a4e998c7a3a62968c05900b60e42967cd83057d05ee0bd92cd81f60592965c1ef02cd4b2608b8d96a58f056c0c952c5819a36b403152c389463e2c90252c18eca03b295fc7230459207e1e3826f257e0a243a9881f08854afe37e8442a57b4864014812105a94aee0878898a13304ec52b4bfb97f61d8a42bc6ff0de616c22fac5f5033e426442b52b99f020b6a95bc4090069228632f88a0a5670f7c95952b587be09bc9595021876e086c01a43af875e4082959c3af10394ac60298eb4a55f1d941fc4dbf9b7e405a3cfc7190f3d32e638c8cb9201942fe0f0807b01ce42fa8edc05723b503c607881cd033d109621884250eb544ae895882885a7172c16952ad87c61c1c41b52ab9e460e2c79d52a9819a018a953c71719720b32952cd9d246d4a8e06a841ea257205c102458981ee03bc2c4420586b20f62030c0cb040a44ac03052a18bae0b6a94fc16d08394a7637e86ef07514a6e1ac8590a53337d41934e7387c239ca8fec16d2531479e04a91e6a36b0f9c8fe51538ba646d2438c5d910e138de1f39152818f1da471b4037818e00da59bc4c7166d49662e49258a3bf173c8ef417781f605da8c2c7250eca461247fc76911fd38ce3908e32a533073c776434f808a40521a3c34f068e02fa94bc5d10c5d335e6c7835919ad4a561358dcca527010c037495787ca255a148c2910cfd4a467f390b908dd4a3e1f2875a89170144245528d86ce0b528bfd17f246d4a2e036928982b6064287ac36b06d218f424c846f21ea3e2a943ccab0d62304a942cee11d7a05bc77a52838bc640327cdc08b1f351e5e7988f1d1db21e5c7914ed580f601e476a528180f201fc288527f82ba48e42d8527d82ba0ea293dc3a705320eb293cc153075122560ad88950dfe238a93bc4811fcd49d631e90df8e520a4c86f527381ae025a938c63f08ea3f9a937c37f088618fc245526d83462a940c5526ba11a002a934c6fd0dde0e9a933d0990f19213e1f18223109d49962ee862892cf0fcc4b3526383e61042598c487166149862b985772085497e2ec9107025e442a92ec64104c6110a11dc23b05c5319e4a4800a98b302bc76e4c4d83c2410a60cc1c9038a03f45874bbf80a204fa5bacc4d1832319a064cb75177d00e601c80c88e371c6c62c525b825e087431481a302160fba917c279245d49662fd892a9c4f15c47135257825e23ba92ac2e70835494e23a92518aea0b62881c2e70fbd3cae0f28f1b8fa608aa78cc75303913b5e7968f3105d23b6276ac0ab0166440a75ac07f1d693b4e7698f2b1dae0bb478d4ed39da60b9c1788ed49da73b4c1748f1893bf0fdc1f989dea49f149c306524d87da294a89ec6f12279477e0d491de9aaf15e46ab524ba3aa129a8b4c75b22d20712924cf1d1db20bc4798524783d2058a922c1e902060582921c1eb20853b7e0e281c900f641fc07e914300a2002c75ac44d00513abe1fe863f089a0c9a6ddceb51dbe36ec7574eed81de053275aceb51d6205cc7764eb582da05bc75a524186520b8a83fc02700461d1c821907f017648fe915800aa47b0ea41d2923b83de058a401c80306e148be1f3922ea227444c1cf52398a6212a20d2c1a50386078c08648d58e3223525bacb7507da2c7a91bc3f3083948d62e792348ebb3cec7a9875d1ead48d62c081a9246a14b6296839ea46b173c8f283d3087606a47e6479f98061e7c46a5233834e0f4a771cef51d7a3cc4791876f1e1d32ce3868cb3202d2c8e5918ee2a45f3e6490c922e95971ca47c58700956f2adc5655231864219fa917c12505a948b62258d80a453112c90c5227875248860838700a43f3cc478e82e71e59487622186fd0c7e19041c1921b824a00a290cc36506ce00a2598c3e708ea2cc27c5c3691f15485e0f88192a42b02ec254521382aa062a908c57923c93e2e1b58028988f1c347c547898e1a1e22598c13b24192b2e59883fb159530662f28c46982f305c60c520f8bbe307a906cd3707060d94014520b835e040c0c552098e5615f41b58700a40f17647c08029024e0fba902c72b2065480e04a8cfea3ff056c1d140839d7a020c76c51fd825a0b3a8fdc6ff07492aae1f983f7155547e610e862696472c8c77c4c219e763cc420c8f0e92f70fb44bd4c19983217ac6104b2382de3b024d0c9a1135a17ac4d149b7936e26ae2ef89aa957b2c8c1fd8abc956f0fdc1f98ab6a3ef069c1cf51f597c214ec60a51f38e4a47b257dc5d515f547c607f81010e01) (q (ReplayFast.packedGroup 6 0x329435e8caa8b9b173427684730a2101c603880570186370a294c5290ab94e8e89a87f921f107460e981d11bc54e8630292328fb3006c3ec539f8c8a0b8a896c0752259445631291150c5142de31e90b684570394115539da69220c26c9c7471b254e6e34e83b8a7330afc196c32d05290a261ef83c305121bcc10b53978ae2234416d939580a2112c2465005a00a0e329c9c35d10f933c66789016a7230efc61d538f96b219fa9c6c871079e345a9c5c3f30599498693081a290ab21545e4846317c9380e0b88e02a71311e41bf40778a3e01da9c3c0512072123a9c2c831094d4e0e1bd8b0ea703071402481c2a2db0a2c9024ffb82023fea7c8c5ff0a4a189a648c3bb02b61cac1498c911f220ea48ff86f90dd61bf420484a322da2b2c113806780ce064a94ac3c50ba204d41f786ff0aea15dc94a4c9b8d6a1ac464d537f90fe09d41935033906212aa784c6b1182932463938293206647fc0ad86ff0df21bac37e85b10fa614c40f984a3017e2b2c19180671e120afa55fcaab157d1a165ba8c908b7f16fc34286890d0e324a342c68519394df603686990591354e37186ed1aa54dee01382e0a52316b490851b5878a46d25fbc6b50d5e2fda8a2c5710aea437a893d291217221fc23791269ffb300c7fe8fea9e7b0f9490c83829c2f120c70b46918c7a1a448a245138ea2144a1d7c3df2566013c1d74f2f87d2070a784c04f008a06421d9c363076648121eacf3d1e5e0f5478448e587ca23929bcc3e504ce20729bbc5e318954dd62ef8c5ca6e731948c68c7c912f1bc437f83a686271da41f18896846b0c4c11a5371a5ea3c3a9b7c57126254db61f28367024a2392947c709251d4dae8b38410989311dc97e48938dde224a5f6cbed0d6a3122439c3e710e54da61fd835d26cf0524659536588ba36fa9b1c63520454d861ab92c9110e3e129afc1f30c19488623882faa06340c407392b10a1d2d6637e86ef074925ee1358e988db314640ef86d886630cc45ac45078a0e43524bac0d12441259e4b3897b07ee0fec4ba535d87c6110278cc7511e312cb61ef83ae80ef112403b45bf8b7e2cb45ef535b8896129a558c30b1561166612c85990f25488618890f2a29f1ebc01a44e78896139a839c0e920e543c6954800505012d9e1c582808877489421d85cd07a507060e98b66800705c40e78003038141ce192914e9f5b2edc17141ef83de05a2754c10524412d9e28c8fac96570a0483990e6958b00c4067400d801a0a02067c0cf00c52ac6173833e846b01d411a45038a0643c2454c8a90409139e26184e694370fa404581c893ff1adc50d49ed9d522eba4f5cb8507e62d024f0cb0d17620fb45b349df93be2b141fd8b2a93bf0fdc1f98ab0931b26344f089ed07f628324c6c9df13d60fb44ff497b92ce25ec4c6423984720b224b3c96712e5032655b80c895872b0c1fd8b2891c73e2c471535982be336a919c5cf24654d5e2ed850a8fb7078c0b144d789ae1f6a994c05309214c7e02687050e0e11349944b97809a4c7a4b4c2150c51259e4b38968971708043d14aaf87e60fdc5574b4f95ca2d241f68b8a95db2d3c57683ed172d4a568d38380a20f0064013848e929b15c485b49438276441a48dccbd1236330a49ec293058d246e340893d04d60dfc23c89430d62246a49ec90f129a1a0434392951279441e1f385d9220d4d560969106a69f09bc74c4ff59f063fd47be4cbb80f201f465d48f38bae120494048eb849a3a62473c47b1041136647588e709b223ca6cecd9d11b140f603f80790a1d25364a6868100424d5405b84af01da40f43b38723269e4d4a9aad03d23261a0439080b700424d3c3b993538ea21d4c76a534f87f208b43a88753269e441a9a8c07900fa1d4c182534f80f201ec0c281c4a07b02dc0108681129a4b04253903d095d45fe1ac917ea28f1c948a3534d995e11e4940534b816a02ac1a947e98bee1fa2660c75101d923de03c807d19860f8466048b99172250c16888f6a693009c012836ca68f099c8da4df58bae12046fa88b28eeb0c143ba8306a68b13ac2fe83849d1b121c74653438c82098c45950658902390483291e6a6830f9413382fea3730fcc8dc9236a67f0aa40c549b78e061c1c3848aa1136e30f2599c0df16654cc625a9330a67b473c54b533b819e033471a5339a44619fa11bc22f046e0dc2862c22f0509148e38990c51805141628280dd0a454cde06a833aa66b088c31453338dc61ba4302815f0b61270e3aa874f138602fa998ce7f00a64c7a997c2bb08894cb6117932b861a13f2994c50709214c9e0728306a64b1d543a78215264718043145321831a0af40c7528987764a2298fc7050e0e1e9298ec7030e0e30f26b6c6e30dd2079c0f185b0938717fc6b6496592ca09544e1531b85fe28e27f4c21b1fd14a2e1dd928aa6331c143839317985e1a0c61a49b7822e273a2aac7550e9e1554112862e934326844db89baa62b1ca41d643dd86b20b441ee4e4f87da3df420d82cb1c9d20de38383e9106d1f3600c87cca627175c24082da9af31c946bc531185820b0c03683d097e7176c2ea85cf17e54bb601691da86b70d6c1b947f7819a0c2c118803105ce0cec3fb82569e1b033c0658f0ca15b4bb485647eb8e2e1fac3b152b98ac61c5c16685e50fd549ce2ec92b880830104939530fa47e) (ReplayFast.packedGroup 6 0x27e40e9881710161b342909001071a456c06882349f370f0498e8d1d04ce0d2c09b82c91f3601ba4f8c22319d627c499a44d58bb61352a21cef91d8205c47895441976e0b8295dc561257550fe1009050a87b15c471142739f020fba130c3e505b250342bb857504e609840144d99868a3662197c0af065e01bc161543b83c6059aa1cc5d9286f23bc1f78577189b31340e35435849a0832a19cc031ff20934a18c10f041942068a28870841b27d4840849282d306540c8820d02d150861f49420a85f0b141608047285b0384037510182064402a15d2452201468e09d91a307dd4d269a49384a4174ef433f51458df6451247ec6ff2709042e2ec920b10e204bc10e910d0c5e18a40268509021623f23bfc3510efd50a60498304a84f1abc5ee45bd849a3a9226ac3e9012a479c0e384d50b79509635b8a0ea8470d2c2494bd987820f7c1a5826717b1508604a8304a29b106c16583351a612f1e8a68bc697b33474164818308892f2e06d8352978b2f2c5e28bd8a83f0f2401a500fa01e186a626cc4d0391507623892a0a43704dc90d541b80463132a0cc0fb02c53aa67548162a82f09d418350fd8ed20f8c87e5415822e3772a06d40d070521ce09d88730dfe0beaa09c13b10e61bfc1f748e98b9623a2a08d2af0de22262a07d09b0f164aa2a06c6ff05b1502e04b81a2a8130d5c38c83f71fd6227444f87a3204a1cfc1f8838ea80f099c439508386ae420a92ac3ed24aa3df2a02c13b221923f60e188fd03454986930887089270fa4249540387ee2792955d2ab1de9500608789eea7ff09bc15f51e1843e47828a5c05122954ff659a853b16794fee0ff8ff7019a05d26fdc4810bae37ea493c69b08f60fe43a88926a7631c8c9d850d38e0e47c42c788469d17009452b87c9103932ae3a981c29513434c6554a8380f63a2a540ca8115062a229fcc74f0eaa18929fbc74f0eae11129fac3e9060d32166e6848e98a732146298c31108a32829f9cf8105b12cbe1fd8b2ea7e31d1c380857f8b0215fc01453d18df64f426bcc69d1af14fb69f68b76a7df2d8c5d68db3193d4fb65ef8be114e23f2459a5267990631442f28c9e801b0e2c062830f001a1fe2078c0f124ce017a68ec3e51a393ee67dc8c8a9b5b1604086414f83b60e2c0a78b6690a303346d68850952702b405d855c95072a4c2f58a82a17b42f464347fd8e0e1ff27c4cf831f123faa7ded2391f794fae08f81a2a7d315e42d853e78b7e1a8c7aa4a43948628ea7d0c51b1f414f9648087270b6136366c681a2a487068c0e485cf2485017e01780cb02e6017a6c6cd8d20c54f8e074855ca7c3370c6584a578762295a8d1c6ff0aea15dc8d38872a3431bcc37e867ea257025482d50f9a342468a103c197040d4016802841c99a33344673481587da20549e750dd806e437487c4d97889648e26bbc57111a24f1c6b2c44b05b51b7636e8d9686032edc1804b1787e63f523e8cd65186d17869dc8c3e840f44ac20e407587da0d747c18b17196a221c448816d03a603bc8fe88170d9a435c7be83d908361f4403a830b1aee034470885e1040d05360a6838ca7bf18049ac53dd80f20c0244ac41111293f5620e8fd516314f6e3588a7aa7b32db49ebc6b116794f561268dcc91c702d47c588e2a7a7014c32e87aaa13b096c134802891c71cac84e88e2a4cb15c44a7524d83ee4992816d02d19cd292e1fb83f31495296e9268a5a949b29548b08a4ca7a3043432153cf87da0f6282ed05d1541452637e836b22914f361de8c3aa0ab41541eb53cb93d630ca9e4c69d1ced40a68148caca0f32c243578b149d03270435789ca9bd3093474049e186160b5a4efc9df13c1226e0cb889a87af0fcc102414d87b20f5c0a690791bd14c0e37e86f30df21bfc5db9187260619fa2cfc5690bd6167a166c3fb059940ae8158c7698ff2dd463f53c7824604cc01453c584024ee25b3c31916cd425e38b9096929b1c1c4a65347819a439a30ec1e70c3948d601192349f370f8c7cd525f9286497a89ec6fb22792b1625c8ac4a0671b9c81953358ed24cd26a9c5d31aa54d162e49344a63b0f149a35319a6324c72786c0cd1e194c160169304a5bb05f496e471b8e5a1c6a43cc5cb10f14c362b8930ca0c707a4831481f8d3a207a92dc5330e8e3f7c8e1800a9c4f1c1c713521d87ce4872913c36b244d446628d9118a4a31c4484a5235802e48d289ec57f22793b7e3a68edea417175492d50c981fa482a6abc7471aad1c6e386871a9a0f174c683501586d243226bfc44b24a1143e1058d7f0a1d08e611c82c6908f013c80a414d83aa0532006d0d7226a003442353c380b2076c5224423884610bc3ad53c1865621b29dfc5d10eca1892819c6ef0dfa1bd481953bd8272049c32153bb8ba6153c23c850a85131d9c14450ab889642aa9dcd2371faa405a2dcc6150b7214dc26a935690f7158c43d53b787da4ba29dac73f07193a8e3e184d2912f15847518896a76711f417d53b18d3a43429d7c2010c2d4eb63b28216a5d30d7467147eda5d21fb41f749f18ed217541f189f10625449e34f91269a3334643975199821e46629d5c4791cf31a7c73c53a98d3e4e228bdc45d22f54e9e45986fb26254e961499052a66b175499a4147879e13920a1c1470286423a88ad115129d137e34a84dea0df0f841a5906e9b87)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a043af908100ce1a245f087f3179127be3b6864b25351fce3278dbe8943019c34184a118ae019c3418f85110e17bc3f991cf14ae043c09d89ef18691fce03386831f0a221c81287f316d52b2e35a8fd8920b473c9bc88978d6e28fa250c0670d1212845e98be1179e225c4c782930e521a24396891b0d020cc482e8e3b1792513c8a285d90d76482c1f7489780ce1a242508bd305262f3c5f0868107764faa2c9c64f1fc512862508897120a164a440c5d90dfe3e2c23e8880927b050495c490587c6246c1da8729052612645e38681127a1c1c2ec89050d76496c62383eb274a47ec5ac810315963aa41079380927b1c343c493eb152230a44dc941516b91e2660e8a85135250545a64593912e12841989017110a3e1c2c989050d761e245d29097172924162ec82930e52246c340867f0b3f1bec9de83ee8b27405c44786650b2629a45488a8512c617949d74593a02e221c2f7859313162e546c78b888b27167c2c98c289147194c2c5459f8b3e267c9e28b448f13311c3c483f316ba17945a6489b849a430244bc0670662474c5518b730e66221c81287f38ca21db22cfce4b0b274284740457ba1422742250c57b09420eec340806d127a0a4c2cf82c50fe61ca4277891b093242747d78353015a164c80b88851f0e225c6148c1d17124e2c5a24897a02e221442583bb05261ca4340908d0f5a0e8c8d081410d76021c7568c468b2704bc930457b8e520a4c1dd84ef12361264340806d058a469c96144a180ce1ca414983bb09de246c24c868100da0b1484e86b714910896340815b077601b49638227044a0854250828f074645d416344a19236126c05f40678942019c39688970b7e324c48d8c9f23ae27042bd8c2f0fde303a2bdc70f0e56164c54b836307ce295c1d88125021e15ec8de489785261284033833111062a5c61788671382327c386859291071a04251872b12361c1c2b88cf3261a4ef4565925b0cfd219e395815b2892246c64847c9825200a224ac3b512361a04113806d0326055c3e48f8f1106189c40d84950f851f262038349283d167e3948323064a4e3a277c36b24f11286250872d0b7e019c38d8c51103a327c03384ef18da3e14442884b0b3d13be64f84ef13823e1444385ef0f922a5c52b83b12132043c4f78c2e8f933e144428f870baa4284617857310cd13be10e83bb00da495c0c98c2f0282405c442884b010d086610c846d1209128664f8c510e22019c48d868105260cc454b889707c60ed43b482230f9210fc2228b6307d6101c204835106b202fc2778c6d0ad217ac5fd86310942437a44bc331152e0a4c62880670baa1a0444d89c11f0a22147c388a318da225c6368331152e246c24c8219214230ba44dcc5100ce1d7c7c288851f0e228c44d8c6c91473e1c64f85eb27dd226e1988a970526019c2ea8681112f44f4433cbad193e2d8c9f7889b20a91f261f18223076a1da421f8409080e1f2422242198e0e1d1c2b98219202a210609c9206903b0ed44f847c986a21ea624e80be89df175489e85fd070a4d1406384ef20f51d7e1dd821d05261ca448d849900da06540958f8b211a1eb2033cc8300ce4de451c457b8af61c3c384873316de22146368f870e8e35ec64b912f23c919ae0d48dac86631ca46a183e706c6246c52b8e8b0762207414987c9074a0ea4251923a84331c1c3a38573202a0bec23e847708da48d40144067952e1cb403385bf19261c3c10c89c10662164c61785d911a2043c6ee8b628b2750545b1433199261c3c39685bf0432270439988851096221c2f78c511b1e2d8c6178ddd0bb2043c1988bad076a327c933886707d6225c1f7433199261c3c399888716c6377408785ef1b1e30bc4478665040245c44778c6c843301b41dd8219175a086c64f8bd50b2630bc19892c718a10cc610d833116c5164e036812f1fd10cc61ac870f0ac60cc40a0818b021e27bc4208f87253619ac6db43318ebe168433587a884331c3c3998887204a01b41dd868116c637743b6810f049a0b2419a8ff703ee0652033c293152e1a0410c83b5193e2d8c386835900ce2704a0a8f7927d633c4617810f18a209342b8849f285e0bea033ca9716c60d6464f83b505261ca4340821b2586019c6288331210230ba198c5630cc6228c2c990970c622bf210ccbad0432270464f93c516c50866149891b0d020eec9f98c5100ce47fc9028219234214cc19853f387760a4c3408c9f27d71ca42f287890b561aec1f5938ea5870a4c39483e304360edc340806d127a0b141a592c30df61bd437e86e70c8a2d641d487c10096054c0959242a5870edc340806d127a0d24149945280cf0a4c48d815b00ce4b0a8bbc12727e54236149891b0d021264036893d058a1f4c191908d22ee0d4c3f993eb21392f1e1b18b2d178e03ec1d454538e5219fc24e86d4a8a3489c91e4bd5993e17742f1926717aa31b2a27c5e50f112f1e8d392b297832f1c5e054278792342a47fc3c911fd2f5ea138bd6a89b124c19a91baa22b15c42e8911519e5512e9738ef4a83f089ca0f54498bf64fa22e9c5d30c5d48462e7892b0af2484492293e4a88f0fa4a22c0950bb607121ecc3fb1f0e446c1ec900ca54f052495343d98bba0f640cb82d2a6bb0d2c9678ea4a66b1da4111935c9a171da468549f987f60d743868f891f06414444388851122) (ReplayFast.packedGroup 6 0x1df43c485931f090436277849700ce043424a8c350d0e2f2460687d0892b474c24a8c5d13a2329c2b183bb0d0e2f840368f85110a212c10e903b0b4512565ea8b6f0d02019c606868723a6246c50b912704d639dc7d98dad077601b424a8153066a49a40c983eb03ee3f647fb8bb4981b4b549dd4b6f8d0e2f3c5b78bdc97871ac45e14b6f80ce1a043598b6f141d2f5662b80670d0228fc5b7c26b26ca0dfa316c7691fd904362778497021a30a461f8c371f6e3032086c4ef00ce1a045b7862d021a1a1c445826b1f652dbe6538cad0d0e2f846b486b127563052086c3bb092e13bc8e9806712361a043168bd500da043450b912702a62dbc73b83eb24d12dbe7ec8c5b16de322a7ecc6bd188d3aa62bf8384821b0eec8e9806712361a049c4847921724524893824d1fce054c37d86ef24f60ea41478ea90a9207ac860810c9d534b549ab4bd58d0e2f4c5e78bdd0d7a513a316c49723a6019c3408c571912179451f826b06fe11747f844ef892e019c382891b0e5218f414990e512f6496c31691b70a6602fc8e1832509de27444ac8ea920a625e45ea898a89df1a0439482930c7a246c1dd84ef0582326e6929054981b513c60e485987620d8c137882e892f019c42c8497202a3f643438c0d1936285c9bc88e2981b2f74538937918193f6654d9379147d326e395891b1fb2449c0ae9448892f019c24b826b1935355e83b883e892f019c24b90150d020dfc22e8d570d0e1c3c7d98733110e17bc6d88bc920074e243e84fb39396263c35893891331355e61a90a1138d326e24b8afc90b3019c42c8f7f00ce125c42c826b15fb447c850888b93961acc4ac485980ce1a0442c938911164de450b488b80ce1a0442c93891116238e64d8a7a9117216403386812712125c435c7d10db6045c4cc86b113952166033901512361a0442c86fb0c7e2fec6bd905511162404948886a90b3019c3408e771f65125e0ad83bb0e56019c382891b0d022bf4138825f20060894036928b03263fec2d8849b092e079c7c588e30c16355c42c865b09a5400e0338afd04d63ece80a8a3f0d0e31ce5ee8c0d8d66283a57ec3bb0d02417403682c5051e2bf2435cc0d17a62f245f08bd117ba21ac5e14c0d8d0e30346448fb3194d30363438c89186a30348018c72a0bb056c033868108862fec80ac7050c7a4394251925b2412405282ac27104be00a23bec325226e1df4197501592361a0474c90b904e200a27eccfdf27751f9e21f87e70c513de631e87290e0a19fc24e8e3a9d171a041bf4a3f99461acc51f4e3b8e5246dc8e18ea9262933a67848cac885718f46744421884210aa294c62d0a5136de2b893de9b5b01b41dd82c89b5311ec86643818d0242e448d83b106c609bc7d38443070218fc3e4848a94df42845374d7b8e5649fa692c44b1fcd326e3588a9c99233af477081731e1d24462408911262531862398fe698170dfc239888a97f718fc7de4bd5a02e22443668887102e0fcc678910322b52f3651e86b9181128d63598a34978f1ad43578c0a96df17942b187eb108a273408781411a492d5e2369206917f0fac45f4afd80da0eec48d92c709363f6a565d0bd18c129d60bb83a294af15e49d048a391460ea24f7c7070e021d2c1f749c590ce00a24c9c45d1fc5247e1c287550e01241664d8c0891470d8c1cb816301f60b523e4c13d0f91220e2eb85751f024f1c2418308910318340f6839e8b3f17642cf4867a6160fba40ec70d0bc6275a3f9d30d091a49923bec05322611d7e3448be08cc729d43448a988c972f343448c328bc3271434489928b27093485944a1a02e198c44743318a4a4e1208ac7f9067d019e1988067022a1cb42df86830e5a128461a87ef1595128634184a1138e428448244a1a516350c08786db239d0cc608a80670d120cc44338293093e2f844c784a111062f22250c70d0d121cb42f0877c86630cc408a872b00ce1a24396891b05260ed42518bc7093e2f8459a905d0ca233c2198c72d00ce1a24149833109422f4c5bb905d00ce1a245f0870d022a405c44390250b262f247ff898f278a2cd22c9c6890bc2263c32890e32271128624f8115894220740338683022a241403381150d0612848e98c570b26271c2f88c350fe62daa2c9c067022a1a0c5d9872d0b7e128448d8593186a4a548e78b6b0d06315c8e9872d110231cc2b4864b113a1d7c653488192122b2a3f9c7f31f09164e08a80670d06164c62b47f3910e221481288a28efb41749bc94248ebf17ac6d94115822a0ed44f884a0822b12840338689022a2f3c3af89a906622a148e98733110e221481285e1183a228c5a645e1822e1ccc10cd05f19ee221c32986df0ef9045652b82930e52019c396891b0662045482e84991f0a22142f0821911022a2c6d48aa28bc3019c1988aa30fe629f208ac4a100ce1a242f08be1121a242c5bb898f166a04549dc464ba04a0d643b6864b10f9178624c829312361784440891b04321c443948f85110e221481288a316ae36a45b948a39bba4aec4f745e18bc2262c5c485f18ac6045c3888f85110e17bc45145e18b2617c42f08b448be3164c48f891d133e30fc5a2811583f23e1444886cd110a3e1c44390250e2237743b68db307e6456c4f78115022209442f8876112ea15ac2a048a39146417a2c9cf85110e17bc2c94a578942)) (q (ReplayFast.packedGroup 6 0x4e241268e3112e241b44b14e31a1423dfa6fdc14d00ce1a045708dfb14fa41b412690029bf705343408ddd84de400a65ac8ff196937560d492589b5b395c54e4d678efa238a692d361172923fe0a6891b0d0211bc71b88fe88df1bf41b2836708de455a516c14911a90bf617e8a2c996b019c4718cb5029a12c4340906d0efa09347d94d0b87820f7c38482670696255c98182fe99f705240434cf79cbe30da5eac19317aa07ba65ad0a112e132ce5fc86b118ed32a63b490068d2309c43484c89961230bc4e0936118a12dbe5b7814c98e7019c58486831621311e8e0858697e311ec73c494f8aea253a5eccbf10d62316a5eac19501f6064a5bfc97b181d2cfe2ec813b04c211f4236826724192ba618692c48f4307ac3d04acba0b22b2a559d3111ef60bfa4b9c4d309321242498c5c30d15055608f8fdb02aa39ba1c0c70f070123fe48d868111fd24be08b897291ff09bc90e48e59ffe1a2609788710aee05a2343d06d14c113de5bf83ed167d0976300826d04ba13da316ca9d04aa41b43b68ab28c030f9c41782cf026e486227bc3e72436486416a42cd87924df20a6c72d12361a04166814d0b7e180427b871311fe497473b8fa70dfa18fc22e88e5021e1f247ce8bc88c030b3439685bf029a019c48d86810d0e2c44300925d1cee3e9c37e863f08ba23947c1810f0f92221c6ea8c348b57487422186fd1c6d0e06388871315d105361668681029a16ac5eb862d04d60e041bf462d98e616ae16686870d12324c0a686810c0209ac1bf848104bd0536166868111fe05345eb84f704d616ac19a834b17ba2ddc5f08bdb21b516ae1f4892e89df1594811414d91fe0b9416680670d021a24343893b19262a6c5888ca312721c141358e7706fe1bd422e814d0baa18b45d985ab194d05360338b110e2630d46448733110e17bc6d884ef029a329a497c493060e023c93748ff98e6180634382cd147d13de0338ace859b2f544bd82cd17ad09961328f80869f176409d925328260fbc2bb8f98859b2f544bd8bd5069e0b343448067192e13dc5d68b09125e24c417285ab193d13de0338b0912361a041f08769069623fc5ec8a9706ae4cd487e83eb09ee31449b38c9e89ef1744300939709ee1ff2606ca9d13b229a43258a5891ff23fc4e04bd5942e1a041a78a39178718f493b42cd859a25ec34082cd069e2b4631e9277142d2a2613791b4859b1a241668c8291cf300c1eccff9049a043c1068c0e859b1a241a78c9f0d12019c5848f83110a2d8c7c383fb25060f64636414d8e261ccc442880b1f0e221c40b835707f60b340a68cb48c03180488a48c58e0e50f2461cd83058510ae0f6860c869f0d3c4bd842a91371ccc44385ef204a18f47f38dcd08ba0934718442b885609341a780671efe178683690e9162910ae215834e89431ffc4058fe4869f0d3c033872d0d022f5c5448689193e31446178b09126224bc51c82e509422eb42d5c3f71f1217842d544a196120f841a584a119061da45ec8a9726c2509c4e047d98ac64d8a331c7d900dd192e1688ff48b270d5c3898f8320da33dc448824d021e1b341068ca8869f164c473834f1472019c58482671f062214405864a8bc31b142f0464b80ce2c2438686690d022d8c1ae83fb188e0e3435d827d23423f744fc8bac8bc33e0c44886cd1f12148482491bb03a624921a7c34f1136192c33185e11186019c3be8b0c9187019c3448ad10efb1c4c3be489b8e1a0d3c03388e711351d7e2308c04869f0d3c2c9c75f193d0d3e0b58a3905ca166c473834f0b26405c4438885112240947c3880b0d9a2eb446c8f890a4241248dd81d301a20c4419f87f921ae2f0c46288c3219d2f0e7fc8eed11a9164e0338b08869f0fa4393806712361a041e4834b1a16320c54b8b0906ae405c4428f871016086c01a93f7088a0fac3a48c47222e32cc94186bb04fa050463684a323420b1c16085930af20d3a473c68917ad226e54b8b09185e1df44e048598c8619fa3bec35719f515f623a920689df2dac3438b34892f0fa443b439585920e5416143818902216412fcd67194504362be8d7a80cf019c086838108f6125c12f847b0ef90e0612f810d00ce1a041c084ef202a49c493a438184de4e9c1c044ef94e21a1c54d449784de3a2a12fc25f00ce0434277847b1cf21a048e98a172712226c6fd425f821a019c12f8481092e21663438bc2892f097c086849719462164033425f84be13be086806709de239a5b7ce79142d239e473868716de2f725e1cbc317b92dbe086806726de2f0a473c497021a019c6518859092e329c386810d0ae20bec0878ddd16d51e262bb905484bf1e243438be117ba1af45e7810d00ce246c745827104be3e04a27894f17a51e2624b810d00ce328c3c488598902359a3c4c49700ce3a2c1358a3e89df17644734497821a019c340863d202a13bc93890de821b019c42c810c892b4e2450b410d80ce125c086849515361a1c5388a9d0efa11e49ed477d953a39e4335c6b313b11256340863d09de12522c9c11f0cd513be87286810e520a4c29991c324b6246c87a87ad1ef1125669290de821b043424a8497187e30dc7db8c1d289e30a462383eb09de2e241f98b4489df0ed4189410da142043224ac10d02d6125c8e9836f00ce1c1448d86810c7a0a4c872925b0a661b5471d835521ea) (q (ReplayFast.packedGroup 6 0x4443998381146a24ec0a6872f110a315c54d8e8b138d2b1e0a6872f110a06843578a95927626f47458a94946b0d3c3578a34909304443998ac7153a2124520810f0bb2325c92984aa958f0d3c51c458f8d5e2e3a2b4c93b158e2992088c14d0e660e0439781110b46163c442884b14d20d5c5c88dd10ac22e542b4898b173a05242d285dd189d2e463998381029a1cbc08885a30b1e29a4442893b158f261c7458b908b1f099c2c78e628b470e040a6872f110a212c5638b930b4616942b085690bba2e6c627c20b23c906863578c4e8223053439983810e5e221c442880b1096068468e85d9204a044431b8d7f12c63bb67fc9093021e15841f74d7f82221cb40a6873307021cbc442880b1096068468e83d10bb20e040a6872f0e5a3bb479081491afe41943514f218c6e2a143578edf09023142776c14d0e5e22144058bd9276e4f5a6bfcef7259a35fc25541118e66271c7768733127605341c0872f110a202c42581a11a3a2a6c4439025110a300c0888ff89ddb1ccc62b4d1d84ce163c3578c5116c627041f6863a834b0bfc1838f7b259d06863998381029a1cbc0d08a9d18b606940a489ca834b1764442884b110e40942d191c5203904160b28167020a06920d0c9430276501c1338d1d0b1e06846074edf910e4094442901d21253a2e8368111109139be2558e5788aa0b6a327c6ff0c9d11be34f846e97f718f45fd4e3b87c2478267bc4b119ed163e2c78265928609921a7c943069d224e2ec94128d371a6c449461d81ce1872718c0252469389e3a58ede98c318fc6304e238aea48820a1c0590285387618693a29b9b02348184da9879e063a69bc3111f411c7e38f92fa8beb07642fa4d0b861a43c267bc4b9266132d606690ac994f1a6487a4c899a464dfa639d22f0c012e1e5c392c91311311e39683d1029a3d525e1d25516c12dfe966942a960f2c1c35b89e68e671ccc83c8693166325ec5684733827a2dfc598873296ff392c54e93db0d262f0a598c69327aa41b2088c03b10160d5c968811095671a647aa48bfa59a05941b388ce8b1f250c598413d827a4c742c7413d827a163c1338ab30922099c4ab836516dd0c1618388bf06092dbea108493117f0d1417144918572124a0d0c6ff06f222fa09ec58f1a16163c09e8ab30922127c0d0449184ce1c245b741a18b1e04f4559826707ca32ec0d0849107064de4966897b16fd124624c8c7284af0144248413d827a163c13387091566095c5b7c9572606508212bc97b04ce068465d8b6f0946311c9bc82e506de19a40a6840d1e523d8c7908f6f045e0c6401e82571c3a13f2639c3e50e124c0ca149218988f0f94384848f01260144182930307052dbe133937912f6311c5bf8017004a05ec79e413d8b1e342c2c78b6f156632ec6398d1d12ae04f437f941d243131ce0d08cbb0bae0f941338d370e123224a06813d06f2190c653857118e6388a653d2a10de246aa0d0c267230e0a7c0d04c8999760f941338d3726f225ec2388483243200a4321828d188e389c639d25b23a9311e0b28b7f881a05347808f291ec60e2c4ef86af22a92dbe2c78d0b0b1e1cb455991cd0ed6175c94786f710252ace5bf858fa69e28e2245c70108a2163c24548ff82de3c02136c26d00a20b3a45fd2210c9d1f264a191a28c9f0d943e48e17243118ee0a492f919c50f161e292190c9d15de1e083df0dfe15dc2ba91bc89ab322454b43ff88ba13521c8c12f0bb23cba0aacc97175a164c54b41118222055210cc1ad0c4d0556405814919c60e44117831909fa1f841ff863b0ad616420a6c06702aa41e40338155162a053435886b315b24eac4f441558432055451c931d1c961cce51c8c0f012a1c4c399906d218e2244126810f0d9a3a941068e6682ab05340aa8d1311fe1a046e6824d20da238a0aac8bf11fe053410c87130d0205549c4824d20da3dfa0aac14d1236449c012872d00ce36a43408a1716de1f4491a873304d60fa4559845d110e0d142f78c470936055245fc219029a019c48d83c904360f8c0369127023e484c93690c903861d442ed844510e70d2c50b464fa57a008c8de45fd8ea60bfa2f8c6b116f9153e64f8683194d09860368bd48433019c2a790790a9e08642ec82611c96303c51c884907d20254087943684c3153c10c85d9029a246c09d8c0f147211dc1304279909241b4087824d05f61bec1be4265827621cc17d827904c9153e0a682190bb211ec8704219996a33dc65a8067043241e42fe8e80843332d40339079196a3a043898cb504323e0c44388910bde1b342a78c0f1472099ca11454f981e28e47338267041a124c08783350b1a3fdc32782011905086665a8cf7196a3a042a7806723a232d42f88a5116122c7408b8219202d17c62a78cb50bf9153e0a6854f196a17c424f8c728be317c465a8f8311221b3445f8c0e9bf7325c6498c9f1a4b1af47c445f1878227c22a7ccb500ce153c2f88971139627044d487d912c517c62a78cb50be217f63be8e4a8be3019c5288b090be22baa2ddcd2514d1153e65a8e81196a019c83c814d196a17f42a7891b1f0622147c385bb11221b3445fca391cce099ca2690288b770f0418985bb117e031a2feccb5181d16ee1f385d50782088c87e8313018e0c8c1a885dd03e602fc2fe8c7d0b76317265acdfb029a019c34088ff196a) (ReplayFast.packedGroup 6 0x50e0a181558d66282a0a1c1431712262c3be8a688287053439683d107d2021c135835512f606940a1883726a2150424085f08287396c15d8198810f021c51c411186ba2952043ce630d5e021c09e8dfa810f1abc0aa405f810e2c540438c5b0222021c02f813d070230dc4e5814d0e5e22144258cfa80bf021c0888a9d02ca021c54e872d07a204440a687130e5e221c812805f0286093e8cd89ca828726742b68c1a80bf021c54e805f029a1c4c3978887204a300c12681430d3e125202fc087153a04440b2814d028625ec1c0872f11221b34443902504d60b943248087153a1cb41e8811106ae2e1c6018ff900760fa41aa81a51eaa0cd415d82a3083e3af4791805f045e16620d0c59504b1050e043811102862c1c54e814d0e261cbc4439025148230b48cd89be8287021c54e81110286059656f90a112dd050e0a680870e6a22443668887204a2a740888357170e0f647e0408782ca43a40a1814d010e04f41c0872f110e17bc0b281a102222b3c57085a315d609bc89f824f15ae12442c7424f8c6e251c928414382ca12ea043c16502221cb40d08279029a0f447aa84d50d260e04570856b15d62b3c5288971214a158c39a888f0f7a2214425888d0cbe221c2f78a5112e2236c58889e9022e18dc2b49251049e094c9fd858b0d82021c22f81428ad705347aa86930c9209ac575814d159e3c741728f550ad60fa40d2456b85760a8c75e8f23006208bc12c87d521360a146f886370d824942106cf7b057d05960b2820d0ad50e262b18713071115ae7c1888510961acc4458cfb144d0836106856b02ca3e0c44385ef0b460f94137936d0b1e0ae4a0b8493011e322422e8f83110e17bc7f18d5a8b470f9413782cf22f62b4a2c7cd230b5515ae2dd820d834205947c18887204a08342b5919b111515ae39683d112c615b4542420d8e5a09e40a683d11eaa13547c188910d9a0b94135856b012a124c106833505764b3420f92f5010515ae0b28d671ab9135608886af09a9059608881a1029a15ac60e899f029215b42d182b3057a0ae4153911f06de0b949a0858f02ca059c01180b905c5163e7778ef31de23ac41868b71019a1b8408a456b8222068439683d1133e15b460e41a18ad606846b890790d3e09bc9c4456b8e5a0f440a68355034241e21aac69f1ea906860d083550d621abc3598995134a4eac4a8435583420d546ec869f04de4e2450b843b84de1a7c691843a86ab06847c18887204a0d548cd8a8486ab06840888c1c83433e0c44385ef022206841aa899f1d021a7c2c7443b88de15aa1aac2791f06221440593b7034204f41f38b6b0876158c0d08f83110e17bc0a68dd10b760d541379401070516ee13c813d171d163e4c98fa6887706840888e5f0d3e37720d0c58f0ac6068421d86990e26258c81186351136270221dc14d138e258c1ab8dd083431cb41e88279029a2acc0a4814d034210ec77b41a1a37e06840b392cb03c60aec610458f84f204444cf8f83110a202c0a48a7d11aa30fa13ccac90e5a053413c85bb027a0f447aa86930c5a15b42c7462d8d5e26122ddcb95022244140a6872f110a212c446865f0b7625f44c38563071318dc6e886730712021a2ddc111220a05343978885109605240438b888b473c040b3817b25ae078c7748ecf02e63c5a2b6c1a125ae46fa13cc279159115ae71b921c84f304442b5813d0b4604442b58699029a1cb409e83d1220a09e4689869112f615b477b814912fa226c4ae456d82ce2a9496680ad03c6502a13cc27912fa25743ec89848ad715ac731869f04de4e242f8456b829a044439683d10ad610ec77b856d0b472e044bf877d14b915b60a4898a887705940b38aa525ce008c0128107017202ec171843b0da61ab22b5c69f172a262c3578b8526c2298a13cc5bb171106868df8167259a078c64841118342044434f834f188d068683c811103421a7c23d834f1cf209e448889d283430444399814d0ad606842d1908507020fa492f856d0c5a11dc5bd462d8bb21cbc3578a630d7e2ea22d1c1a10ad604443998381029a1cbc44390251756168c504863b280a18b22d1cb93120626242ec872d07d215b45bf83d1237d068608887330702053439785a303422104563863b0c6e176433848418c7650120d0c5a30ad60444399838107d2497c2b681a1029a1cbc44386af0bb240944428a950c6e3bb472546bf8c6e3b7a0d0c1a108ee1abc85a41a1829a1cbc2ec81a10c6e19c676f8e4a8b4704443998381029a1cbc44886cd110e205c81285a30c76501454e8a4118062f0c51b463b88ee284a2d2c3ed10e9168e2b581110e660e040a6872f11221b34443902507d2497c2b688e7153915b61f48b3e8ad704448e68c0e8ad318dc35f8670822304442b4873320f243a446e91c50a8115a60888b148a8309ac29ec5d9064e4a64543863f108112ee3578b08822304444248b76822304442ec87330702053439788851092168c51a856914062e4431b872f111a197c339827f00b6425435f88851096202c3078a691316241c5059093029218ec83682531dbe15b42b585a50a8211742408b9f097614f45be4b919cc6168a501c6b3140528d61a78e6290932e444248a350c6e04442ec8733070205343978885110e4094776866a969b289c6f78b4c97232124399834f171f1abc6fd4a359092)))) (q (q (ReplayFast.packedGroup 6 0x41e2088cd7101f303e41ec811081f303e454e814d022219245da8b6d0e261cc4443902518062244366881724aa0472088c11114710476389873111221b3444388170a460d5c400803b07da3df44f0841a8223017c98e80f902221c4c0a68731110e2244366881707d22a74291824d070104465da80f98356017c08e826526de094c088816b0b36447c389814d0e62221440588870d6603e44fd42659472094e13c83e90356017c132811103561c4c0a6873111221b344439025286602542ed805f023a09e49b7870507d20d743a38a570c0615e463c85cd071208746ea85fb13ea094c8fc87270aa6211c3ba438987d2176c3a388770e5a1daa1aec713029a1cc444886cd110e4094a1985ef06ba08744fa810f14fa339c545435d8e261cc444886cd110e4094a19835d14f90e0e6738e15021e0ffa1aeca91206e2a2a13cc1ab0222017c98e814d0e261cc444886cd110e4094a198e4a81f3205c1f693cf20a2073440b871306ba4f3c1c4838f01f215943e2411182aa017c0d5811107d2398c132cd2304be04c40908c8908e60f1212fc2750706097c37e912284bf09d469183831e7a1bf4748411182aa017c0d5814d04be02542ed83e9043a07140cb8e19021e1c4c3988887102e04444008a4d14d9097e396811d0356398c9b7814d1712097c2ed83e90e8e1dac43b425f974a40dc5ce41ab8e2617c40a6873111221b344428f870356184402f816b0d6230541fb8feb11b246ec7ea86c50d86245c48c80d104f106ae50b805f263a4f6c0a6811d00be3ffc13287d10d62148c126872d0356097c2778bf884cb0fa42f88f8311221b344438817029a1ac43578a770a460934727826483570fa438287470b9e06aa09ac13509024bf2132c6af04c90e263898388823b047402f8a8900be047421dd31d14710e267fa86a9272509963588b38823b0474132805f02d610ec3088713029a1cc444886cd110a3e1c4648a8511962a8c7c488d90d861b1482491bb0be603443e342538e26053439888851f0e094a08ec389023a053421d8c0d15222a1453e8563206910ee1c4811d0e2609940a6873111221b34443902528661c4c0a68731110e205c359911f169a27ec2b18ff50d52408a1c4ca1707d210ec3898265029a1cc444886cd110e205c1358e4f27ad047621d805f023a0e249ed425f8c6e3a6412f411d8e2609940a68731110e40947fc810f0876148c1268df50b06192402f816b27ae148c3898731110e40947fc803b06ae221440588170c960fb49e78ff5071e03d4118825909ae047221dca391c96164c13243f591e64d0c4419312871323cc2409313150e220a132c05f1cc62a24132805f1cc605341fa838902aa08744fa85f087131c4c39788851096223432f88870bde4094087812b023e3fe452e88c10ac621fc2c5845d07123f9c3498a6487eb2e241fa875302150fd663185d5043a21c409781c9038644345528487090206347c0804126424972132c2650e26017c0a6872f110e409473183f517062e342b18b29272618dc5d18491151229821fac14d04ca2e242f88b950ac640d40aa43d99512017a1aac64f05a9099602f8e63025e0d542f884811bea0994126868686ab0534389872f111e19944438853025e17c42408df511120994474824d0ac241b452f8a5d0bbe16e216bc5730a5a0b4a13cc1d30f8d093e131832682230d5c08841a59bea22cc0a1c139024e21fa043ce411d6a480a03ac97b04d60bfc7bd81a50d3e0b0202fc05f162a01d409e805f029a44444428f8715922ad45888b1d07e641d203ac05f21d2053402f807507d20b9439683d120f21924135897b06aa069419a8f551e3a0aec1518ebd1e4600c411782590faa426c1428e290e1e1e0203acac900bf09e4043814d0e261cbc443886900be0b5c127813d02860f6461b8611029a1c4c397888510163e1c44385ef102e166c6518b6d195a0d741f693cf11b23e241c780750d8e03d467385f487b3272c5b6943f1915093e043814d0e261cbc443902500be2a747fc810f1bfe093c61b42d784f2021c0a687130e5e22443668887102e0fa416b82670703393c5b642d787d20b9413c8087029a1c4c39788910d9a221c812872d07a22a746018ff9049a00ec08783810c9225ec1aa81a5066a107c20d81f707ea0b5c1728f551e5a0aec17c8c9101050e060a68713010e1cbc443902504f22a7444886cd11cd09e60438bb4828705342b8834f10ca050c4df8c810b4a2d820a1d40508ba250c09d834f07ce284c82b8471241a093432b8633112d021e043814d028609e409e838107b234944fc8b6a87b32dcc3258a48870309bc1f387130e5e224436688851f0e221c40b8e4f05ca2dcc46c8f891a4a41248dd86c30d8a074c49d8939124909e60a1814d0e261cbc4439025010e017c13c83810d2610ec1ec449191d6300a21dcad107030534389872f110e40941c083d98d66447c445919b13b10e060a687130e5e22147c38887204a0e04679810f1ff2094a1c0c14d0e261cbc44886cd0d66222c518898d201509e639683d102860534389872f11221b344428f87110e4094043826b12f60fa41aa81a5066a094ca1991bb1e11094e6d68feb1545050e043814302aa32ec13783e704a623d42258c7284a709bc2c782b926da10ec1a7826f07ce505c249808f0f9e32220b2c6cf1ead) (q (ReplayFast.packedGroup 6 0x4a402f9286873f04a4215839f0bb6109412e844b0d9e12642949356873f0e7c12e843b997610ea212d3551da90e7e2778455085604a4206805f0d9e0324251839f084910ae03f845304b90e7e2e791e5073e14d4215450396be2e9c1f68b0289df436436744e9815e02c436b446f88de2bb2223c01b004e01fc9f8844689bb1c643b093b5113d11be55f83fb15562c92231cc2b183e218461244258c0e0a247b043f587ea1094618444fa62e30f221ecb4f157a0fcc1fb8aa888772454455442588c2119460343f588c611945f343df91760b4447c4125824a25621ecc54f19610f1602f8a788787266435a89c0878303249f08f3e87731ad456c43b381c20c1a1d7c0b9015a0d4a1c4d17918dd0d9e35b8b0885ab181c16a436594ea00d2156c6cf067a0abc15681f4865b0a747aa43138d420ee217ed11307a50b561448f52858b181c10c8f5284eb304c35a8c9c825304a4133826f147109b635b8c9c825304a41e083df04ea09b4160918705fd0a265ba868518fe177c62f42758782031c6878d1f04e909b606384cb04d909d62378a3884db031c1e08d0f2566347c23783df02520b2415f86991ef64c6a094c0c70782343c68f846f069628e2092c6b71381036e0f985b0818f036c37c8749018e0f7c1e08fdd05aa0ab40c192f681b70f04063812507be1c2406d92b3075e0d8c395829b07660ea4037815d015620c48de40db81b62a2421d40db9a3e097400d80c707be04a403780af015a0d4420a8034818f04941ef8709078209b495983af04ea088c67585d50ed243f41898409080e45a406d82fd017e46cc2ff80c684eb210c13692b504da04941e0909906c60ebc959870904ea02ac05b855d0042243c1b3872b053a19d41d4427584da0d8c092872b07821c24418825c837706ec212426d878227c442183c104da0a2413a8ad31a46112c30042899a3e09b41e083df04ba099c1a58f9b004e0d92136ccc3078228e463983df024a09b4107821b051209bc823874507ea215c0dd81ad0a6241dc054426d99860f0451c8c73024a09b401a802709460cb49ff426d99860f0451c8c7304da0f0409284a3069209bc162426d99860f0451c8c730c7e0f7c157904704da0c9a1b3c7a509a90d961c482bf0cf61a8a1aac75f185d0d3e613846117f90b3e231846517c50436012810c826f48e425481370b610b1668782c506ca0a52136c26d24510a260df928d02c107be77488ff1d9d04f64e08465133d04de05d907c825b00942474129966613ba092c129078204941ef8b2d059e0b541568367025a111401a8f1903de063c6c1412d84362cca094c3c1024a04b409b818300de02c41a8803502520f642564129824a413c0374125824a1d9c1e182170dda137414482af0a060f7c37982d503761c24212843c824b13a41a785db078227c40928473269a31ca092c12509d20f7c1a783c10252014c3d24129928604ec1aa4125869e176c09483df078227c41678125027a4d34605413d87be13a41e0826d11261e92094c4e9078227c41a785db02521974239934d0c0104a61a7856b07821a8c1ec88bf0ad2099c094813d078a272a094c4e9078215ac1a786a307b222fc68f812904ba113c2268569053a210c38492f526e24a140d681b9021e217409e85db13e2109467f92ab0a6e2c7c57c8ae30c322c022b4c8430ad24dc42b5813d139d15a61ef82cf1a3e09742ed81b90e1210cc752937b027a3b4c521434f87820f7c274826d0ad20d3c3e745698ad21f2424444e989d20f041ef826f11e915b62ab820b0aed15ae0968fe889d315b42b583c11a3e09743b485570ea20f7c27485778a220234292855c89d32a4c2ab802509da141427490431fa515b62b688431b2915b61ef8709108615b43ad44d589aa15dc25984b51d9d15de76384b71ee515b62ea85570ad72f5c1e08f9e8ad317642ed848889fb362c27e830d1e71156e5b18c9f13822c249b48c508aa7154c4dc43d985260f6213cc27917b9154e29d89988a5b3d447a485011db50e263b391930711140e1ef83c30ece1112277c183059d135e78b8ecf02e23c0226acf6f1ed212e476144bb80a2123a24ac81f147112465ea843e87ff06ac549904d0ab90fd623988f4827b1cb409e86a287cb14949f143d987be0d8c39483a508120d8c39488a2878b1acc4ad4389a73210f21c0c5270c510d76298935a826704cc1ae84b909663ae21aecebf096a3d221aac47106a904a62eb83df0aee4a841f784710252193c8de42838902155a129c22f1c3a4caa10cc21904a509e65ed8be084cb0b44510425f8a76304a129cc4b191e17ac9b94219a31a4dd49b941ab817a38220b2c0e70ab504d69f0816482673d4475d84b71e8504c635084e482571c841e3828282431d1c2e78876823b21fc7c58d58822333cc932883f24b217ec281821881f3124ca10831f1f59017e07c8b1501f243a41f4811d0242017c0b5821d18c604444fa811f025621fc04a82e51d0a11cc014925d04c6124c15c82bb0105048e4798df51166048c099887e824303e40a6805f022206ac08e90e9026a0f9412f810f024204c4644845d0e6a221c2f7858d15c106ae07c8aff04ca053407c811103562b2439a88910d9a221c8128ae104a62942132c0f921d1094e81a86db0dbe043ca1a8370835703e408e90e900be0fd4088411d81f2) (ReplayFast.packedGroup 6 0x195e37d86ff28a117c608185f10cad13b6474857320ae049c27680288d0f1a8495f4685884e481c2418139061119d68a287290c320a4c21d867505b6193c22580288c9f0dac07d864e8ceb005c43386ff2479144638a85e51fe1143e105850f0a2119c627488088caf172c32b425f991a097c5ef46578ae60bf2327c2932111192e027827a8c8f0da48b6463b8516096c1604637a482461c1d2463585760ad4249448f85261ca401a93a523da1f6a010c0150042123c940462d80fa4f7202ac08f04d201a423e813900a918660118369051648f2300cb5724e517ee30082fe8ba7123c25d919c8b7b409440b85288aa702541f485db13ea154c0e245ab8afa017a2ccc25b04d245dc84e457d825203aa219c5e50b3103ae0a680ea8237421c21f40eb8e6a221c2d586af102e12442ed80eb0e0e290404a83e3153a15f40e38197023610cc69882cb10de2db22bec10f0af916ae2488a410e6a221c4fa810f0d5e15f604a8a9d0b7a3722046d2450b6101ae035808c8aa703f45df40eb8922290407583e30bb6086c04a834b1d4a34c412682cb0e6a221c3578a9d1b92043c0e38197102e1abc54e8dc910de25dc5a140eb8922290404a85db25e203ac3d7834b1a6103ae2488a41012a176c0754551a0722efc82d40eb87c60d2c752803507923062046c08d06a21544075453d81f645aa294c35f23320812248c649181d0b3635b89f2841b0f24036834b07c20bfc166820c88272034812865118050b861708a96844f089c1e4876900da104a16bc5cb05ad109e2ba941c882b1a6c493419b8e8e3f7c935800b0a6238b43a4874b03e61d341919263084e1f9c48d86f903361bb420a91c9075102869b580bb081a0a4c3db80a10542429c0cc432f864a0cba23fc1290f81070606981c087eb176c6e6434f8e8e247a199c6b518290b8635a8a7a859f0b3c1a7424b87c6364a0dbc11f12f6285a090c3e90241054e75a8ea8823f047c17085d30e5a1dac0a985d90d9e285c1f488370242332475786f50df2002c29e857d067a459c2a991950495054e094815310d6238a0a9c72d023e0b840a681290ed6285c1f481210e6a221c2f78cc90ba6238c3e886db0922043c22e83270c321bec37a86fd0c820ccc24b81b70609047e08f83f505c2174c08f8a1707d2332429e91c508ea121c2b88db7120235ec23a85290239047e08f8a171cf2285c1f4814d0e6a221c2f7811f0baa04a422e847f02a6343434f844310fe38c42484153829a174c2ff869f023f05342fd8129023e1c6c39888870bde238c3e88bd91b1e266489f898e823f285c1f485d3043a318c2d5832706fe186437e86ef0776047c0a9933f075118661f486188b5717ec38d814d0e62221c2f7845d0b5517ee2e985d50252285c1f4862d064e1bec320863f0bf60c14686808f1af600a2316cd5707d217547f0862d177e313404787ce8c5b08742fd84431f22203a30cc3270c8221fc047830487030e0431745ff87763d522ddc57311d206b417e41438df6050c17d42e185c2174c34f83b5142e186483745ab8fa23f8c5ec45a98ae211d46bd83db890e11d408e42e190e6174c1ed85ff05bf1a4c97f42478e52419c12082e105be510412380bd262a16a447e43db8ba605342dd83e30bb2285c17f8307059601f48c3853d08ba0ed487e82bf1b063ffc09790210436070c1f581970e361cbc446860f110e205c1ed85aa8c33461c221925d24822d62125c28b049516ee2e983e3142e0bfc18383b50b7640846c18601a30e0afa2ddc4070b7517fe1da85d28bf7056c5fd45f582b6063a1dbc3b7006a05f482945f183e20b4a107c20f256d0e461f4906f069601d410d914f0721174e2e98d711629174e0a68a1700be41bc16587130e62221c40b93d9200233a22ddc23b05c61a7c8998a868afb3a342be45b986960cf2248c7d11c2a32ca209c49108261d6431445ab967a2d747bb8b348b4b02b48ac45a388a2163a2ccc7111a31164e00f80210c8d15ae8d9856b10be174a286c50d09d602fa2c7cfcb107116362ab8f4c8b171bf49e8457f9f1e18ba2bbc5db225515b602683048ad746cc7df44ed8bb615fc276885d23ca47dc0d9924f19fd15a614d856900dd154e82091e90389122e2988ea2815702ac03743f588f639aa1bcc3f517890b461688c9884df0de4245412984de4de409443b180523fec07d85b086c7154c4c7426f947209bc09483b106c515a63e983a48a534dac005436386c620ba281c9ff179913be820926307a5133e26782da88af140c5578ac2878f31a45cc43c59d6605bc775412b920221e491c845714cd04a609484ef04de04ac1e3805f078a163c15c8493250d13be094805f02560f1c7494495851a0b0a21dc3ef11a21bc48d643e7808e01ba095c3e7025510ae973816703c618a2212cd171131104e90b8e2e87830f041fd83f716410f0655383f315750b465b282d1147509768308510825704ac40f825d12ae28e212ec25d02561be457d412b82561b3c094805f081a0f02095c12904ba04ac1cfc05f081a032479d412b8eca04aa133c0bd08250976094826704ba10942ed843a84cb30e41328b4684cf13bc013839f04ce10ac24a85288a9f30fc7db8c3684cf099c5b7442b8932128c27785db0856112c29ac56d0a1514a6094805f081a03249f08f6489df13bc40f8c0e89df))) (q (ReplayFast.packedGroup 6 0x34c14993e7228e041c2ab829327ce018415482a3053a0fa406080a31e9a0d8c1839165037203ec9b840a38526176422a828b00c20a4c9f3810705520a8c14e80c1024e04e401480a3023e49cc392870308a20e749b8411f87d206e418340c187d21c9410b8f310ea20302083c29327ce451c151829d0925034e0698a1282031d4c3a88f19038e078496c40d385261cca060d1011dea052c0e581cf03b63c3c78d8f3a8147181c2ab836313423d3a032c5d70d090186001806500c1025e9d4811e80cb0ed49cd869f1eaa019c18e813480c30ed44f8806500ce0ed403084171eaa025c6c182bb0889025e1da800300ca019c04b8f550d263af4051811f0aae09ac32e8f4d16760d8c5e080d314dd028e1da80671eaa1a4c39940979eaa1a4c388811f04d61c4a032c00327360ed416f813480c3000c14980610536025c9d4811f00c9025e154829b05420a4c9cd83b51b0639cc12080971eaa487c03389db145227f44ad8cd71441025e739939b012e29e2030c0610526000c38283b5082e0f8c75e806500ce3d54151829d041e3cc408f8f1d28323e4c0188ef51c063c3c21881b91e763b64924878e812f047c039c48106fd01ae12f858c80c30a4c00183b500c21a7c03580671ea901ae9cd806a80c30a4c00183b5082e018475e806500ce3d54151829d1e62047c78e80cd09261c6c1208f2d243e0c2c3fb80c10d9e32d4a0a854f1ead01969cd829300d50186149828b000601842e8806500d209c413940699bea047a032c003076a01843a281d080c30a4c9cd83b50e2223bc16a8067065a047a001c3b513e208d418983b50006018403292db020203ec07e809707461024034807305a9025e1da82a10552083c7aa806705aa01a62e782fc80cb0ed411a80611dc2000c0348097076a0194728872909320a4c18a86191f1610249f885cf09d9025e11a800306260ed4035807380ce132c7aa406b876a04d2032c6071ea626845408117182e30949078c2a80c31c1c11a8003076a1764030806506960a840b1806b08460e8a035c10302ee4bc4409804080cb0ed411a80030bb201943838163099e01a4035863b0c0101ae03283b5046a000c18985d90e0e058c26782c1049a01841b284092832043c34d870b00d60ed430390f900ce1cc40dd8f5880cb08d4032800280d701ac5094065851601a430040618e0e01a4139828b02c60fba001c23509620ed420b838700e60d2c05180971d7a01840328409085a506478780031de901961f183a30d86040c0bb80fb0ea245aa030cebd082e3b840178065085a3c3c64881cd00c10196791838707463cec0818f0700ca1e9c7968f0f21ee078c3da4097876a028c03982350e0e058c8d88097085e4ab204bc3b506a20d2c1d1810302ee0f8c09c85d9038a204c04b40a380e60d2c11a8313076a0a8c14b8f551e3a019c4268c9c811325944ad4073846a12c41da838700e6102408380892832028c7714089876a3af47988407082e022477083a1005e1864954879d067506ee7d48a8082c71bc432b410780e608d425883b5082e0e1c6be8ebd1dea022405180031e1d028e72881ba81133af479880cd02964a1405190e70f261dec1a04073876a00d4044807323f60e8c08181e305fa0b12039c3b5006a08d4258828f020e3cec7988ebd1dea033418781db0296087c0d68f07041e02fc0dc80730a2a4bb476c414b9dea3af41c392851dc21b44077814a820f0ed404480350962040c0bb81e302c6041c17e86070cea3d4c79d8f311d7a3c1c77081df13422a04066830f00e600bc08b91db182e147428c84628ceb0ed4044803503c6058c083817707dd0a1e011801704f508d680d83b5082e0f8c3be840927ce19a439482930c320a1c11a8d830d8242241b5924325b604e42ec806f0cea0d44222c2b50f2d08d61da8f0f039a3c8c75e844501960d2c87b877f1e5a145411a41cd839e073477a81031e0d11161f18387088a3b8c3a886c4850f0ed47918407082e0e1c2168f31061a0a1c89a87f90676360c599879686773c8c798830d1d7a0afc066833b05ca21b40258ed68efb0ed418a93e6891f019c7c64315876a0a4c79187290c3219a420b83871e764e94247930702060d2c87b87e51e0e0c5479643df87be25123b0c69d228d1b1608186c48007000c3fd4641a4ba00a413b8c0a849f1904127475f83c208aa354c72b0d511cbe2f2872e8e8b09ac837918726b9115653392d5095611541c24733a5aa4c048e293568abf1c949d6431d8e0a1cca0e8c7691af229e2069cbe105be1c6c0338a0f179e17946f18d910abe42bc35c831d03a2034c28d890b121a2ee2399c729194e0a4c31e90e524b65142397c717214622848454123824606da389c711142d0b7e872853305be0d2436a42df852618f439487050d26439492d922719360b7a388c427274e1e249894659a06647147f341438cb2050a0aac15517691bee29d8c048da7045c61746c5a832070a361c3a302ee10fa05bd185016e02d4059807f00f64e443a487510152225212ec25d0aad1b06a0c8d8c8d7f264453946ad86f2122412f85571ed11aa61b5927c8a931524300469b8a92186430046918bb204e48a582fa8b770d2c87c454982724eca286d1f3151913b637d929d02060bf2035c4770fde15cc276828b0746101c204854905fa16ec0d9806b0a19) (q (ReplayFast.packedGroup 6 0x4aa1e6d2a70dbe46a20d3c3cd034d0f7666088d0875706dc94341bb8062503c0dd40698eda0d7c126810f1d3201a216fc5ef10a60b7a1d0d3b916b90e262b88548834f1d9c638411b87c6069c0d6811a8707019c16a8383071232921cec95b13b6045c5104389822e08ea1c1c06718790dfe34f891086f322cc0db43659d4a1daa1b0d2e321750d6638a8d9e86a318fc193433d8e0a42da19dc42713890cb63d78302820b4b348af810482c7360c0b1431d84064a8c30d4121804a0482189c31313a6390c54b831302410c564718313953a392c012866a85fb0f8410d85db012a07141e4834b229e34c216fc5650705081e2ed83e9012a081ca10427b804e006c13d42d5a67a2a82168c5dd0b610b061f9848e85470fdc6cf429b8986471214bc53926090a3e0578325267108ae440860680e3077c03841798a4a2a7a07dc0fb008605e4115424f86ae12847fc423b93821a0c4e7422b825204fa110cd511a9e1d6a103c1c7059640fa0d4c3590e6a22d47e0828f112106961f68206824309ac0db40fd80ce378a050cf8b0755020e37a87470e9a25ec1358e770d9e0c9c041800b0a0e0c1c15d809d85720662041c6f90dda16e419e936b081a028415c8360804b1c1404a802501063e5437a8e271d09020e8ec809d0e9200944fa83e9288a03f403d80950e0a020c0e484730b9a479c50c8d331571020e24983e9004a511403d89f501fa302c0d2809505ca0aec15c8129049e05ac041409d804a0fa4a22807b0de247641358493063e04840d3809d09d6366204ec5db240602741c2412187d20094a22807b13ea03f4135849318160aec0d2906302520ae40c9824e804b02541f48121004a09ac31a925d06090486135942109260c7c15c823a804b00940b5809505ca020a07fc26b0609009604a85db07d204a407f8025003611cc2e691e708b208aa07fc12901fe02541f487050242152c3108949247d0486135812100462dba090c09519fe03fc74385db207a04842758e4109020fa47e685512836071a090c22104220fa4382885b1b26187c8ef81c90ee903fe80991ef0352176c04a83e90e0a03fc094876b1f2a04847cb8f2b2456447498780250457361c62640ffa02647bc0d4869d18c203fa0d4d20301ce0a5a07fc5db269a06a480991ef244a48ac07f41a98d3a190207fd01323de02542ed83e90e0a06a42c091df038e47ac30e81e701fe1c8c720822b0e02196c249424f87d202542a9824f06090a5e90191e708f21572147c24d0d9a50c2045c75107d2022c9938a1a840f081c087835f0ffe409488d8829229a1f7a103c5db012a0fa44fa81c703ee081a102c3f3012a0a3c4149025102e0d7c7eb8204851f48dc8ad81f7066a511424981971bd10a2e1da898084f303242d589de84ef29944af8201151d032e065918322f903ae58d80eb161109ce2d9860684e3043c0fb8141031d083e138820f029a2f7a138cbe117ae09c45bb80c714e2083c5ef8b19110e409413b824d04e509de1388b77018e29c41f1820f17be2c6444388170e1a06dc2ed8b350492043c6fa8bc9282a263c10d89f50386283c0cb83dd17b909c61078bdf1632221c8128bd7025229c413882738eda2cd2138c417041e2f7c58c88910d9a09340db8b3527da456c16582e72842283a125c14919c632e439f85dd1056402431442478d2e48e2107cbd70ec22cd4107840d17c22b3c1fd82471e75087e39090ea841f083c4c7869d22a1083e107821f166908d61ab83f72301087e1238be106b2087c3b291c71c7a2b3c5e783fb19c6203481292c91ff22f240878424843f0d64123870317a6087c5bb8767046a2f2466f824b17a108d610f8b770ece0d645f0823509e22b3c5e783fb254d087e5f0835907e608048c081171792176410f426584024042123c3bd17c22b3c1238265179e0f3c4c7869d07964b0413c8b7717162f4a137c5710e4646448d8813788ea04da132c24717c22b3c0948a71079e263c0a483cb16ee23543c388a504f23faa123c7210d1e2b3c1fc8721025229c45f087670eca491c5bb8bd3049a46243cf85dd0bca178c0a08bcf27d22f420e8d0250bde074211ad1c717a617645eb8be11af21d9c5bb8201043f45fc10f810f11a22f3a10fd2a52715083e0948a7083a30dcc36f90a8839b100469840ab8d2e1bc41fc87532871005600a80aa839309dc131802882131c047e58109256106ee1868df082c707240e280fd25b5054e029856c82970a242be8107820e2b2c62a4135904a1352096c20b26024714285411fa692129a020c0d5219e2ee417284f90081041e565838881a747bc2748edd0dad030e4dd896d07ee260a060c1c90ebe071a051c0170259022617d83090de21d441fc40858e1209ba035d1ef1f8501861838a128057028c0308387018219a439490d90c323c8c16a8e5102c601ac3278085270e04fc58791651e8a00ac78e8ed906f213e404492db1d79022686280c315ea1f82042c5cf10ce034c444406ba1b20b5477088ef010a360c08090d91ca201ac7ca80891e8a091c79682d104ca119435f4089808e1e92042c7290c323b8475e802f21b23944791838700d61dac27c8f950112012c76c80c3010a091c3cd87911e59022615f8f1d075e02241158c9081834f9c05180610181034e2f88153203e0e8a060c4ad017a02ec208850c8147) (ReplayFast.packedGroup 6 0x1149f38dff024e01ec9b7847503920eaa04ecfff000e0f446ff81b306960fa41818fff000e0f446ff81b3069604ec093807b07d23a94041909d09460114003836d05c602e4095904281270fa43fe804510ee4e5a041d197060d01160229190803b007c00e8498808b1fbc23d8c0e800f001c02287ef232211b4041874707fa002c24f825b0712246c1564083808a024c041800723221cac2b88707093e168a022cfff000e020c049872b0ae21c1c04e8045014220c42c740a18e920ed41458b330331011604e800701060284049872b0ae21c1c02282b302a6011400380a10106027415980ff0bb21cac04980071ffe0114159811d07d204a441181110b31047604e800701060284049872b0ae21c1c08e81538b4603fe2df80fe823b01142ec8fff000e024c39583e90ae21c1c93282fb24be31648f781b90b320aac08e8ded1061047650c845b039a111a022c007010615c42ec90b10e0e1cac0498fff008a3f2c04e85a31ab2164c9394045808a066207fce5b056207d204ec00704d2024c04e8153003a0474049809d0e0e1cac07f83e90ffa054c149815d075a175c3548421014233cc3b54153813a0fa407f87fd0bae024c7ff88c5207a32bc3118129104502763a585710946129416d8fff07d2054c48d8015199a02740fa41538ae2001c3a590b10106123491f87471fbe054c7168571000e1d2c85886f501261cac4f7825b0761054e2b8874927be15ac19183291a61001e7ff80070fde03fe0418c0e800f17642b8800707dd012615c83a4800f0fa4003801900920c12003c153000e0fa466481270051001e07f8093000e35640a986451f79054e04980070e5604463838830800f03fc1f483b3000e15c4088400787d2332404180930ae2336c22585dd0a6248e4246811d0e921d1c0cd923f000e0bfc1948e2d03e615aa08ed3bd1ab103fe1f48cc90106024c39585710e0e05748c88051076603fc228848d00522edca1040ff8e8e3f7c07f41118e960b6a07fc1992276002a05bcbb70fe1020e5f8808301420fa42b8826b016e121c98680ff10ee0b64024836481ff02842eb8121250d02de1f4826b1992024c0418d590c7e15c419e810d023902861ea80a1090211d423d80b70e921d1c2788e3321aa002c1cb840e816f02841ea809307d215c46ac833d0cb6332420040a18036024c39585710e0e1764050815b272202dc1df83a90e92090c6bb40a18bb20f5439580a10e921d1c1fc80ff012a3f7c6338e2681ff130c9cb40a18bb20ef4049872b0e0e0f542288d5911a215c443383e90252049c00d8e3d09323b5411f8bb7048a028417f929d0646057c20840938dfa03fc742836906d603fc60785d72502024c014845323cd03fe0a9836906d603fc03c802908e21be41ed8c0e81ff0e4c2b880ff27be04446b040ff86d20dac19d8c0f06d20fa407f433b8ae21fbc2eb8caf0675054e1b483e902a50e4e1b483930736024e1f485710126385c027830487370e4c37e8e8d181d0e4e37c883706d60da41f48571087233cc93281110c46187c66d844b07360e4c0dc8f8b010e0c1466682af079510e61f484cb1f16333421c925e89971d442b88d64894300d43b543b39b060ecc0374499a21600a21eac8210ea24f321e5c91b00fe01f403d83d509b23d2a162ce93250e009453c41a79a7234ec3ad418f8fc614c440d86950ee5046e97485bd1019006e1e5811a802f006c97287cd002d058635a8b08802f005c916401b8ae223846cb85b0802f005c00d921502c104f68e284d4823727c43b38fb5027a085c3788d291876406c162818f02363b820c7c6a114cd046e2e7811b07a504f609e8767042e1bcc08788cf1a522a6c0d384cf027a34a44e38117186904f63b38c3b031e04f410b810f0de246c460e418f8ece3ed409e810f0d02085c37889f1031e1f746148c3f0e5e30da0c7c10f0ece30ec69482170de204f47da86a10d3a063c8e282fa83231ad45f4418f97ca1ad4617413d831e045c09e81a713a1063e09e8767042e1bcc08788cf154504f64f88767042e1bcc08788cf027a063c3b38c3b1509063e09e87671876045c0d389a8827b063c08b81a70b061d9c7da8961041e1a744dc813d0a21063e24c8767042e1bcc08788cf1876406c54885e5031e258c0a4944b1ea5063e2f2856309321d9c10b810f0e163ed40c792b90b420fac3a088630c2e07dc979418f8282063c0c881f7139a0e2c1548f228933133c80d8ae113e2069c26584a10ece30ec80d811712d612644b644cf8ece085c378810f2361132e80d8767042e1bcc08788cf14a112863b382170de6043c467901b14a61bc48d881a7125e2b920d3c3e30ece3ed461d901b034e086c9978bd48933045c1f1810f203625c40d3821b07d624f40c7449786be2d72247c1291521113e11d810f02520b5408b814d04ea16fc624844e847708ec4e3447980a611fa239c76d16b900ae392872d1b4a451c1de869d00561d2410b43d182520f42231ce810d6625643588025133105be0b78efa88b323443a884f088ab175424b4445882a4644200826e886333447fc427187ee500c4228271257110be1df85f4816f0efc05b412b8e0e04aa0cfc1d5033d025e74c8096885b23cc38844258776191a211c3131541101e229852b245619e2022c0450ad1100623d85a887db08bc27e412b8e8e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c14381814a80430894252802101c223dc3bf40e1869a036c112849f041e0be45498e8f0972337206dc2b71ca102d63aa87570e9e05cc0b881a720fa358a010c2f7044a127c05a822526960ebc074835301c2036c01086e7041e056414f91d50d761c0c382815f0b5643e20afc7050e0632745d68b091f12327a0acce591c9a12e466540e98dce1b8c05e828e81b70ebc9a586e70dc603a4839923106a502d672883450042089437186e905720aac15b87b90946127c1a384a51b324c9454981590b62083c11284a50e0a1c1c5a884d509760632024c2af1cb10086010815f044a1b8c37586e90526036c98a4021844a1b9c37186eb004202d405e8323064201241474021844a1d5437587570e0e1c2401080e5052644e468684a5017d00860108067069b394415c8e9e8043089424f87550e0a1d3c383834d070218a431780e90ab20084469434d841e08943aa87050eae1c0c3838e510d5a0ae415b8021094623ec2e984d4863f1b3c18f43258dc61bac3818323064a0e9406493e11ce90be63aa874f1ada4c8a112c22505ef0ae472842258e0a1c0c17b85bb044a3a7a151c7030d9e4f847554225844a1c0c17b8ca506ca0cd438286e30dd216fc1ec82f9069a0a7c15587b909363eac1518d9902b216c43028e2d156e37cc3368e7485471c0c652870507b21c5438482d5148e0a8c3368dc706d3095464e42a39bce0954151434d8e060d3456080c91c890d3638180bb1f560c7e9f08e5c85f30be41a2834d044a0d9437186eb0dd20c7c05f815f26664d647168a4f07590c7e3828703093616fa17cc7050e060bdc87c422585ee0d9438287030dd23a7c2df83d9044a0be49ef83690ce20c7a1b4c34d068a270a18fc7090e0a1c0c16a85bf0dc61bac523831f06460c841d28dc30556379c73a825513d90c7e3aa874f1f5e15fa17cc70307a23942112c70305ee32943828e9f07b21c542df8335044a370c55b8d9f17750bde3828709029a1b3c755836905ee0c7c6f2836b06da16ac1c38e590d6a1abc54e8255053e0ed415b8e0719ca0c6c6f887e12096138c68d82f917950db664b86bd193d0dae3828c930d5e328a1b4c707029a1b3c755854f029a38943538705192e1c2454e814d1cb216ac85083bb13950d963828cbc86c33a546728361041d0a8e3828703175e2c2c1518ca086c31efc25a8e7e868f1d5c664934a867b16740fd433b962e07dc1f98528866f04a4189432d943e1adc61742cd859a27ea009ce050025012e025864b1da10ca67308c8085c30b84836816182c22b52181c72d0bc2108a180c5cf183108268f7820885f7024c88842e988e62a420a3c69d028d0b6606a851903350b5e92a8c02859b1acc5b642ad859a2d02145c7071f9611e432582fa806b00d42a34041806a0102133c0352785098e01a897484bf00d436c425d806a467a0e0c0350381096e01a8d36848b00d48474243806a476a11fc035223108f601a833683f700d470841f5806a15120e8c035173d073601a8aac839300d45dc41c5806a355204dc035013506ce01a90f2833700d45224013806a004a0ccc0350f05057601a912082a700d48674139a7fa2d72099cb2f177904ae133935e824f00b4574412384d6025a08ec26b0245044608b81d081ff03fc17682f11c1d03fe6e582e91b9d03e69c18707108d035e9c1837b0f9502de36f87ea8153025442740a1821e081a04ec7fd012a3062049c0670e6901d608b82348073045c6144035806a22dc3598940806b00d44a0802520d100d648c86b1128100a624b8a90801715c48d88fff0072001c00583d1073d002e2b888890896001c47b80350ae22224005813b024e0fa434880450e0e00a403a8847176e03e4837836080eb002c2ec804500ea38346a987f280eb16bc022807501763f4203ac57107d200d4348812711ee00a403a82d70c0602541a3808280eb0114003807503563f4203ac7270d9e15c41f480350d22049c00388f70052222402285d91ffe01d400580390b3602747d293e501263f4204ec6cf0ae20fa401a8691024e001c47b80290bb238ec44480451ffe01d400580390b363f147d880a90127480c28a87cd106e497413181b706960e449f0825f054e10dc7858ecb1dfa3d7c7938f0d0eed01d60c1806f01ae0712005cfff008a001c2b88cef0e8e1bb47ef800b209e1ecc94985b103361e640fd4039808a001c2b88707003600e43a486f9081a03b4203800a807346447ff85d911a2001c2b887230896049c00d84f307d200d434880450e0e024c3b293530932211c5db942106c2491c22240358ae21c1c03d8dff0272049c0d981ad006a1c8c8c88e27089600a442380b6806b37fc09d81b3024e04e403d8fff008a001c2b88707013a00e43938643006a50b40cc894d06da08f405b403587d2001c6ff81b3035a027401c803500be103403a80c91c8d01d603d8dff0272049c3218727027606cc00385710e0e25341b6823d060100d61968034807302746ff81ad036604e47ff8007248a01ec02283e905ca1b3c050811101fe0474a1680750b7e3d6c77b8edb1e663c447a4852d1ea201640e783110071047605080ff008a047410740ffa4ca02746ff81ad0366049c2ec8045000e0fa4549855701fe411469887fd0f5e128208ec04500f60284088809d026504462a086a281ff03a412e40a1813a) (ReplayFast.packedGroup 6 0x4cdc3fc86e104b215f415140c981ba0a9c029800f0096012438287570e061c1c38480c91ef60e541dd839901d20534070838304760c1c07f80f1177634ac6eb84190372366a07fc00f1a6a357c0dc81711b4503c638287030ca23272074c00f00424cec02b8e3f1bca39c46ba8031061e076c11f8eab0a5e0d8474484b10a2e090a064c0dd054e014c007802100964cec024875705fe038471f8de51c4a0324258836112023aac3d88e8881930374153800f00921d5c02982ff01c2032402540e18e06053452340c9801e38fc6f280c90d9e3aaa06ec053001e012c02487050e060b2435184b11c56374c06480e8819f1c14381870901c22eba029c04905320a7472c814d0e060c7a025c04b0532332a025c049020e33940a687030e0a003c663802119b232744a5870905aa03543ab82c9197e03c44268255060e0bfc98f8f7b19aa0e541cc8517199e32dc18781db02a5012602580490042014c33d867d1d2a3aac0678de505323962067c3110e0a1c1c06484b1096a39fc2448b9709f2437468d40c980620c4417992c480a701240a5404b8092003c33d8e3e8093012c0078049053238aa025c00f0092331c0108e35097219a46e78ac50f260a4c2e180c880933374334802105260124258804b0622014c14c80c9001e4cec2fb8795107619f46f3405380960c4433e8e5c809719a466e8021009212c4381828d05261c24211800f26761a04382805300f2027c16480dd0e7a17dc3fc8795067e033c98282e5005e012a06ec4b10cd203360a6868c813f12c4007933b0e06027c064c68d0b561a2a04fc73d0bee1fe43ca8341268e105c0b583d080f3377c14c8e4c80a700c495492c50f26095449840498e0a1c1c1078049097239ec3d2867d09122e5c0298e9709f234446ef807786224372010ccdd001e38e406484b10042037403c80cd00ee018c3c985c30ef6378473e8653013e03fc3828703193a2ac40338f7b1c3d03fe25886690d15037626080c980ee1a04010800f041e0b0c06e80c91cfa142407f40dd80ee1a04010800f058614942ac80dd01ff003c3ab83070e06053412080db148d03c665f865319a5036e00780ff1a0233d41738cfc813f01dc3408021020501de06d8cdd0042378438287031d3e1a8c334867b0cee03c42928057001e38e47508e01019a0c441f682530fc244d468a809f01ba14145cb85591d0639f427c80770a3e387c0d981cb15e5052e6728107854e332a078c0211bc2003c0788e9f098e19dc33d866919ba38e47348ea11c02015c066830f1b16094c3f0913520d6345404f80dd0a0a2e5c0bc8e831cfa13e4224851f09c207440d982670b663a6c0e58d6f0b5a4802081c00f058503c674f87050e06131c35140e184aa29aa065c00f1c7101e603c8cd3007a32fa03ec1b919e9008603e8053004101f603e814d019501f603e80db898e3a7a03ece510566083c06d807d19c9036e73e820f019312dc66e40218e0a1c1c26087a4801f003c06d8cdc801f003c010820b0eaa03842878b970192142a070c00f0e0a1c1c24480e105723924007820f01c22cdc15c84b51c9903863828707001e122403e820e8193003c01092eb041e0bdc03ece7d096e3a7a03cc0330062376a024c4b709663362007c757001e246c03c807d0092332203ec079001e01f445c8e1280f3003c03e8757123601e425887050e060a7c15b82b90556381c6728e251a36379466483df05da0a5c45783870b55003e17b8e51056e33740078db90192003c72880e100421d543ab817102e603c40e181031a4103c6064800f1ca203840b880211ade1d543ab87070e12040c29e40e19d3e1c0c4e7870500ce1ee41a58124801f03940708e5901e20534083849d01ca0384064870301e239640a68107096232940a58f230542332c01087550e0a1d5c3a787030e120b542279319034e06e40d681771a0a36146b181d501ea4c143c5800f033a40b40cf414b8cda14cc72e41078dce1b8c3bf80bf24460a3c19240f180421d5437186eb0dd207940f381e303c20e9c72a83d30422041a070c70301c21c1474940e181921c0c21a83d100ce3a7a065c7050e063a4a064c02100da032406585310eaa1c0c374849d0a5614cc1c280e105124f8475340e1829a3a7a065c0bb016202f42a687a909164fe2064c0cb0dc61bac0708555019203c41d7883524461eb402f40f181920384065806d0eaa1d3c6cc821512d207c40c983bb00bd0326070855501961c143a787030192366410a8d0704e9032637386e30dd61c0c1d78353106a2024911828f27c21eb40648e7481c303846cc87051471038606580210eaa1b8c37587030dd202e407083bb02ae39641d3806703e613bc1448e5481c3032c03680e10556103407885ab1cd21c144ef40f18296008438387050e0605640f381ed0c0e03242d98ccf1ce236ac6c48dd701e2194462941598e060324736414b80421ba42ee9233020f1c14381810681c3032c0a581e501c1052e065802104c20382083c2890b56041a070ce450e0a1c0c13c40cb80da12c401087570e9e0f24070877f042610fc2048227019503861a48755017603847c78ca881c30f2407040e98d9e3972070c021093a1d5437492d50a620e1410c8e5481970f2420b816b00421d543ab874f0dd21dfc0e58213087e4d7c0f583d301c236f40658ce081c3)) (q (ReplayFast.packedGroup 6 0x39f4747851b04b614040208d14805f00bc0ba4033806e001401980e30dc61ba42d884c90cc500de728874f006600143aa81890c52136a019c00d001e1d3c37187550dce1bac3748ea11c7235bc2d886251d363a3c188852100b2077406a8219069e082c25881c909f241da006c0051ca20ac4006402d8e0a1c0c0198de0801b003401680050e0a1c0c0108de11d3e1314019ce7d0ca63272017c1110f75008672882bd000900360108e51000a00dc0078757005e0f241dd82a505fe0b940c3818102d600cc6dc8e391ade38040068e6908164c2201bc2b1000900be0168703148e00cc0028e510042061c3aa875703860f241dd802d1bc2033c0078e39005e0b9c2058e1e80430084019c02d1ca2001400787570e061c1c38480df03120ac40c1806f1b06006402382bd060e00cc1ce80db06560b72019c00f0eae0c1c3aa87050e9e1c0c1108d2b1a6a3504768865305e228ea016ce51029a00b2017c00f1cd238e420c8db8805b001415e8e9e804300143aa87570e0e1c240b14005801e008466e933b00ae00dc10780cb00921c143818709084600b400282bf058e093434086991c9a3c8c6d3830d038200bc0b590e7009e1e2c574909b00ed00be3848703001e4fdc7268057061a369c0e08e55084600bc03e84191c8a07cc05a89cf0a4625c2017c7090e06108c3838bbb1712262c5d981170e1e417a002c02d0e061c24211800f0042337499d80370196012438287570e9e1c1c700830d00a6105c1da83c908820d0407583eb0ff20d5c89491351076018c002802f00664cac1ba871d0ffe202c1c7918b1b36349c6d7903901ae154c994405381960084024803719ba00b4700830d0e061c24211870700a61ee41c381bb00f2027403e8bbb1712262c04981171f5102763aa87050eae1b943a787070e12366c1598dc100ce26dc693903901ae0b9404e8851265236ba03ec7030e12108c18680570e0e070420c807d01fa15ec61f407d8e061d543a789cf040218bc6464079870e1c0c6da8ddf0ede0acc6b58e95072e019c73284191775014e0658021009200dc66e802d1c020c34007933b00ae05ac1dd90e70f2644a43bd833f013e01f46da8779014e014c03c40a79b6a0b9418681d30366148474b82f31bbe4f041758e1a80fb032c0108049006e3374700830d001e4cec0b590e70f261dec19f87950b8e01f405385191c41029e1dd800f26760c340b590e70f261dec19f809f001e4cec186816b21ce1e4c3bd833f06821c146ce8b2680f3003c99d830d02d6439c3c9877b00f20cfa03ec00f0042337499d80cb009200dc700830d02d6439c3c9877b067e0eec02b81c10ef201f404fc70506cd01f6007802119ba4cec0658049006e3804186816b21ce1e4c3bd833f00f2014e38187090846003c0108cdd2676032c02480371c020c340b590e70f261dec19f83410776083c3828053049a09541619071193d014e381870908461c148c48523193e1a0c04f404f8e061c24211830d21ce1e4c3bd833f06821c14002803116564624593402d801e008466e933b006e032c02487050e061c24027802d082e0ed41e4842901d6029c172807d1be60c3c1a087f922524c14031802f00a501f63828709061a0d043fc9129226a20ec9828063000a00bc03e8d2b1a7a0a1c1c5817f1a41029e007933b00ae0d0c3fc87f5225244d49828063000a00bc029830d00fa351469e838b04be34846a585ad287501f60df81b919da2d9c684405399f206e4697402d83ee003c0108cdd267600dc10780cb0092014c16186810d320314016806315d24b143ca8dfd014e0c4418585c70a86382c6f5852f09f637e2016c02f005a00c403e8d2a818b003c99d80c500f20c34381870908461c1438382fb0d6e221c4488c2f175a327c81286cd046e34b40dd9141165503161798dc680a7014c0248e0080a7013c007802119ba4cec01b80cb061a031419f87f9225244d48738d0b02d6014a062c0cb009e07dc3818cdd006e083c0108705018a09b4186870500ce027c2d5866d175a327c3d18b08818b1c1438482e5050e09ec3818423056609343aa86e30eae1b943a787070dd201e429186b7185e24cc58483bb01f2270408b822080f31c0c382826c809f1c0c3848423001e008466e933b006e083c06580490e0a0afc163824d0d021a64791830d009e05ac873878b0f26426c3bd833f00ef09b4291828105f6409c11b404f8e061c2421187550e0a1d5c3a78707009e069c0178ae90d6e1b4c4e0404f8e0a1c1c384804f027e0a1c0dc82e5024e3412029c3870f71012e4e88117187d00de66e80211d1e12c406580490e0a1c1c25a84b9006e381c6fb8489172e4f4c27384f919f2371c03b8e0a806f12d401b8cf70566392438393d2806f032c2588049001e1c1438182c30d46378433484b509624cb43f0904b1cfa1c14383848909f200dc5cb8d148093012401087050e061c2402980c91d2a0b540a6807906d2003c010804b26760124382870300a6032474a85bf0962037403c883b0f261dec14c8e350eae1c1c38480e1060e0bfc7bd839507760e0c7328d45018a06e46da40c9854e3932029c05301ba0324172824105ca0a9c382870301d2053487c40e9801e38fc6f282e71c49032606e82a700a6003c02580490eae032420b83b51ef60bfc0708e3f1bca3894018830b0462) (q (ReplayFast.packedGroup 6 0x38543b684ff049a0bcc6048207147903160fb8093111e19940338b690bba056c39580c4817f024c447866503ee019c5b485dd02b61cac05f80c591e24fa400740bf8436019c6a18093110e07dc5b486b7111e199430d851911221b342f79025070e166c05f89dd117a283420f831d083a0c3c0ef809b224a165c20285f9235e1db205fc06703ee2da42ee815b0e564fa40498887001e0b7c19940a580ce2e24614832d017e019c5b48093111e199430d88910d9a0e1c20e841f061e077c0628a7f12420b64052840503520642062d3b90d5e2d0a05fcb89186627ac7ea40479a86019c10d821d1ffe07dc3ac83e9037a06c405f86b70d5e031c0628a0113aa0ab44568a2319e2094402340c794660e8450240c58126223c33288870bde019c06240bf8126224436680bf0126223c33288870bde019c05a80c58c362da429b85dd1256003c2f18e15205e140a05fcb892796107205acba10742321a054c461041d029e55189d1163a31748418c3e81473d1c7a085b71e0902863b6835f049a0282002c0052739027e0028108813b00141984091800a047a043c0052709020e0028f9480fb00148f84077800a1d6a039c8a916b9015e298822a80ab0dfc02a8909001d01562eb8477250216cc51c857700aa009c300404f8f9e180c304404984d600d201dc50f0a4a43ea012c02b0242285c0158035049a04a40128302806b00ac0db803506f201cc4798142806b00ac0db85db004a0534094872d0e6a221c88f80351822108a01ac81700be0f8c3968423060635a41668afd0436070c2de819707f621bc87482ef13cd00b600290b108fd00ae02f8a39005600b42be83e1069600d404a82fd09263334041824d04d200ec67880490afa0ca2024c09507c2031c02485371c82480c043844d240e028a024d017111e1994386881d13ae186c00785e503ee0c040058b4a807715f48368b0c806b15f4482814d005a155c107857d1632223c3328c83180a430c29d85dd24ce178c005800f09120d5490883c91e8500b60a6802d006a175411187690076043c50d834b266a0fac0d58de30bba1564315403b829a00b4015857d04922d8a01ac00504461da41f080a91f2a0254a23907f2286443c182402d8afa327a015c57d018e2a5a007c049001e006c5ce400f805a003c02b8af718fa00ac01a8fff009200ec02781f704323672027c049005600d402b804f0ea64e32027c049025e3ffc2ec81c3154a36a201dc765021500d6636804900564ec401d8c7d006a308c62283cf04e100d66328049028e00ae01586b7136a013c3088c7d00760d5c1fb8035046a4a9c2ec810f11a23112027c04f00ae2bdc03b85d918fa26d4024835707ee31943b2803704963fe40878cf3188901de03e8077184501f6027805718fa00d45774077809e015c57b80490eca17544da809118f9013e35b802b98fa01dc0278a2f0056002c01a800f00ae2bc2031c35707ee200a015c04f082e0dbc51783e922160124015804f00c6248c6208a2f07d231f44da841715de0f1c1ab80350292338c2ec8cb9101a1e1c39f81050be64094452882b1ff23fac20d841d021e08fc0fb83091b76020477d406398fa013c20b8a2f07d201dc4da820100c601f42ec809d15ce310c1ab83f7046a200c087824d0d6a2fac04a80c10925027610085e51b3a2bda03ecc7d136a00d456e826515cd018e027841706de28bc1f4910b00560122027ca2f00ee175463e836f00c601f4357804e80fb2fdc0314077809201dc3b2807d08aa1bd49e4407d809201dc3b285d5136a192402b8c7d13c60d5c03e8a1d012300dc8cd407d93c60fdc02487650baa10541258e3304de289203bc9b50c92015c63e807d13c628ac03b835707ee08d495385d9021e2344512407d936a19240248c7d004a00ec1ab83f7006a002c20a8c6504024a9c5f590ef201d00ee02b8af6806b0d5c1fb807d0122266c01a880d1052227446a8fe50836107446c90cb061a179c0fd858901de1a9201ac3f7204a300c7fc8035021e044c0fb803b08360bcc4a989f5132e1ac44d9403b840607f41ab882b104e20b439f8f870cca23547f28feb21964b4c18d81cc806b3fe40898c030076093445383f70e320d5c0248d9d200a279420e85e9046e20ac39f88d5006a159c8d2864d0c7226bc92389b0812308d408b8c2280fb0fdc4918c29135a420c8cd81170ffe40941278f8710523fac46c841b083a0c6c0e9852100f3034412e407793c628744a980751455018e6358c7d17ea0fa42ea820516a5015e0248c6d0d3a451c0244053812233fa027c3e916aa081454e404998f643b4090902a808f2c6444886cd110a3e1c443881707ae3f2458b8db322b60b040ec831701a21484896404185de400201bc3f70ffe40947c3882911b2493420e403388ca083a016c129151500860688152801f1abc63b400d81a2074c0a940058042003c00680050e0a1b9c37187030e0e00b474f806d01f639446a482a50cfe113a016c00d000a1c1437386e30e0600b2007c00d000a1c1437386e30e06003c010802d9d3e16fc33f82a51ca1003e0108033001e36e40f3800501be1c0c3848e9f0846246c02e8705098a14c405f803700da113c11d8e5102ea0ac43dd8667005a1b748b74037801a1b9c3718290801f0034750800f1c7212c46b78059062200140e784c50992) (ReplayFast.packedGroup 6 0x2de3508012816700cc84f409b8d3a004a01cc039152102163368d8b0fd2032a040d0ff0aad01fe03f80a101363b1203fcec9012e3daa00dc01b002500be08b802e80f7038c5704073950a29a455180e314a1013e02789ab1375013e2f5804e80df1764966915f07dd013e2f189a2808b1a5c009403b80261a8434b84aa805b082c00ec04700e5005e0f481e10325002e1058534800f00ec2ab40038026000c22c83cf000623443a883dd22e61a5c00b4003803a01148c893950ae2175c43384272542000c3918fff008a007400d80070b621ecc83e80b3017202b405d800b240e0d4c0378609247e00b414686970585001e213804f0ae2175c43387231ffe011400e85312472001c34b83f90e92002c90393bd005a0a34925832f0da9013e0018723008a1d9495782472229001e03d807f000d005e6e288e1003a1c8c0018016803b00749d884150e46000c2b8804f026e2222027c69d07b900769d8936f082a1c8c00d821f1c661a3c31e84a30e921d4c3b283dd1ae63f9c2218085003a434a001c0810ec2000a003c0b3009d000e001936f0101000e00380028103001c51c4065816e32e2012c6811f46009439092af01ba009407480eb0d023e8c3908081255e246c97584c1215603b4279800b00ca0f943a4828b092903ae2b892ea8103434404040e98d0200947d18721255e11f42418556804b00942408fa312f6000a039c0730189038e2f283f70799038638f889e81bb11ec14140db821e035e023807307dd033e1dc8160819b12c423440cb89620332064c4bd041d031e29f820e816b12d410740a18972083a04dc4b3041d025e25b820e801f0f4c00740938b9e003a039c5cb001d01a62e4800e80cf15e4007405f8e8e003a02ecc590411013e3068c750c1500f609e820e806301cc548402b89123d12001c003142900960018e9280270b14001c04f0d66004c01e802b004a024c4438817204a000c09480c70062017453180a1140d01760098031147200ac01e802500ce04a40d483128063004c018404f8026031c64b404986da324a023c573001d004e01e842d002500f66078121142d00ae009805500562fc4607402b806a004a001c02b000628e2015c02b0126221c8128003002604a43968068806b015450b402b8056000c01a402b8006004c0678a128007004c0638003004a0124022855b0006004c0128045079201b4344400387c20d2c04983b5110e205c001803d049a0cdc17f85fb0596461c1db83eb0fbe00aa01ec093110e4094094802b0eda0c4a015c02b0063031c5b140038056004c00380670252031c018824d000623b446391e3126d000e1da8013000e04a4729800280630ed41f0834b025218b400186ed0df20bfc30c863680570ed40098bf1023a1d12009c0130242013a009c013018e270419b90a1012d004e027812101b6013c19b80c707d200ac0498887204a205c01880d7021e004c04a89f5014207dc10d8047016a21ec5a5401381b600ac04988870bde031c009809b007a3f8c628403d81ba00ac018801301b6035c087803d077601b40c580c717fe05042c2809b00ce017427f843317dd0176015803100262ffc04d80310056024c4478665018e499c30a403d8056004c04d80310126223c33281f7007a024c4478665018e1ac427f861b190100f60638c0901962ff2009c03101b600ac049888f0cca221c2f783bb018e083c244801303ee011c02f8f45227e0b3c46f8c088027036c0158031041e00f406b810f0126223430788850776019c063819500ba032423080130e1a3022064c20f018e03246414013818e11840098b388193031c37d84be80270cdc08c8113009e0b94063845f08c21614489929b0466004a02fc489041e031c5f784611e8900f604988870bde409419b80c706e21db436f858708c22ce2018c02b0126221c812804f066e08740188377021e27d4607403180560eec0498887204a017c0338387009e0b9419b80c70e5a17fc351866905263c8c11b82850fc2165412c8031007a3af47a286350911017e10e816b009e0b9419b80c7096201b40648f0f1d7a043c8be837706b61e3401881a0805700ac02f40dd818e2412015c02b009e04a406382fd041a093417040db809e048404bc0c7185d013e0a680db0126221c027824d204a0cdc3b682cc809f35a43868a390126223432f8e99009e0c9c31886fd012e037451f913904fa19ca06ecafd066d025e51c809706a23a64255404fa23e28e474c8d690126221c2f7833708ba36c46df804f18ae03741dd86cf1eae1af462d40dd88c6269a027ca39036e025c88f845d0f0a003c2428e99009d036e51c8035806a09340948302806b025c01a40d78db60cda024c123009101a616680690845035609a820e819f015401240cb91be2fba064c21d11ad031e24885ab0126221c5208337102e409405086af16d903161c2800e817f0b4c00740a5870e0f0427b409b9a06011e10d805f0136350c10e8a9116ba3ffc61480470126221c2f78817204a019c10d81f7014a1adc35a80bf018e38540508bf316f20cec60040bfa04a195417440a5843a026c0fb821b0169026e0fb821d1ffe086c6a180a501262244366888f0cca221c2f78817204a019c1c3859b0c362da428c80bf018a2a6449a8bb10db6107c20e810f01aa0c3c0ef81c5013617b489285f9080a)))) (q (q (ReplayFast.packedGroup 6 0xc00880ff025201348fa8c9f163a30fc551835700661adc84f8ff3149101360138049009a014e099811e809b009c02480ff07ee41e2024cf3b004e03f2015c027005602dc29b80f9009204c402681690ea61d4457f8129152226e40088c4b02362d72026c0270a6e0124026801101fa4422026c027005604c40958f3b009301240158027026209cc0d081dd0bbe3d4a024c049005614dc26280ee809300ac05b811d0de205a43a8813101d24b5402480570189012601580b7004e14dc07c81690ea203a408e86cf0de20b6c1f5813104e604a43ae80a68057009c29b801101d23c3c2568a670a6606ac7a986270eba184c6474027805603a4078802701fe3d1406e84ad0a6603ac7ab402b836203a414d802781fe06c4001802b004e01343d5402782fe00440138f188057004401381e701fe03c40bf8753036214dc03882bb056a069c2898060804f03c4074810d000604a40138bbf25b601c2013c00301e203a408680ff02fe1d4429b8011258e10940218d8108a61e942858c0e802303fc0748049016e009c05e802b002205fc0f187510316014c05180b1025a1e940289288816301c42928f4c8147012401380bd0022078c029802b016e03fc2ab84891e9a01c67a280b51d79014e154819f0145004607486cf0022009c0d5802b009202dc07f80e901d607ec7b24011804e00440c5816b035600ac05e8049016e03fc0748f451e76441c24482951e460c6405880df02fa3af4038852b00a61e92038c049016e00ac07f8489004e145423585091ea601c476c40df8b3600ac0248ef5029e08bc9e98f1c816303a414d80488023009c0d5802b017602c405e8049016e03fc074812902be060408c86ed043a059c07d829501be3d149c3848907ce020c0e8801081bf009c02480b7005606ac07f81fb1e750176097818a8057012405b80e901b9009e0138049016e00ac10e8fc2805700ac013816b009202dc0748f4d00ba05f415a82a91e463c7477a822f095a166c0a781268057009c02480b701fe03a40bf81930ea63f0c7a6805d01be067c15d82b505520e8c69f931a804f012405b80e902ca000c0c081791f8606a47a68027021a00ac154805d9d7a02d43048f448057063c02480b70146017400c802a814707241d1402b809202dc07f80e5033e017415f8ebd07ea02d40154027809202dc0b281811f863d340bc87530ea2063c07480d30b36009c14a80a301eb06fc0e54027804e12a2051c103255603d4051897081eb3c8c79d8f071eae3bd4955831903ae03d428d815d018e07720b2c049016e03a42564103a09e040a051c1e1035a0674942404981d204a40b4817503ca1d443a981d502ca063c0c5804901ce3f0c0f58a8300aa02540e39039095d01260ba81650316079407484ad01d205d40f281690ea204743788165031647ac0f6818f0362034c0ea80fd01fe3a8c06f8a8325aa480c03984c501463d5c024854f08ce029479d41ed8316063c062800f03c242fc0ce8ea3007905960d880e902ea07940ea81ed040603e496a92eb0a4a479c0b24203a60200f20f6c06d03ca03a40b4875101fe04b460741d5947203fe04d811d0dde07b40f280e901fe1962093c0fd1e7503fe4948a1681ab03fc52d8126815f3e8c06a40a5814a075456d4023a3ea323a00fc5df0bd6323a00cc0b1015e009c011801f003212a47e88045051a1b5442c40fb804e1754101815101f5080e01385d502be058c02280fb82be209410140f981f203ea101d2390c49021e2ec82db0a621bfc2d3808683fb3da407e8f5d03f706cc01981ba83e712ec028815902c2321431e807d270507c629880738bb2000c25787c31cad006e00d8072814b006c052405d80360172099c01b026504ae00d812a831f006c62c4013831e004a060c01b018107b69e48012815702ac00941eb80364572035c01b00d507a600d827683cf10bc00941e5a57e004a069c01b01a5030e00d80c28203006c08040898112004a0f1c55f0025077e343801282ab006c0aa41dd8036115a0edc01b08dd04c6098801283b3006c3d041d580360f020e8c01b1f5d072e00d942a8393006c8f441c5a822004a0e1c4150025070600d8e66837b4efc00941bb8036277a0dbc01b12cd06ce00d843c8363451c00941a980364d4a0d3d2df0025068600d8eac833f006c96e419d80364b620cad2af0025064e8c2801283234b04009418b803647ba0c4d1530025061e7dd8012830338f4009417f9a9a004a0bccc3b002503b6076801282ef13d4009417589ca004a0b4cfb50025058e1fc801282c31cec009415f8eca004a0adc7390025056639b801282af1c8c00941518e42004a0a6c01b1729052e00d8b88828f006c5be414380362eb209ec01b06a504de00d898a826b006c5344127803629b2091c01b1769048600d8bb2823f006c564411d845a004a08cc2170025044e00d8a0a8223006c5d2410b80362b32084c01b1779041e9bb8c5c820b0f3c00940e58036039402e4103803620f207fc01b1496477207ec01b081903ee00986870036004c26f918f00da1a8437784d31d464b5422580bd016208e41a993c92406054412b816881f301b447240f19b4a004a077c0130d421a1c86c822d1f6a122c37892d50ea20312075c0490066153a074d0d9002500b6001835d005903762ec8003238a39ba065c3bd0025) (q (ReplayFast.packedGroup 6 0x70c607400ba21200c2003c061000e00546c1807d00061d4403880dd0a1e003421d8043272a4a4c00c9272800f018401e800d000e002c001804d00de1d240af80530416007c1b1801d06ba021a00ec15f000600740278f70803f00843a8874900e2057c02980031b76135c9ca82db010e011c03f801f020d002e003804d007a0034001806100de0084038815f084e002c9ad802d0fc606ac0208e81288607740ed85df1d9a02847b8404189ae3dd402780c31ecd002e3a8815f0015001e001875102be001a01ec00300e2057c01e8557084e02ba010c07102be000c002806100d601b401e400d80e22cc2004c0a922c50006000804d0805000600086bd02522a72000c0090002016c010800c800300041ab80091fca104c047403f8d6a051a010c6b700030004004c6bd0245000635e86690012018404d80011ff2008408789cb01c6466c7dc81c50a9d00061ab87ff1fde202c0008fe48043272c62d919b0006153a000c7150d921b1c000805b0cde09fc01088d50cda0fdc1ab882b113e107420d88d903a60ce411e82631f9e20cc35c82f305ea0dc440287ff0c1e16442ce80f7039a47f43b8900b03ea097406485650ade033401f824480430fdc406873f204a20ac848400980020d5c0108fe500122d8a010c3f706ae1b1c36487150cde010440c88171fde1cfc41488d5083a0fc401040418e2a1b24363800100b619bc04a804116c502561ab837100c61e7c8c487d70ffe074c19c911b0b2203dc2ce81cd040209742da856522c22d040018b4a80430fdc1ab88190d56205c7f78743114a20a47fc80f311b2107419e841a8013203439f9025102e20ac16b40018d7a048c1ab86c90e2a0fdc00680590002002404c92d10f3e1cfc12c882b0dc2045420d400d8d7a025462d815707ee0d5c36386c90e2a00347f288d50cde050404b85dd004220a443e85610b61008620e8021083502561ab86bd0d8e1b2438a8094812f36740108da0812b01841fb89cb127e00346714021839e0082006c7870e7e22944158763083a003420d408f8c660d5c1fb8715071a204432f867281170d5c44e889f114a409439f86cd06e64a7c46a408180c202042368003000a12bc26181c5031502062368003000a008c2578fa3103606f40c5401182f6004203ec2a5002101ee15e801080e30584008405782b60042029c1590021014615c8010806b0acc008402f85620042011c185002100160228004802f420c6254005802204140a8816302be06a40c5818f002e1d44011859f000a0fbc0558575011e0144903400582a2058c0af80230372062c0d4859f0252063c00b87530e921b54002802e8047004400b812902a2058c0af818f0ea6008c0dc901905c63314182402f8022054403e867f213a0a7c183402382a2058c0af81a9009a02240c7818b002e040c029802f0046022c54187530ea2071c047858b006a014614692ee806b05440b1815f031e062c00b804d02060224029802f0046022c54187510ea6071c04781a90b1600440a886d505c619fc14f85fc800b05440b1804d0e920012011c01112f605440b1815f056209a44b9848903fa0d8c09c802316460fec067402f82be063c3a987510e92054404a8e412406113401780c1038e124c69881e10b824e7c04f402f8252057c0d4874900a200d4017942080a705440b1815f0352062c0c780170ea61d443a4806b03d6039c02a80951506071c0949019207200d41719420805f1d240a8802f027d00d6008815105564274698802fa73e01f200bc0110196005c01a813b005d00d60a8816302be005c030800303161d4c3a880571c460154253402f82a2058c0af801700c2000c0c58749012200d400bc04d005e0184038849f002e267c61f814b00f6307200bc02f00c2013424f812900e207dc029801713a225c4a0189a8802f020400b82650035020658e8c5d2106006a029c15102c6057c0178061009a022424f8071020607dc02980811df205340a489e5021502260af87530ea203d2040c061026d01c60a8816302be018402681f7185204a40888a9115fe26e4647919b142234b2030c105002100be008815102c6057c017810500d500be008815102c6057c082818f03a201b4017806080db057c6c18183020100be008804d02a2058c0af8105020604a43a987510e9207dc017806d1ee63b1c04b8f69089607cc0e5816f1dc901b60088105025201b2017c02f00db258c09b895913a225c41798062805f01b4760802f036501b6008815102c6057c3a987510e92028405a8f6f089607cc0e581ee805f00bc06a8ec080c33adc79a80a11e6d015e04483ef01b206bc055404d81960042019c0110c92032c83c402b8ea232aa013c03322c5005e57580750035004601580f101fa009c7a9802b00223c3c00b80f10262077c79d81db03ba06dc2f282010211009e01580b7023a1bc40b487510262077c0138f4d01d2149c96a822a802f00ac07881df002201b471780271e9a00ac09885a5015a02e407880b7002203a403680170472511c09e402b81d200ac0bf875103c6009c7a68fa30a4a2404040404982be18a2015c02b004e3d3402483ff009a03fc79d83f72051013607f90788093009c7a680e9009100ae0138f4d01d200ac024c181260100ae08f80271e9a0ffc0998f3a804f009c015818100920774013802b03be) (ReplayFast.packedGroup 5 0x465518a9b150a00040a480e116b5003e006800f03ee0014551813515361c6400091b914b1003e548800f040204d2007c16b001a001c087800f1b06068c0cb8135102a2962007ca91001a001c1c3816b1546006c38c89cd0bba178c0498067001e03f492283c4801b01345284007800e04a418a4007801a001c026811e801b00440068007009a2bac66b8ab48023001c026800315c100360068011040245fc003804d156900460c88007009a2bfa006c007009a2c72003c003000e052c1ab909f08ba05540c381c0800f000c003800d002208d46148191183900460018007187d00360018ff90ffe202c0a493b711aa2d22005cff9204a20a43ff880b1f0e235412788d91fd60fdc0a285210636106c03c841c800f3fe4403866119ce363c005800702be01a401b8c5c80173fe43ff8f87100e19943308ce721521584405816b070e055c0c881630ea2002c00685dd275e323a006c157011a003a005c15711aa23640a082d0800f005c03a8c5c8007013400680610016000c00380050c22062c3e1400d800e0034011910c801b002c308800703160014039400780220034003817703e10036008800b01fa003405b801e801b00342ec80070016000c0ed85df00be006406b400d8022002c07e8003003a05ac037800d22120054a21400d80220154006401d81fa00747b0401f803e442200ac5d9000e134426691cb02c5004e09480208023001c008816302a20372008c0030016184407e8013002200b413980152211006603b81b5017d0046009802d00f6002c00181db0bbe18441398f1500223b9c74e80570bb204a47668173036e06343f680bb01210046001801100f63bfc76681710039004e02b85d90016184407e800305b61bdc37f804700f609cc00981db0bbe3b347b680b5013a3dc2009c09d2211002e00581dd0ba200940098018804b002c0ee85d1000e0094014401d80c206da005c01d001600a600280dc801700a400585d1002500a600c800b8006002c625401d8006002c0e18055003a00a400c8bec8053176400380258006020416d86f10aea00ec0b1401d81fa0092005c0fd00160074012c4c7003d007600580fd003a007a010c5250121007e00385d902c61bc416d80251ec5007600180570bb2005416d86f70dfe027200ac00325d5004e024800700064bac4a780128017002c00a80050ba2001c0f88624802b002c00280150102037200ac5d9000a0c2402e807280170064247801901fa0dbc00a800b191e17ac7b0400b803202fc06b8197021e002a00cc007252d005600182730bba0dbc64787170ec6227481280db005100360e180a50d6a06ea003c00700aa))) (q (ReplayFast.packedGroup 4 0x21541ab800700c2000461f804b213d00060009408800f00340268061062a001c4b8400f816e0012006c09b000b018400680051115003600289d10252258c007800d009a25c44bd826b06ae0fdc4e3822913960d6426e83351aba09f49fa93ab1185003e0028136801b00147404007826e0f0c09281a512f10016094804d0006001c0028117187e000c0028007022e052c0068ae106ae022c7f58719201a00042908c35001e2354516838d02da051460e831b00c6064424f822f00720664063900e801f000c0038005022e052c0458feb201a14841ab891d101a1cfc812881710560dc420e841b03f207fc188815324aa2d12006c003000a001c08b81b2800b001402680d4800b00341c380fd02d600440068387000a50ec77c8149150900160088005001e05ac0068387000e043c0c880ed0206034c0448b23005e01f47b18f651e3e02147924011801e00440768191001a001c24f8aa302d6043c1c387510ea6072c015801302da07a477c800103b23c0a009c0fd1e250046006801115220e1c00d4011801a0e1c003810f02d6057c2ea8011085636ea008c16b001e00bc0ca86ef0312057c2ea92e106fa303a007c00d070e003c0af8191002a005c0a48aa3002201940a885dd0bd6351c02f8012802f003c0c88a84802b003c0c8800d000a) (q (ReplayFast.packedGroup 3 0x46243eb8ffd00c61abc3cf81d30a420c440688059033617143654009801200045e34009862a09541268005000e0fdc03080fd0026002446684928027000418a88b112aa27dc08b8075205a002a003c061062a000464a8b13000e2722001c00318690026004808280173f1c005400580020014022812080230114002400980e20012003c11706ae02ca000c005001a0134038807b1086000458486b50d6e2b6404189e88003001c03d8843006a014405b8071001a0c54004800102861adc041811280030d5c0008c9f0d6e009c0018493143d0026001831506ae001c05b800d002230bc0048c04802300fc0018315016e) (ReplayFast.packedGroup 1 0x78129001a00440008003009a018418a80050002001c004892d137a2c1408b80750862002a004c033000e0c5400280010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38134 : (runProg 6 (evenMask 217) (s38134,get4 s38134 0) p38134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s38134 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z777,Z5237,Z777,Z777⟩,⟨Z1577,(R Z5737 u127 127),Z1577,Z1577⟩,⟨Z2434,(R (R Z6434 u44 44) u108 108),Z2434,Z2434⟩⟩,⟨⟨Z247,Z3840,Z247,Z247⟩,⟨(R Z938 u20 20),Z5382,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1755,(R Z5839 u117 117),Z1755,Z1755⟩,⟨Z2666,Z6656,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z422 65),(R Z4455 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1125 u118 118),Z5492,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1937,Z6058,Z1937,Z1937⟩,⟨(R u121 Z2964 121),(R (R Z7288 u44 44) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z580,Z4830,Z580,Z580⟩,⟨Z1338,Z5608,Z1338,Z1338⟩,⟨(R u121 Z2128 121),Z6248,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3610,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u78 Z799 78),Z5275,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1633,Z5761,Z1633,Z1633⟩,⟨Z2495,(R (R Z6480 u44 44) u108 108),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z313 7),Z3884,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z1002 84),(R (R Z5415 u56 56) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 Z1803 99),(R Z5862 u127 127),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u84 Z2712 84),(R (R Z6698 u44 44) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z469,(R Z4585 u127 127),Z469,Z469⟩,⟨(R u71 Z1161 71),(R Z5510 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z6102,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R (R Z7562 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4868,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1386,Z5632,Z1386,Z1386⟩,⟨(R Z2212 u44 44),Z6304,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1656,Z5789,Z1656,Z1656⟩,⟨(R u121 Z2542 121),Z6528,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z334,Z4264,Z334,Z334⟩,⟨(R u84 Z1018 84),Z5435,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 Z1845 99),Z5976,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2838,(R (R Z6852 u44 44) u108 108),Z2838,Z2838⟩⟩,⟨⟨Z493,(R (R (R Z4711 u56 56) u117 117) u120 120),Z493,Z493⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5545 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2052,Z6138,Z2052,Z2052⟩,⟨(R Z3120 u108 108),(R Z7742 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4891 u56 56) u120 120),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u84 Z1431 84),Z5653,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2339,Z6342,Z2339,Z2339⟩,Z3441⟩⟩,⟨⟨⟨Z163,Z3759,Z163,Z163⟩,⟨Z895,Z5345,Z895,Z895⟩,⟨Z1723,Z5817,Z1723,Z1723⟩,⟨(R Z2608 u118 118),Z6572,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4371 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5470 u56 56) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1893,Z6018,Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z540 u67 67),(R Z4795 u117 117),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u57 Z1254 57),(R (R Z5573 u93 93) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,Z6192,Z2083,Z2083⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7791 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z5209,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1541 126),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2403,(R (R Z6386 u44 44) u108 108),Z2403,Z2403⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z782 u14 14),(R Z5243 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1585,(R Z5742 u127 127),Z1585,Z1585⟩,⟨(R Z2450 u127 127),Z6444,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R Z272 u14 14),Z3860,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z943,Z5390,Z943,Z943⟩,⟨Z1759,(R (R Z5844 u56 56) u120 120),Z1759,Z1759⟩,⟨Z2680,Z6666,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z430 65),(R Z4467 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,(R (R Z5496 u56 56) u120 120),Z1129,Z1129⟩,⟨Z1963,Z6066,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7360 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z589,(R Z4834 u117 117),Z589,Z589⟩,⟨Z1355,(R (R Z5614 u56 56) u120 120),Z1355,Z1355⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6258,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3341⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3615,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z804,Z5283,Z804,Z804⟩,⟨Z1638,(R (R Z5771 u56 56) u120 120),Z1638,Z1638⟩,⟨(R Z2503 u108 108),Z6492,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4197 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1006 84),(R Z5421 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5868 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u54 Z2726 54),Z6708,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z476,(R Z4645 u127 127),Z476,Z476⟩,⟨(R u71 Z1169 71),(R Z5514 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),Z6112,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3059 121),(R (R Z7628 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4873 u56 56) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1391,Z5638,Z1391,Z1391⟩,⟨(R u99 Z2230 99),(R Z6312 u28 28),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),Z5796,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6538 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4301 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1022 84),(R (R Z5440 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u99 Z1851 99),Z5988,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2843,Z6875,Z2843,Z2843⟩⟩,⟨⟨Z503,(R (R Z4720 u117 117) u127 127),Z503,Z503⟩,⟨(R u84 Z1213 84),(R (R Z5550 u93 93) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2057,(R (R Z6154 u44 44) u108 108),Z2057,Z2057⟩,⟨(R u126 Z3195 126),(R Z7746 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4897 u127 127),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u84 Z1437 84),(R (R Z5669 u56 56) u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2377 126),Z6352,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3447⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3776,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z902 84),(R (R Z5349 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1733,(R Z5822 u127 127),Z1733,Z1733⟩,⟨Z2613,(R (R Z6586 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z370 71),(R Z4389 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1079,Z5476,Z1079,Z1079⟩,⟨Z1898,Z6028,Z1898,Z1898⟩,⟨(R u121 Z2952 121),(R (R Z7168 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z545 u67 67),Z4800,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u121 Z1276 121),(R (R Z5577 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),Z6212,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3306 126),(R (R Z7808 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5219 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5716 u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2411,Z6400,Z2411,Z2411⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3577,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u78 Z788 78),Z5260,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5748 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2454,Z6452,Z2454,Z2454⟩⟩,⟨⟨(R u78 Z291 78),Z3864,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z950 84),(R (R Z5400 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1763,(R Z5852 u127 127),Z1763,Z1763⟩,⟨Z2695,(R (R Z6676 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨Z443,Z4524,Z443,Z443⟩,⟨(R u7 Z1139 7),(R (R Z5500 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u118 118),Z6082,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3021 57),(R Z7451 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4847,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1365 u28 28),Z5620,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2183 u108 108),Z6276,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z817 1),(R (R Z5295 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1642,Z5777,Z1642,Z1642⟩,⟨Z2507,Z6504,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z322 71),Z4233,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1010 84),(R Z5425 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1818,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1818,Z1818⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6760 u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z480,(R (R Z4683 u56 56) u120 120),Z480,Z480⟩,⟨(R u71 Z1175 71),(R Z5519 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6120,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z7693 u28 28) u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4878,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u84 Z1422 84),(R Z5642 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2238 u108 108),Z6320,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z873,(R (R Z5324 u56 56) u120 120),Z873,Z873⟩,⟨(R u65 Z1695 65),(R (R Z5804 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u54 Z2573 54),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z342 7),Z4319,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1032,(R Z5453 u127 127),Z1032,Z1032⟩,⟨Z1863,Z5996,Z1863,Z1863⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6897 u44 44) u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z519,Z4775,Z519,Z519⟩,⟨(R u84 Z1225 84),(R Z5559 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2069,Z6164,Z2069,Z2069⟩,⟨(R u126 Z3202 126),(R Z7761 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4902 u56 56) u120 120) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1443,(R (R Z5684 u56 56) u120 120),Z1443,Z1443⟩,⟨(R u126 Z2386 126),Z6360,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3800,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z906 84),(R (R Z5360 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1743,(R Z5828 u117 117),Z1743,Z1743⟩,⟨(R Z2634 u35 35),Z6594,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4407 u93 93) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1088,Z5482,Z1088,Z1088⟩,⟨(R Z1920 u117 117),Z6040,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2956 121),(R (R Z7223 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,(R (R Z4810 u56 56) u120 120),Z551,Z551⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2112 121),(R (R Z6220 u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3320,(R (R Z7843 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z749 71),(R Z5224 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1556,(R (R Z5722 u56 56) u120 120),Z1556,Z1556⟩,⟨Z2418,(R Z6412 u28 28),Z2418,Z2418⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z795 78),Z5266,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1614,Z5754,Z1614,Z1614⟩,⟨(R (R Z2478 u46 46) u64 64),Z6472,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),Z3880,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z998 84),(R Z5407 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u99 Z1794 99),(R Z5858 u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u84 Z2702 84),Z6688,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z460,(R (R Z4543 u56 56) u120 120),Z460,Z460⟩,⟨(R u7 Z1146 7),(R (R Z5505 u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z6092,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),(R (R Z7508 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z615,(R (R Z4856 u56 56) u120 120),Z615,Z615⟩,⟨Z1375,Z5625,Z1375,Z1375⟩,⟨(R Z2188 u108 108),Z6292,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),(R (R Z5300 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1652,(R Z5784 u117 117),Z1652,Z1652⟩,⟨(R u57 Z2521 57),(R (R Z6518 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4244 u56 56) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1014 84),(R (R Z5430 u93 93) u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1837,Z5964,Z1837,Z1837⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6840 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4697 u56 56) u120 120),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1196,(R Z5536 u93 93),Z1196,Z1196⟩,⟨Z2031,(R Z6130 u28 28),Z2031,Z2031⟩,⟨Z3106,(R (R Z7729 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4886 u56 56) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1427,(R (R Z5649 u117 117) u127 127),Z1427,Z1427⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6334 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3754,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),(R (R (R Z5337 u56 56) u93 93) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5810 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2589,(R Z6562 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z362 71),(R Z4356 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1047,(R (R Z5461 u56 56) u120 120),Z1047,Z1047⟩,⟨Z1879,Z6010,Z1879,Z1879⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z526,(R (R Z4781 u56 56) u120 120),Z526,Z526⟩,⟨(R u57 Z1242 57),(R (R Z5565 u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2079 u120 120),Z6180,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3209 126),(R Z7766 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5205 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5696,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6368,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z910,(R Z5369 u117 117),Z910,Z910⟩,⟨Z1750,(R (R Z5834 u117 117) u127 127),Z1750,Z1750⟩,⟨(R u99 Z2647 99),Z6608,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4416 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1105,Z5486,Z1105,Z1105⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨(R u121 Z2960 121),(R (R Z7261 u44 44) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z574,(R (R (R Z4823 u56 56) u93 93) u120 120),Z574,Z574⟩,⟨Z1317,Z5601,Z1317,Z1317⟩,⟨(R u121 Z2121 121),Z6232,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3325⟩,⟨⟨Z764,(R (R Z5231 u93 93) u117 117),Z764,Z764⟩,⟨Z1564,(R (R Z5729 u56 56) u120 120),Z1564,Z1564⟩,⟨Z2427,Z6426,Z2427,Z2427⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z778,Z5238,Z778,Z778⟩,⟨Z1578,(R Z5739 u117 117),Z1578,Z1578⟩,⟨Z2438,(R (R Z6436 u44 44) u108 108),Z2438,Z2438⟩⟩,⟨⟨(R Z268 u14 14),Z3854,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z940 u20 20),Z5383,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1756,(R (R Z5840 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2668,(R (R Z6658 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z424 65),(R Z4456 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1126 u118 118),(R Z5493 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1951,Z6060,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7289 u44 44) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z583,Z4831,Z583,Z583⟩,⟨Z1339,Z5610,Z1339,Z1339⟩,⟨Z2136,Z6252,Z2136,Z2136⟩,Z3334⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u78 Z800 78),(R Z5276 u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1634,(R (R Z5765 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2500,Z6484,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z314 7),Z3885,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1003 84),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u99 Z1805 99),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2713 u120 120),(R (R Z6700 u44 44) u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z470,Z4621,Z470,Z470⟩,⟨(R u71 Z1163 71),(R Z5511 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),Z6104,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3047 121),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z625,Z4869,Z625,Z625⟩,⟨Z1388,Z5633,Z1388,Z1388⟩,⟨(R (R Z2213 u35 35) u44 44),Z6306,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R Z5308 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1657,Z5790,Z1657,Z1657⟩,⟨(R u121 Z2547 121),Z6532,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4289,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1019 84),Z5436,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1847 99),Z5980,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2839,(R (R Z6859 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z497,(R (R (R Z4712 u56 56) u117 117) u120 120),Z497,Z497⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5547 u93 93) u117 117),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2053 u56 56),Z6148,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3121 u108 108),(R Z7743 u28 28),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u78 Z701 78),Z4892,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1433,(R (R Z5660 u56 56) u120 120),Z1433,Z1433⟩,⟨Z2342,Z6344,Z2342,Z2342⟩,Z3443⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3760,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z897,Z5346,Z897,Z897⟩,⟨Z1724,(R Z5819 u117 117),Z1724,Z1724⟩,⟨Z2610,Z6580,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z367 71),(R Z4372 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5471,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1894,Z6020,Z1894,Z1894⟩,⟨(R u121 Z2949 121),(R (R Z7141 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z541 u67 67),(R (R Z4796 u56 56) u120 120),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u121 Z1265 121),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),(R Z6194 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7792 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z5214,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5710,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2404,Z6392,Z2404,Z2404⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3572,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z783,(R (R Z5244 u56 56) u120 120),Z783,Z783⟩,⟨(R Z1600 u93 93),(R Z5743 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2451 u127 127),Z6446,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u78 Z287 78),Z3861,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z945 84),(R (R Z5394 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1760,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1760,Z1760⟩,⟨(R (R Z2689 u20 20) u56 56),Z6668,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4501 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),Z5497,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u118 118),Z6068,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3018,Z7391,Z3018,Z3018⟩⟩,⟨⟨Z593,(R (R Z4835 u56 56) u120 120),Z593,Z593⟩,⟨Z1358,(R Z5616 u127 127),Z1358,Z1358⟩,⟨(R (R Z2160 u44 44) u58 58),Z6260,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z809,Z5285,Z809,Z809⟩,⟨Z1639,(R Z5773 u127 127),Z1639,Z1639⟩,⟨Z2504,(R Z6494 u28 28),Z2504,Z2504⟩⟩,⟨⟨(R u71 Z318 71),Z4212,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1007 84),(R Z5422 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u54 Z2729 54),Z6710,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4648 u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u71 Z1171 71),(R Z5515 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6114,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z3060 121),(R (R Z7639 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4875 u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1392,(R Z5639 u117 117),Z1392,Z1392⟩,⟨(R u99 Z2232 99),Z6314,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,(R Z5313 u93 93),Z859,Z859⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5799 u56 56) u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2564,(R Z6548 u28 28),Z2564,Z2564⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4303 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1023,Z5441,Z1023,Z1023⟩,⟨(R u99 Z1854 99),(R Z5990 u28 28),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2848 u56 56),Z6877,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z514,(R (R Z4721 u56 56) u120 120),Z514,Z514⟩,⟨(R u84 Z1219 84),(R Z5553 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2058,Z6158,Z2058,Z2058⟩,⟨(R u126 Z3198 126),(R Z7757 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z705,(R (R (R Z4898 u56 56) u117 117) u120 120),Z705,Z705⟩,⟨(R u84 Z1438 84),Z5670,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2380 126),Z6354,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3449⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3789,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z903 84),Z5350,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1739,(R Z5824 u117 117),Z1739,Z1739⟩,⟨Z2614,(R (R Z6588 u44 44) u108 108),Z2614,Z2614⟩⟩,⟨⟨Z386,(R Z4392 u93 93),Z386,Z386⟩,⟨(R u54 Z1080 54),(R (R Z5478 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1899,Z6032,Z1899,Z1899⟩,⟨(R u121 Z2953 121),Z7193,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z546,Z4804,Z546,Z546⟩,⟨(R u121 Z1277 121),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2097 57),Z6214,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7809,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z745 71),(R Z5221 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,Z5717,Z1553,Z1553⟩,⟨Z2413,Z6402,Z2413,Z2413⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z790,Z5262,Z790,Z790⟩,⟨(R Z1604 u127 127),(R (R Z5750 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2463,(R Z6454 u28 28),Z2463,Z2463⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨(R u84 Z952 84),(R Z5402 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1764,(R (R Z5854 u56 56) u120 120),Z1764,Z1764⟩,⟨(R u84 Z2696 84),Z6680,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z450,Z4529,Z450,Z450⟩,⟨(R u7 Z1141 7),(R Z5502 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u118 118),Z6084,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3022 57),(R (R Z7457 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4848 u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1370,(R Z5621 u117 117),Z1370,Z1370⟩,⟨(R Z2185 u108 108),(R (R Z6280 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z821 1),(R Z5297 u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1646,(R Z5778 u127 127),Z1646,Z1646⟩,⟨(R u57 Z2509 57),Z6512,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4236,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1011 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1830,Z5956,Z1830,Z1830⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6784,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z481,(R (R Z4684 u56 56) u120 120),Z481,Z481⟩,⟨Z1177,(R (R Z5520 u93 93) u127 127),Z1177,Z1177⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6124,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7695 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4879 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1423,(R (R Z5644 u56 56) u120 120),Z1423,Z1423⟩,⟨Z2295,Z6328,Z2295,Z2295⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z881,(R Z5326 u127 127),Z881,Z881⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5805,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2576,(R (R (R Z6556 u28 28) u44 44) u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z343 7),Z4328,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1038,Z5456,Z1038,Z1038⟩,⟨(R Z1870 u108 108),Z5998,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6955 u44 44) u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z522,Z4776,Z522,Z522⟩,⟨(R Z1232 u120 120),(R Z5560 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2071,Z6168,Z2071,Z2071⟩,⟨(R u126 Z3203 126),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z714 7),Z5197,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1458,(R (R Z5690 u56 56) u120 120),Z1458,Z1458⟩,⟨(R u126 Z2388 126),(R Z6362 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3821,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z907,Z5361,Z907,Z907⟩,⟨Z1744,(R (R Z5829 u56 56) u120 120),Z1744,Z1744⟩,⟨(R Z2637 u35 35),Z6596,(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4408 u93 93) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u54 Z1089 54),Z5483,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1921 u117 117),Z6044,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2957 121),(R (R Z7244 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,(R Z4812 u127 127),Z557,Z557⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z6224,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,(R (R Z7844 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z751 71),(R Z5225 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1557,Z5725,Z1557,Z1557⟩,⟨Z2420,Z6414,Z2420,Z2420⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u78 Z796 78),(R Z5267 u127 127),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5757 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6474,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z999 84),(R (R Z5409 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 Z1796 99),(R (R Z5859 u117 117) u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2706,(R (R Z6690 u44 44) u108 108),Z2706,Z2706⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4544 u56 56) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u7 Z1148 7),(R (R Z5506 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z6094,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),(R (R Z7518 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z618,Z4860,Z618,Z618⟩,⟨Z1379,(R Z5628 u117 117),Z1379,Z1379⟩,⟨Z2189,Z6294,Z2189,Z2189⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z5301,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1653,(R (R Z5785 u117 117) u127 127),Z1653,Z1653⟩,⟨(R u57 Z2524 57),(R (R Z6520 u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4248,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1015 84),Z5432,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z5968,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2825,(R Z6843 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4699 u56 56) u120 120),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1203 u20 20),(R (R Z5538 u93 93) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2041,(R Z6132 u28 28),Z2041,Z2041⟩,⟨Z3115,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u78 Z691 78),(R Z4888 u127 127),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u84 Z1428 84),(R (R Z5650 u56 56) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6336 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3755,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z5339 u93 93) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1704 65),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R Z6564 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4359 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1049,(R Z5463 u127 127),Z1049,Z1049⟩,⟨Z1883,Z6012,Z1883,Z1883⟩,⟨(R u57 Z2940 57),(R Z6999 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z529,Z4782,Z529,Z529⟩,⟨(R u57 Z1244 57),(R (R Z5568 u93 93) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2080 u120 120),Z6184,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7768 u28 28),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z5206,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5699 u56 56) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6370,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3493⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z915,(R (R Z5370 u56 56) u120 120),Z915,Z915⟩,⟨Z1752,(R (R Z5835 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u99 Z2649 99),Z6610,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4420 u93 93) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1108,(R Z5487 u127 127),Z1108,Z1108⟩,⟨(R u54 Z1927 54),Z6052,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2961 121),(R (R Z7283 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z575,(R (R Z4825 u93 93) u127 127),Z575,Z575⟩,⟨Z1328,Z5602,Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z6236,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3326⟩,⟨⟨Z765,(R (R (R Z5232 u56 56) u93 93) u120 120),Z765,Z765⟩,⟨Z1566,(R Z5731 u127 127),Z1566,Z1566⟩,⟨Z2428,Z6428,Z2428,Z2428⟩,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z779 u14 14),Z5240,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1579,(R (R Z5740 u56 56) u120 120),Z1579,Z1579⟩,⟨Z2440,Z6440,Z2440,Z2440⟩⟩,⟨⟨(R Z269 u14 14),Z3858,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z941 u20 20),(R (R Z5387 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1757,Z5841,Z1757,Z1757⟩,⟨Z2669,(R (R Z6660 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4457 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1127 u118 118),Z5494,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1954,(R Z6062 u28 28),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7354 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z584,Z4832,Z584,Z584⟩,⟨Z1340,Z5611,Z1340,Z1340⟩,⟨Z2145,(R Z6254 u28 28),Z2145,Z2145⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z802,Z5277,Z802,Z802⟩,⟨Z1635,(R Z5767 u127 127),Z1635,Z1635⟩,⟨(R Z2501 u108 108),Z6486,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z315 7),Z3886,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1004 84),(R Z5418 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u99 Z1808 99),(R (R Z5866 u56 56) u120 120),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u54 Z2722 54),Z6704,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4633 u117 117),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u71 Z1165 71),(R Z5512 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6108,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z3048 121),(R (R Z7601 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4870,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1389,(R (R Z5635 u56 56) u120 120),Z1389,Z1389⟩,⟨(R (R Z2214 u35 35) u44 44),Z6308,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),(R (R Z5309 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1658,(R (R Z5793 u56 56) u120 120),Z1658,Z1658⟩,⟨(R u121 Z2548 121),(R Z6534 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4291,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1020 84),Z5437,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u99 Z1848 99),Z5984,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2840,Z6860,Z2840,Z2840⟩⟩,⟨⟨Z499,(R Z4716 u117 117),Z499,Z499⟩,⟨(R u84 Z1209 84),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2054 u56 56),Z6150,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3123 u108 108),(R (R (R Z7744 u28 28) u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4893 u127 127),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u84 Z1434 84),Z5661,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2344,Z6348,Z2344,Z2344⟩,Z3445⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3762,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z899,Z5347,Z899,Z899⟩,⟨Z1726,(R (R Z5820 u56 56) u120 120),Z1726,Z1726⟩,⟨(R Z2611 u118 118),Z6582,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4377 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1076,(R Z5472 u127 127),Z1076,Z1076⟩,⟨Z1895,Z6022,Z1895,Z1895⟩,⟨(R u121 Z2950 121),(R (R Z7163 u44 44) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z543 u67 67),Z4797,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u121 Z1270 121),(R Z5575 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z6196 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3302 126),(R (R Z7793 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z739 71),Z5216,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1544 126),(R (R Z5714 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2407,Z6394,Z2407,Z2407⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3574,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z785 78),(R Z5246 u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5744 u56 56) u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z6448,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u78 Z288 78),Z3862,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z947 84),(R Z5396 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1761,(R (R Z5850 u56 56) u120 120),Z1761,Z1761⟩,⟨(R (R Z2691 u20 20) u56 56),Z6672,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z436,(R (R Z4503 u56 56) u120 120),Z436,Z436⟩,⟨(R u7 Z1135 7),(R Z5498 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1973 u118 118),Z6072,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3019 57),Z7439,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4837 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1363 u28 28),Z5618,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6264,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,(R Z5288 u117 117),Z811,Z811⟩,⟨Z1640,(R Z5775 u117 117),Z1640,Z1640⟩,⟨(R Z2505 u108 108),(R Z6496 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u71 Z320 71),Z4213,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1008 84),(R Z5423 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2735,Z6712,Z2735,Z2735⟩⟩,⟨⟨(R u78 Z478 78),Z4673,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u71 Z1172 71),(R (R Z5517 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z6116,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z679 78),Z4876,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1393,(R (R Z5640 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u99 Z2233 99),Z6316,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,Z5314,Z864,Z864⟩,⟨(R u65 Z1692 65),Z5800,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2567 54),(R Z6550 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4313 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1025,(R Z5442 u127 127),Z1025,Z1025⟩,⟨Z1857,(R Z5992 u28 28),Z1857,Z1857⟩,⟨(R Z2850 u56 56),(R (R Z6878 u44 44) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z515,(R (R Z4724 u56 56) u120 120),Z515,Z515⟩,⟨(R u84 Z1220 84),(R (R (R Z5556 u56 56) u93 93) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2061,Z6160,Z2061,Z2061⟩,⟨(R u126 Z3199 126),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4900 u117 117) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1439,(R Z5671 u127 127),Z1439,Z1439⟩,⟨(R u126 Z2382 126),Z6356,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3469⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3795,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z904 84),(R Z5351 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1740,(R (R Z5825 u56 56) u120 120),Z1740,Z1740⟩,⟨Z2620,Z6590,Z2620,Z2620⟩⟩,⟨⟨Z387,(R Z4400 u93 93),Z387,Z387⟩,⟨Z1082,(R Z5480 u127 127),Z1082,Z1082⟩,⟨Z1902,Z6034,Z1902,Z1902⟩,⟨(R u121 Z2954 121),(R (R Z7198 u44 44) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z547,Z4806,Z547,Z547⟩,⟨(R Z1282 u93 93),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u57 Z2099 57),Z6216,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,(R (R Z7812 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z746 71),(R Z5222 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1554,Z5718,Z1554,Z1554⟩,⟨Z2415,Z6404,Z2415,Z2415⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z791,(R Z5264 u117 117),Z791,Z791⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5751 u56 56) u120 120) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6456 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),Z3868,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z969 u67 67),Z5403,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1792 99),(R Z5856 u127 127),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2700,Z6682,Z2700,Z2700⟩⟩,⟨⟨Z454,(R Z4540 u117 117),Z454,Z454⟩,⟨(R u7 Z1143 7),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R (R Z6086 u44 44) u108 108),Z1977,Z1977⟩,⟨(R u57 Z3029 57),(R (R Z7483 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z598 u108 108),Z4850,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1372,(R (R Z5622 u56 56) u120 120),Z1372,Z1372⟩,⟨(R Z2186 u108 108),Z6284,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z5298,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1649,(R (R Z5780 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u57 Z2512 57),Z6514,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4240 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1012 84),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1831,Z5960,Z1831,Z1831⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z6789 u44 44) u108 108),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z482,(R Z4689 u127 127),Z482,Z482⟩,⟨Z1182,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z6126,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7723 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4880 u56 56) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1425 84),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2308,Z6330,Z2308,Z2308⟩,Z3425⟩⟩,⟨⟨⟨Z87,Z3737,Z87,Z87⟩,⟨Z882,(R Z5327 u93 93),Z882,Z882⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5806 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u54 Z2579 54),(R Z6558 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z344 7),Z4340,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1044,Z5458,Z1044,Z1044⟩,⟨Z1871,Z6006,Z1871,Z1871⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6978 u44 44) u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z523,Z4779,Z523,Z523⟩,⟨Z1235,(R (R Z5562 u93 93) u117 117),Z1235,Z1235⟩,⟨Z2074,Z6172,Z2074,Z2074⟩,⟨(R u126 Z3205 126),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z716 7),Z5198,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1461,Z5693,Z1461,Z1461⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6364 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z908,(R Z5362 u127 127),Z908,Z908⟩,⟨Z1746,(R Z5831 u127 127),Z1746,Z1746⟩,⟨(R u99 Z2642 99),Z6598,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4409 u56 56) u93 93) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u54 Z1092 54),(R Z5484 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1922 u117 117),Z6046,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2958 121),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4813 u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5586 u93 93) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2117 121),Z6226,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,(R (R Z7849 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z754,(R Z5227 u93 93),Z754,Z754⟩,⟨Z1558,Z5726,Z1558,Z1558⟩,⟨Z2423,Z6416,Z2423,Z2423⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3608,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u78 Z797 78),Z5269,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5758 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6476,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z305 7),Z3882,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1000 84),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u99 Z1797 99),(R (R Z5860 u56 56) u120 120),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u84 Z2707 84),(R (R Z6692 u44 44) u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4577 u56 56) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u7 Z1149 7),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z6096,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4864 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1381,(R (R Z5629 u56 56) u120 120),Z1381,Z1381⟩,⟨Z2202,Z6296,Z2202,Z2202⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z845 65),(R Z5302 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1654,(R (R Z5786 u56 56) u120 120),Z1654,Z1654⟩,⟨(R u121 Z2535 121),Z6524,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4249 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1016 84),Z5433,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1843 u35 35) u44 44),Z5972,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,⟨Z2836,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨Z486,(R (R Z4700 u56 56) u120 120),Z486,Z486⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R (R Z5539 u56 56) u93 93) u120 120),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2043,Z6134,Z2043,Z2043⟩,⟨(R Z3118 u108 108),(R Z7739 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u78 Z692 78),Z4889,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u84 Z1429 84),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6338,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3437⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R u84 Z892 84),Z5343,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1712,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1712,Z1712⟩,⟨Z2602,(R Z6566 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4360 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1072 u117 117),Z5465,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1885,(R (R Z6014 u44 44) u108 108),Z1885,Z1885⟩,⟨(R u57 Z2941 57),(R (R Z7049 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z535,Z4786,Z535,Z535⟩,⟨(R u57 Z1248 57),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u120 120),Z6188,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3231,(R (R Z7787 u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z723 7),(R Z5207 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5702 u56 56) u117 117) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2401,Z6380,Z2401,Z2401⟩,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z917,(R (R Z5379 u56 56) u120 120),Z917,Z917⟩,⟨Z1753,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1753,Z1753⟩,⟨(R u99 Z2658 99),(R (R Z6614 u44 44) u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u65 Z418 65),Z4437,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,(R Z5490 u117 117),Z1114,Z1114⟩,⟨Z1928,Z6054,Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z7286,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z577,Z4828,Z577,Z577⟩,⟨Z1336,(R (R Z5605 u56 56) u120 120),Z1336,Z1336⟩,⟨(R u121 Z2125 121),Z6240,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3328⟩,⟨⟨Z768,(R Z5233 u93 93),Z768,Z768⟩,⟨Z1569,Z5732,Z1569,Z1569⟩,⟨Z2429,Z6430,Z2429,Z2429⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3569,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z780 u14 14),Z5241,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1584,Z5741,Z1584,Z1584⟩,⟨(R Z2448 u127 127),Z6442,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨Z270,Z3859,Z270,Z270⟩,⟨(R Z942 u20 20),(R Z5389 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1758,(R Z5842 u127 127),Z1758,Z1758⟩,⟨Z2674,Z6664,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4459 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1128 u118 118),(R Z5495 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1957,(R Z6064 u28 28),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z586,Z4833,Z586,Z586⟩,⟨Z1341,(R Z5613 u117 117),Z1341,Z1341⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6256 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z803,(R (R Z5282 u56 56) u120 120),Z803,Z803⟩,⟨Z1637,Z5768,Z1637,Z1637⟩,⟨(R Z2502 u108 108),Z6488,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 Z316 7),Z4017,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1005 84),(R Z5420 u93 93),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u54 Z2723 54),Z6706,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4636 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u71 Z1167 71),(R Z5513 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z6110,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3058 121),Z7626,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4872 u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1390,(R Z5637 u127 127),Z1390,Z1390⟩,⟨(R u99 Z2226 99),(R Z6310 u28 28),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R (R Z5310 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z5794,Z1659,Z1659⟩,⟨(R Z2556 u117 117),(R Z6536 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4292,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1021 84),(R Z5439 u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 Z1850 99),Z5986,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2842,(R (R Z6874 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨Z500,(R (R Z4719 u117 117) u127 127),Z500,Z500⟩,⟨Z1210,(R Z5549 u93 93),Z1210,Z1210⟩,⟨(R Z2055 u56 56),Z6152,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7745 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4895 u56 56) u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u84 Z1435 84),Z5665,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2346,Z6350,Z2346,Z2346⟩,Z3446⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3763,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z901 84),(R Z5348 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1729,Z5821,Z1729,Z1729⟩,⟨(R Z2612 u118 118),Z6584,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4380 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1077,Z5473,Z1077,Z1077⟩,⟨Z1897,Z6024,Z1897,Z1897⟩,⟨(R u121 Z2951 121),(R (R Z7167 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z544 u67 67),(R Z4799 u93 93),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u121 Z1271 121),(R (R Z5576 u93 93) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),Z6200,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3303 126),Z7794,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5218 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5715,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2409,Z6398,Z2409,Z2409⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u78 Z787 78),(R (R Z5255 u56 56) u120 120),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),Z6450,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u78 Z290 78),Z3863,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z948 84),Z5398,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1762,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1762,Z1762⟩,⟨Z2694,(R (R Z6674 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨Z440,(R (R Z4504 u56 56) u120 120),Z440,Z440⟩,⟨(R u7 Z1137 7),(R Z5499 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u118 118),Z6080,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3020 57),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4846 u56 56) u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1364 u28 28),Z5619,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2171,Z6272,Z2171,Z2171⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z814 1),(R (R Z5289 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1641,(R (R Z5776 u56 56) u120 120),Z1641,Z1641⟩,⟨(R Z2506 u108 108),Z6500,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 Z321 71),Z4232,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1009 84),(R Z5424 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R (R Z5871 u117 117) u127 127),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R (R Z6744 u44 44) u108 108),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4681 u56 56) u120 120),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u71 Z1174 71),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z6118,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7650 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4877,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1421,Z5641,Z1421,Z1421⟩,⟨(R u99 Z2235 99),Z6318,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z869,(R Z5323 u117 117),Z869,Z869⟩,⟨(R u65 Z1694 65),Z5802,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2572 54),(R Z6552 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4316 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1027,(R (R Z5451 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1860,Z5994,Z1860,Z1860⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6879 u44 44) u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z518,(R (R (R Z4725 u56 56) u120 120) u127 127),Z518,Z518⟩,⟨Z1222,(R (R Z5558 u93 93) u127 127),Z1222,Z1222⟩,⟨Z2067,Z6162,Z2067,Z2067⟩,⟨(R u126 Z3200 126),(R Z7760 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4901 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1440 84),(R (R Z5677 u56 56) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6358,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3470⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3799,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z905 84),Z5356,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1741,(R Z5827 u127 127),Z1741,Z1741⟩,⟨Z2626,Z6592,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4405 u93 93) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u54 Z1083 54),Z5481,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1908,Z6036,Z1908,Z1908⟩,⟨(R u121 Z2955 121),(R (R Z7211 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,(R Z4809 u117 117),Z548,Z548⟩,⟨Z1288,(R (R Z5582 u93 93) u117 117),Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R (R Z6218 u44 44) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3319,(R (R Z7813 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z748 71),(R Z5223 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1555,Z5719,Z1555,Z1555⟩,⟨Z2417,Z6408,Z2417,Z2417⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z794,(R (R Z5265 u56 56) u120 120),Z794,Z794⟩,⟨Z1606,Z5753,Z1606,Z1606⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6460,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z296,Z3875,Z296,Z296⟩,⟨(R u84 Z997 84),(R (R Z5405 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 Z1793 99),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u84 Z2701 84),Z6686,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z456,(R (R Z4541 u56 56) u120 120),Z456,Z456⟩,⟨(R u7 Z1145 7),(R Z5504 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),(R (R Z6088 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3030 57),(R (R Z7484 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z599,Z4851,Z599,Z599⟩,⟨Z1373,(R Z5624 u127 127),Z1373,Z1373⟩,⟨Z2187,Z6288,Z2187,Z2187⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z825 1),(R Z5299 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1651,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1651,Z1651⟩,⟨(R u57 Z2518 57),Z6516,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4243 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1013 84),(R Z5429 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1834,Z5962,Z1834,Z1834⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z6835 u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4692 u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1184,(R Z5534 u93 93),Z1184,Z1184⟩,⟨Z2030,Z6128,Z2030,Z2030⟩,⟨Z3104,(R (R Z7728 u44 44) u108 108),Z3104,Z3104⟩⟩,⟨⟨(R u78 Z687 78),(R Z4882 u127 127),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1426,(R Z5648 u117 117),Z1426,Z1426⟩,⟨Z2310,Z6332,Z2310,Z2310⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3752,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),(R (R Z5336 u93 93) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5808 u56 56) u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2584 u58 58),(R Z6560 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4355 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1046,Z5459,Z1046,Z1046⟩,⟨Z1876,Z6008,Z1876,Z1876⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z6988 u44 44) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z525,(R Z4780 u117 117),Z525,Z525⟩,⟨(R u57 Z1239 57),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),Z6176,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3206 126),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5204 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5695 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2391 126),Z6366,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z909,Z5367,Z909,Z909⟩,⟨Z1749,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1749,Z1749⟩,⟨(R u99 Z2645 99),Z6600,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1103,(R (R Z5485 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z1923 u117 117),Z6048,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2959 121),(R Z7255 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z573,(R (R Z4822 u93 93) u117 117),Z573,Z573⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5595 u56 56) u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z6228,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3323⟩,⟨⟨Z758,(R Z5230 u93 93),Z758,Z758⟩,⟨Z1560,(R Z5728 u117 117),Z1560,Z1560⟩,⟨Z2425,Z6418,Z2425,Z2425⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3609,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u78 Z798 78),(R (R Z5274 u56 56) u120 120),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5760 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2490,(R (R Z6478 u44 44) u108 108),Z2490,Z2490⟩⟩,⟨⟨(R u7 Z309 7),Z3883,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1001 84),(R (R Z5414 u117 117) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u99 Z1799 99),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u84 Z2708 84),(R (R Z6694 u44 44) u108 108),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4579 u56 56) u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u71 Z1158 71),(R Z5508 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z6100,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R (R Z7535 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4865 u56 56) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1384,(R Z5631 u127 127),Z1384,Z1384⟩,⟨(R (R Z2210 u35 35) u44 44),Z6300,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,Z3378⟩⟩,⟨⟨⟨Z61,Z3696,Z61,Z61⟩,⟨(R u65 Z847 65),(R (R Z5304 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1655,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1655,Z1655⟩,⟨(R u121 Z2541 121),Z6526,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4252 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u84 Z1017 84),Z5434,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1844 u44 44),Z5974,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2837,(R Z6846 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z490,(R (R (R Z4709 u56 56) u117 117) u120 120),Z490,Z490⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5541 u93 93) u127 127),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2048,Z6136,Z2048,Z2048⟩,⟨Z3119,(R Z7740 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u78 Z699 78),(R Z4890 u117 117),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1430,(R Z5652 u127 127),Z1430,Z1430⟩,⟨Z2334,Z6340,Z2334,Z2334⟩,Z3439⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3757,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z894 84),Z5344,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1714,(R Z5816 u127 127),Z1714,Z1714⟩,⟨(R Z2607 u118 118),(R Z6568 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4369 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5469 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1888,(R (R Z6016 u44 44) u108 108),Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R (R Z7078 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z538,Z4794,Z538,Z538⟩,⟨(R u57 Z1253 57),(R (R Z5571 u93 93) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2082 u120 120),Z6190,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7790,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z5208 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1539 126),(R (R Z5705 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2402,Z6382,Z2402,Z2402⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3837,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z932,(R Z5381 u127 127),Z932,Z932⟩,⟨Z1754,(R Z5837 u127 127),Z1754,Z1754⟩,⟨Z2661,Z6622,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z421 65),(R Z4453 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1124 u118 118),(R (R Z5491 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u54 Z1936 54),Z6056,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2963 121),(R (R Z7287 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z578,Z4829,Z578,Z578⟩,⟨Z1337,(R Z5607 u127 127),Z1337,Z1337⟩,⟨(R u121 Z2126 121),Z6244,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3331⟩,⟨⟨Z775,(R (R Z5234 u93 93) u127 127),Z775,Z775⟩,⟨Z1574,(R Z5734 u117 117),Z1574,Z1574⟩,⟨Z2432,Z6432,Z2432,Z2432⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38134 ok38134)
