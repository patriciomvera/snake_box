import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s18197 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 8412724203990356328502) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1144019320927797406) (lf 891817188951375934) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 69826572574827) (lf 1143997876692238360)) (node (node (lf 99516339658901) (lf 1144050653250650170) (lf 99516339658901) (lf 99516339658901)) (lf 1062970472097464516) (lf 16577781943) (lf 1144000075715493916)) (node (node (lf 15369281699) (lf 1053962166686400584) (lf 15369281699) (lf 15369281699)) (lf 66526426865689) (lf 3391851) (lf 131948912115756)) (node (node (lf 1098979476296319124) (lf 1144050653250650198) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15772459235) (lf 702645110525100056) (lf 954862082686779444))) (node (node (node (lf 10000343173) (lf 954868679756480570) (lf 10000343173) (lf 10000343173)) (node (lf 15235375299) (lf 828747003898052630) (lf 15235375299) (lf 15235375299)) (lf 8855513644349823500462) (lf 1035913683047645212)) (node (node (lf 819742003801809030) (lf 8412670166292385923136) (lf 819742003801809030) (lf 819742003801809030)) (lf 925769) (lf 1720444884563640382) (lf 981883680853491756)) (node (node (lf 1368229) (lf 1117021358502264904) (lf 1368229) (lf 1368229)) (lf 1558297154224275482) (lf 3449251) (lf 125351037157420)) (node (node (lf 9076626847213796245654) (lf 9371999954911015813216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 130307497681061) (lf 810731500642664472) (lf 1035926877187522612))) (node (node (node (lf 1400971) (lf 126450682888250) (lf 1400971) (lf 1400971)) (node (lf 1026932878448541828) (lf 7231979452087373643814) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2007219) (lf 85767678803996)) (node (node (lf 981871590655615114) (lf 9371972915721065496640) (lf 981871590655615114) (lf 981871590655615114)) (lf 12544182333624451366932) (lf 3211559) (lf 105557411708972)) (node (node (lf 1053937981793255562) (lf 1080980466318360660) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 14832804045) (lf 100064886702124) (lf 1080992560946429996)) (node (node (lf 16711622837) (lf 16845766792) (lf 16711622837) (lf 16711622837)) (lf 9076870067985174806694) (lf 954846689523875864) (lf 1035927976698921014))) (node (node (node (lf 12013707411) (lf 125351037157434) (lf 12013707411) (lf 12013707411)) (node (lf 120410282221763) (lf 7969903271426765963326) (lf 120410282221763) (lf 120410282221763)) (lf 2023543) (lf 1026906483658915868)) (node (node (lf 2885984291) (lf 1026937269984591944) (lf 2885984291) (lf 2885984291)) (lf 1777753) (lf 3490135) (lf 105558888153132)) (node (node (lf 3691421747) (lf 9372062998708729348180) (lf 3691421747) (lf 3691421747)) (lf 1008928926708908190) (lf 981896878281670732) (lf 954862082686664756)) (node (node (lf 434205) (lf 1130522266477199422) (lf 434205) (lf 434205)) (lf 131407546245291) (lf 1008889885857742872) (lf 1008906378532159542)))) (node (node (node (node (lf 1597573) (lf 8486529194683838267446) (lf 1597573) (lf 1597573)) (node (lf 106115624272048) (lf 972885280779075652) (lf 106115624272048) (lf 106115624272048)) (lf 140203907735787) (lf 8855464059666025971736)) (node (node (lf 117110136316053) (lf 981890277923422272) (lf 117110136316053) (lf 117110136316053)) (lf 8707854107422429315212) (lf 206716307161176) (lf 9150611967044938924060)) (node (node (lf 15369281669) (lf 1026943867054456904) (lf 15369281669) (lf 15369281669)) (lf 66526426767385) (lf 3441009) (lf 112155958018092)) (node (node (lf 1499191) (lf 9371981937213971415130) (lf 1499191) (lf 1499191)) (lf 15504007363) (lf 864774695634173976) (lf 1116991671688036404))) (node (node (node (lf 11074117765) (lf 1026926274868150330) (lf 11074117765) (lf 11074117765)) (node (lf 46734412161093) (lf 882806692101259286) (lf 46734412161093) (lf 46734412161093)) (lf 24696987758) (lf 810733698726395932)) (node (node (lf 119307280490633) (lf 9371900858127027437632) (lf 119307280490633) (lf 119307280490633)) (lf 6107603027) (lf 1148555360443678942) (lf 1053941275965161516)) (node (node (lf 12416589989) (lf 1144050653250650184) (lf 12416589989) (lf 12416589989)) (lf 122610245001371) (lf 3219847) (lf 1008926169741606956)) (node (node (lf 12416639157) (lf 8855473108646722584676) (lf 12416639157) (lf 12416639157)) (lf 9003074083391570215076) (lf 8264952076524132401176) (lf 8486484157588052852788))) (node (node (node (lf 918820095354028164) (lf 139646433034298) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 127007486173379) (lf 8781505956480817807402) (lf 127007486173379) (lf 127007486173379)) (lf 2023603) (lf 1053928081825677340)) (node (node (lf 86321998758028) (lf 9150666030031676768320) (lf 86321998758028) (lf 86321998758028)) (lf 119311307415701) (lf 3408183) (lf 5771837484)) (node (node (lf 11879702699) (lf 8634085149367948017748) (lf 11879702699) (lf 11879702699)) (lf 53332690034775) (lf 119856096297004) (lf 819754092120686644)) (node (node (lf 136902151184537) (lf 138003205914712) (lf 136902151184537) (lf 136902151184537)) (lf 2040039) (lf 1080947480969297944) (lf 7527136373262611120182))) (node (node (node (lf 14161207443) (lf 1080987063388209210) (lf 14161207443) (lf 14161207443)) (lf 129207314800843) (lf 8121147447) (lf 1116978477548503068)) (node (node (lf 11476983971) (lf 1117009263874179144) (lf 11476983971) (lf 11476983971)) (lf 48934106603545) (lf 3473755) (lf 1053947873035026476)) (node (node (lf 12282405043) (lf 1026943867054456918) (lf 12282405043) (lf 12282405043)) (lf 1144036915530023070) (lf 1008926172627337306) (lf 1026919677798334516)) (node (node (lf 69823350956091) (lf 1507464) (lf 69823350956091) (lf 69823350956091)) (lf 9224444023324234301610) (lf 1116976278525247512) (lf 1080963973643829302)))) (node (node (node (node (lf 1597579) (lf 9371972910223507357750) (lf 1597579) (lf 1597579)) (node (lf 13356277955) (lf 1507468) (lf 13356277955) (lf 13356277955)) (lf 140203773485287) (lf 819740897712635932)) (node (node (lf 117110136283269) (lf 1053947873035092032) (lf 117110136283269) (lf 117110136283269)) (lf 14966972615) (lf 2056427) (lf 9372062967922403770396)) (node (node (lf 161631833481250) (lf 1117015860944044104) (lf 161631833481250) (lf 161631833481250)) (lf 136904298930329) (lf 3391859) (lf 1144026463994478636)) (node (node (lf 11437512784544503578646) (lf 9372063002007264231514) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8634112179769926238370) (lf 1008889885857513496) (lf 8043699249423435006004))) (node (node (node (lf 13221798021) (lf 1116998268757737530) (lf 13221798021) (lf 13221798021)) (node (lf 117111747289283) (lf 12349390886) (lf 117111747289283) (lf 117111747289283)) (lf 974931) (lf 8855247889082935050268)) (node (node (lf 972878684850667668) (lf 1053947873035206720) (lf 972878684850667668) (lf 972878684850667668)) (lf 14698586323) (lf 9408965512754617893054) (lf 100059450884140)) (node (node (lf 1351817) (lf 8265123241897275113548) (lf 1351817) (lf 1351817)) (lf 9224362949183415074970) (lf 3408255) (lf 1144037459110920236)) (node (node (lf 106115288719513) (lf 9150639029324633423974) (lf 106115288719513) (lf 106115288719513)) (lf 13208400242012121219142) (lf 819738698957897752) (lf 8855473082258443518004))) (node (node (node (lf 1695883) (lf 1080976068271767610) (lf 1695883) (lf 1695883)) (node (lf 1035941177349128326) (lf 972881985465417790) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1859795) (lf 864776895194464284)) (node (node (lf 120956816359564) (lf 981896874993221704) (lf 120956816359564) (lf 120956816359564)) (lf 9002984002601856041108) (lf 3375445) (lf 126450682773548)) (node (node (lf 12819226795) (lf 9150611997831264501844) (lf 12819226795) (lf 12819226795)) (lf 123710025195727) (lf 136348770959404) (lf 8412535051706494795828)) (node (node (lf 532539) (lf 1130507970409906202) (lf 532539) (lf 532539)) (lf 136355549855972) (lf 864774697110732824) (lf 8486367065097252634678))) (node (node (node (lf 46730922074131) (lf 1080989262411497530) (lf 46730922074131) (lf 46730922074131)) (lf 8634058124478226456714) (lf 7986798679) (lf 9150503880653881835548)) (node (node (lf 15235113123) (lf 125351037157448) (lf 15235113123) (lf 15235113123)) (lf 66526426882121) (lf 3375461) (lf 112155286896684)) (node (node (lf 12282388627) (lf 1080989262411497558) (lf 12282388627) (lf 12282388627)) (lf 15101313240) (lf 1144037459983581280) (lf 1116991671687921716)) (node (node (lf 106115691372703) (lf 104465953783870) (lf 106115691372703) (lf 106115691372703)) (lf 15906726117) (lf 954846689658306584) (lf 8486457137089800208438)))) (node (node (node (node (lf 7158066364012550996100) (lf 9150666024534118629430) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 13624729795) (lf 118759604977752) (lf 13624729795) (lf 13624729795)) (lf 140203773485231) (lf 918820090991181852)) (node (node (lf 7822230220957885309060) (lf 8265060184905422045248) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7583932489) (lf 1941725) (lf 98960878764076)) (node (node (lf 12282355879) (lf 1053968763756265544) (lf 12282355879) (lf 12282355879)) (lf 136354006204568) (lf 3252619) (lf 1053958868151468076)) (node (node (lf 135802505322647) (lf 8855473106447699329120) (lf 135802505322647) (lf 135802505322647)) (lf 1603336999258325028) (lf 1116976278525018136) (lf 8855392017465150701620))) (node (node (node (lf 1630343) (lf 5771952186) (lf 1630343) (lf 1630343)) (node (lf 125907840311429) (lf 107764890763326) (lf 125907840311429) (lf 125907840311429)) (lf 1666396739890462770) (lf 9150404801462079504412)) (node (node (lf 50031738724379) (lf 9371927879724791709760) (lf 50031738724379) (lf 50031738724379)) (lf 14698569875) (lf 3547567) (lf 954863182198259756)) (node (node (lf 828759099600830600) (lf 9150639015030982262860) (lf 828759099600830600) (lf 828759099600830600)) (lf 14832853149) (lf 83572212203544) (lf 1117018059967332396)) (node (node (lf 12953526453) (lf 9372063010803357253738) (lf 12953526453) (lf 12953526453)) (lf 16040911047) (lf 9150404799263056248856) (lf 918834384642457654))) (node (node (node (lf 1695919) (lf 1053958868151468090) (lf 1695919) (lf 1695919)) (node (lf 5973286981) (lf 7305793463174249873470) (lf 5973286981) (lf 5973286981)) (lf 2040053) (lf 918820090991411228)) (node (node (lf 12819095703) (lf 1117004865827602504) (lf 12819095703) (lf 12819095703)) (lf 103367511432038939215151174) (lf 3490133) (lf 139646432919596)) (node (node (lf 16040583343) (lf 9371981933915436531796) (lf 16040583343) (lf 16040583343)) (lf 140202833862815) (lf 112159514787898) (lf 9371765743541136310324)) (node (node (lf 532533) (lf 16845832368) (lf 532533) (lf 532533)) (lf 1630363545429098538) (lf 9371810764144247308312) (lf 918834384642572342))) (node (node (node (lf 117108257235091) (lf 1144040757645852730) (lf 117108257235091) (lf 117108257235091)) (lf 130305886871749) (lf 16712130791) (lf 1026906483659030556)) (node (node (lf 55528894341157) (lf 136347495612488) (lf 55528894341157) (lf 55528894341157)) (lf 66526963769429) (lf 3506533) (lf 123151745351724)) (node (node (lf 101716973740181) (lf 1144040757645852758) (lf 101716973740181) (lf 101716973740181)) (lf 7181475939) (lf 702645107706527768) (lf 8486367063997741006900)) (node (node (lf 864796144030826654) (lf 118759604944984) (lf 864796144030826654) (lf 864796144030826654)) (lf 15906676941) (lf 9371900836136794882072) (lf 1008906378532274230))))) (node (node (node (node (node (lf 1138821) (lf 8855446061760190873654) (lf 1138821) (lf 1138821)) (node (lf 1581121) (lf 972881982244192318) (lf 1581121) (lf 1581121)) (lf 69826572574823) (lf 8855446045267516456984)) (node (node (lf 117108525703317) (lf 918839882200711232) (lf 117108525703317) (lf 117108525703317)) (lf 990904631520952460) (lf 2039929) (lf 8412724189696705167388)) (node (node (lf 125906229436579) (lf 1080983764853276744) (lf 125906229436579) (lf 125906229436579)) (lf 66526963769417) (lf 3441003) (lf 136347495497772)) (node (node (lf 9002839869819446395028) (lf 8486511200076538052698) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15369789635) (lf 8412417942723020161048) (lf 98961818452020))) (node (node (node (lf 11074084997) (lf 105558888153146) (lf 11074084997) (lf 11074084997)) (node (lf 8338874188302428700867) (lf 6272631657866327261206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9372026984762365821102) (lf 1053928081825562652)) (node (node (lf 819742003734659206) (lf 8486457142587358347328) (lf 819742003734659206) (lf 819742003734659206)) (lf 925793) (lf 1720444884563509310) (lf 1008905279020367916)) (node (node (lf 1450151) (lf 1144042956669141064) (lf 1450151) (lf 1450151)) (lf 1558295504352788506) (lf 3473785) (lf 128649974693932)) (node (node (lf 9076653869361651826838) (lf 9150666047623862812768) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906676901) (lf 7527082313574408159256) (lf 1080962874132316212))) (node (node (node (lf 1663115) (lf 128649974579258) (lf 1663115) (lf 1663115)) (node (lf 1026937276495052932) (lf 7231979454286396899370) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056439) (lf 1008892084880883740)) (node (node (lf 981870491076804746) (lf 8634112159970596012096) (lf 981870491076804746) (lf 981870491076804746)) (lf 1531270608053633044) (lf 3244331) (lf 4832313388)) (node (node (lf 128654538793098) (lf 1117009263874195540) (lf 128654538793098) (lf 128654538793098)) (lf 14832803997) (lf 9328607276) (lf 1144042956669141036)) (node (node (lf 136901614280857) (lf 16443179144) (lf 136901614280857) (lf 136901614280857)) (lf 16711999717) (lf 1008889885857628184) (lf 1053942375476838454))) (node (node (node (lf 14161191059) (lf 128649974693946) (lf 14161191059) (lf 14161191059)) (node (lf 129206375243971) (lf 8191327250706466537534) (lf 129206375243971) (lf 129206375243971)) (lf 8523817079) (lf 1035913683047874588)) (node (node (lf 11476967587) (lf 1035944469373550664) (lf 11476967587) (lf 11476967587)) (lf 53332287348821) (lf 3359067) (lf 1008911876090232876)) (node (node (lf 3959857203) (lf 1035947767908483158) (lf 3959857203) (lf 3959857203)) (lf 1144037465621479582) (lf 1008918476045942860) (lf 98961818337332)) (node (node (lf 368669) (lf 101165002981396) (lf 368669) (lf 368669)) (lf 131407411765419) (lf 1026904284635660312) (lf 1026920777310076982)))) (node (node (node (node (lf 1138823) (lf 8634103147273783115830) (lf 1138823) (lf 1138823)) (node (lf 12953567416) (lf 972886380290703430) (lf 12953567416) (lf 12953567416)) (lf 132507192090799) (lf 8634112137980363456536)) (node (node (lf 99516339626117) (lf 1008911876090298432) (lf 99516339626117) (lf 99516339626117)) (lf 13893198023) (lf 25233924184) (lf 8855473069064303984668)) (node (node (lf 125906229436549) (lf 1035951066443415624) (lf 125906229436549) (lf 125906229436549)) (lf 136904298930389) (lf 3457393) (lf 981896874993221676)) (node (node (lf 30239992635415) (lf 9371999951612480929882) (lf 30239992635415) (lf 30239992635415)) (lf 15504007331) (lf 83567715909656) (lf 1144013269854912564))) (node (node (node (lf 13221601413) (lf 1035933474257109050) (lf 13221601413) (lf 13221601413)) (node (lf 55530505183301) (lf 972878684648833046) (lf 55530505183301) (lf 55530505183301)) (lf 16175194349) (lf 810733699665920028)) (node (node (lf 119309428007061) (lf 1008911876090413120) (lf 119309428007061) (lf 119309428007061)) (lf 6107619411) (lf 1148555360443678910) (lf 1080962874132037676)) (node (node (lf 11879620745) (lf 8634031101774372962380) (lf 11879620745) (lf 11879620745)) (lf 9224371956933029675210) (lf 3416479) (lf 1026943867054456876)) (node (node (lf 101717107974297) (lf 9150666049822886068324) (lf 101717107974297) (lf 101717107974297)) (lf 1892455) (lf 8486313005409049673752) (lf 8855419039062914973748))) (node (node (node (lf 112159649513604) (lf 954875276826345530) (lf 112159649513604) (lf 112159649513604)) (node (lf 113263053914246) (lf 118759605272664) (lf 113263053914246) (lf 113263053914246)) (lf 2056419) (lf 1080949679992553500)) (node (node (lf 120956816408724) (lf 9372062987713613070400) (lf 120956816408724) (lf 120956816408724)) (lf 121510330671253) (lf 3522871) (lf 119852807700524)) (node (node (lf 12819243183) (lf 8855446078252865290324) (lf 12819243183) (lf 12819243183)) (lf 69825498701915) (lf 123154631229484) (lf 819754093060210740)) (node (node (lf 9150449853405433594008) (lf 16845586458) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1974501) (lf 1143997876692008984) (lf 7822284278442500816950))) (node (node (node (lf 12013756563) (lf 1117015860944044090) (lf 12013756563) (lf 12013756563)) (lf 129207314768067) (lf 8523800679) (lf 1144000075715379228)) (node (node (lf 12013854883) (lf 1144030862041055304) (lf 12013854883) (lf 12013854883)) (lf 53332287348809) (lf 3490139) (lf 1080969471201902636)) (node (node (lf 12148170915) (lf 1035951066443415638) (lf 12148170915) (lf 12148170915)) (lf 193520556818520) (lf 1117012563684425818) (lf 1035926877187293236)) (node (node (lf 69823350956087) (lf 13557104714) (lf 69823350956087) (lf 69823350956087)) (lf 9224435015574619766954) (lf 1143997876692123672) (lf 1116992771199664182)))) (node (node (node (node (lf 1335443) (lf 9371981917422762115126) (lf 1335443) (lf 1335443)) (node (lf 13624713411) (lf 101166479409194) (lf 13624713411) (lf 13624713411)) (lf 131407411994831) (lf 85765799641116)) (node (node (lf 7822122132367603810436) (lf 1080969471201968192) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040714439) (lf 2056411) (lf 819754091852234796)) (node (node (lf 161635054706722) (lf 1144037459110920264) (lf 161635054706722) (lf 161635054706722)) (lf 136354476007636) (lf 3424627) (lf 116554004594732)) (node (node (lf 11437512780695877238806) (lf 8634103170363527299168) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1876069) (lf 1026904284635430936) (lf 9371864822732938641460))) (node (node (node (lf 1122439) (lf 1144019866924613690) (lf 1122439) (lf 1122439)) (node (lf 125908377182403) (lf 13557432394) (lf 125908377182403) (lf 125908377182403)) (lf 811091) (lf 819740897981153308)) (node (node (lf 972878684850667656) (lf 1080969471202082880) (lf 972878684850667656) (lf 972878684850667656)) (lf 14295916739) (lf 3195139) (lf 864791188308672556)) (node (node (lf 1515697) (lf 9150593979034708475980) (lf 1515697) (lf 1515697)) (lf 15101305051) (lf 3441023) (lf 1035953265466703916)) (node (node (lf 136902151184567) (lf 9150666050922397696102) (lf 136902151184567) (lf 136902151184567)) (lf 13208400238163494748198) (lf 7084369463003828371480) (lf 9371981916323250487348))) (node (node (node (lf 1695879) (lf 116554004594746) (lf 1695879) (lf 1695879)) (node (lf 4899528773) (lf 1071961177267748926) (lf 4899528773) (lf 4899528773)) (lf 1859763) (lf 8486367050803601473564)) (node (node (lf 10671579287) (lf 1026932871938015304) (lf 10671579287) (lf 10671579287)) (lf 9003002017000365523092) (lf 3391829) (lf 128649974464556)) (node (node (lf 16040452267) (lf 8634112170965712289876) (lf 16040452267) (lf 16040452267)) (lf 140202833862875) (lf 139647305891884) (lf 8486322028001467220020)) (node (node (lf 483381) (lf 2056368) (lf 483381) (lf 483381)) (lf 1925227) (lf 8412580072309605793816) (lf 8633941017687197483062))) (node (node (node (lf 46731190542357) (lf 1117018059967332410) (lf 46731190542357) (lf 46731190542357)) (lf 8634058123378647646346) (lf 7986798647) (lf 954848888681562140)) (node (node (lf 8338730055520019054755) (lf 126450683002952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 48934106505241) (lf 3391845) (lf 116553870278700)) (node (node (lf 819754100241744018) (lf 1117018059967332438) (lf 819754100241744018) (lf 819754100241744018)) (lf 15101296856) (lf 1117021359777448042) (lf 1144013269854797876)) (node (node (lf 140200686117047) (lf 107764488667204) (lf 140200686117047) (lf 140200686117047)) (lf 15906726093) (lf 8265096191712208519192) (lf 8855392018564662329398)))) (node (node (node (node (lf 1089541) (lf 9372062982216054931510) (lf 1089541) (lf 1089541)) (node (lf 14161600707) (lf 122058139861086) (lf 14161600707) (lf 14161600707)) (lf 140203773452495) (lf 954848888547016732)) (node (node (lf 47832447000599) (lf 8855355995265201438784) (lf 47832447000599) (lf 47832447000599)) (lf 7584096333) (lf 137455329968348) (lf 918833285130780716)) (node (node (lf 15503646887) (lf 1080990361923141704) (lf 15503646887) (lf 15503646887)) (lf 136354476007576) (lf 3375481) (lf 1117009263874179116)) (node (node (lf 7010591510958326464662) (lf 9150621011627589025888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 195719848296484) (lf 1143997876691894296) (lf 9371900851529957670964))) (node (node (node (lf 83572078723204) (lf 119852807815226) (lf 83572078723204) (lf 83572078723204)) (node (lf 125908377182341) (lf 6272640672762163413028) (lf 125908377182341) (lf 125908377182341)) (lf 2023669) (lf 864776894657544220)) (node (node (lf 120407194837147) (lf 8412724209487914467392) (lf 120407194837147) (lf 120407194837147)) (lf 981901281160872082) (lf 3383707) (lf 1026920777309929516)) (node (node (lf 58827831877675) (lf 9150666036628746534988) (lf 58827831877675) (lf 58827831877675)) (lf 15101305045) (lf 85771235459100) (lf 1053968763756265516)) (node (node (lf 106115288703129) (lf 9372063014101892137072) (lf 106115288703129) (lf 106115288703129)) (lf 16577781959) (lf 9371765728147973521432) (lf 954863182198292534))) (node (node (node (lf 927837191354269830) (lf 1080980466318344250) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1663051) (lf 7969876249829001691198) (lf 1663051) (lf 1663051)) (lf 2007269) (lf 954848888547246108)) (node (node (lf 14966579351) (lf 116554004594760) (lf 14966579351) (lf 14966579351)) (lf 103367511432038939215151126) (lf 3359063) (lf 105557948629036)) (node (node (lf 12953460911) (lf 9150639019429028773972) (lf 12953460911) (lf 12953460911)) (lf 140202699612367) (lf 123154631229498) (lf 864790088797077556)) (node (node (lf 532525) (lf 138001461411902) (lf 532525) (lf 532525)) (lf 1630361895557480490) (lf 918817891968155672) (lf 954863182198407222))) (node (node (node (lf 99516339626131) (lf 1080992560946430010) (lf 99516339626131) (lf 99516339626131)) (lf 112713566560397) (lf 16712130743) (lf 1035913683047989276)) (node (node (lf 55528357404677) (lf 139646433149000) (lf 55528357404677) (lf 55528357404677)) (lf 53332287332377) (lf 3408231) (lf 125351037042732)) (node (node (lf 99517816152213) (lf 1144042956669141078) (lf 99517816152213) (lf 99517816152213)) (lf 6778806339) (lf 702645108646051864) (lf 8633941016587685855284)) (node (node (lf 1144019871287656622) (lf 122058139828318) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1080994218402152652) (lf 1008889885857857560) (lf 1026920777310191670))))) (node (node (node (node (node (lf 1204357) (lf 9150593966940080570422) (lf 1204357) (lf 1204357)) (node (lf 106115691389105) (lf 1071961174046523454) (lf 106115691389105) (lf 106115691389105)) (lf 69826438324327) (lf 9150593950447406153752)) (node (node (lf 99516071190661) (lf 954868679756546112) (lf 99516071190661) (lf 99516071190661)) (lf 1062962225558880396) (lf 206716307161176) (lf 9150593952646429409308)) (node (node (lf 12148056197) (lf 1117012562409111624) (lf 12148056197) (lf 12148056197)) (lf 53332287234073) (lf 3457387) (lf 139646433034284)) (node (node (lf 1098977826827436180) (lf 8855446081551400173658) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15369789603) (lf 810731499300421656) (lf 981883680853655604))) (node (node (node (lf 13221568645) (lf 981890277923356730) (lf 13221568645) (lf 13221568645)) (node (lf 1613893) (lf 828755799991205910) (lf 1613893) (lf 1613893)) (lf 9372026984762097385646) (lf 1080949679992438812)) (node (node (lf 48929945346069) (lf 8634031095177303195712) (lf 48929945346069) (lf 48929945346069)) (lf 1728595) (lf 140204310388927) (lf 1026919677798285356)) (node (node (lf 1515687) (lf 1117024657037197384) (lf 1515687) (lf 1515687)) (lf 122610245066955) (lf 3506553) (lf 131948912230444)) (node (node (lf 9076653868811560468630) (lf 9372026976508780085344) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15369543845) (lf 7822230218754297856024) (lf 1144013269855027252))) (node (node (node (lf 112710479093893) (lf 131948912115770) (lf 112710479093893) (lf 112710479093893)) (node (lf 1026937276964839556) (lf 7453340383171314171946) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 2023651) (lf 1026906483658801180)) (node (node (lf 981871590588432522) (lf 9371981922920320254016) (lf 981871590588432522) (lf 981871590588432522)) (lf 1531272257522401300) (lf 3391797) (lf 112155286781996)) (node (node (lf 128654337392778) (lf 1144030862041071700) (lf 128654337392778) (lf 128654337392778)) (lf 14832738461) (lf 116557561364524) (lf 1117024657037197356)) (node (node (lf 12953526425) (lf 16845832328) (lf 12953526425) (lf 12953526425)) (lf 1892581) (lf 1026904284635545624) (lf 1116992771199549494))) (node (node (node (lf 10403111059) (lf 139646433148986) (lf 10403111059) (lf 10403111059)) (node (lf 129207314784459) (lf 8781623061066245931070) (lf 129207314784459) (lf 129207314784459)) (lf 8121147495) (lf 1053928081825792028)) (node (node (lf 12013838499) (lf 1053958868151468104) (lf 12013838499) (lf 12013838499)) (lf 48934106603593) (lf 3391835) (lf 1026926274868150316)) (node (node (lf 3959873587) (lf 1080983764853276758) (lf 3959873587) (lf 3959873587)) (lf 9371954918371161129118) (lf 1117004867103031372) (lf 981883680853540916)) (node (node (lf 1564735) (lf 101165137199126) (lf 1564735) (lf 1564735)) (lf 9224444023324234498250) (lf 1035911484024619032) (lf 1035927976699035702)))) (node (node (node (node (lf 1204363) (lf 8855464076158700388406) (lf 1204363) (lf 1204363)) (node (lf 12953567408) (lf 675621317361451028) (lf 12953567408) (lf 12953567408)) (lf 140203907735783) (lf 8855473066865280729112)) (node (node (lf 117108525670533) (lf 1026926274868215872) (lf 117108525670533) (lf 117108525670533)) (lf 14966972619) (lf 1121531563521802424) (lf 9150666010240467468316)) (node (node (lf 1026919682161262724) (lf 1053965465221333064) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 123709622493337) (lf 3482023) (lf 1053954470104891436)) (node (node (lf 34638307581975) (lf 9150666044325327929434) (lf 34638307581975) (lf 34638307581975)) (lf 15772442819) (lf 954846689523761176) (lf 7822338320538517733428))) (node (node (node (lf 11074183301) (lf 1053947873035026490) (lf 11074183301) (lf 11074183301)) (node (lf 55531042054213) (lf 1071957876451164182) (lf 55531042054213) (lf 55531042054213)) (lf 132507124990128) (lf 7527082315773431414812)) (node (node (lf 828746454143238280) (lf 1026926274868330560) (lf 828746454143238280) (lf 828746454143238280)) (lf 5839151171) (lf 1148555360443547838) (lf 1116991671687872556)) (node (node (lf 1450149) (lf 9150539935839179931724) (lf 1450149) (lf 1450149)) (lf 9224371956933029675162) (lf 3359103) (lf 1080987063388209196)) (node (node (lf 136901614297269) (lf 9372026978707803340900) (lf 136901614297269) (lf 136901614297269)) (lf 61029808365607) (lf 8855247886883911794712) (lf 9371927873127721943092))) (node (node (node (lf 1302667) (lf 1008918473160097850) (lf 1302667) (lf 1302667)) (node (lf 126457193447558) (lf 972881984928546878) (lf 126457193447558) (lf 126457193447558)) (lf 2056403) (lf 1116978477548388380)) (node (node (lf 120956816408716) (lf 954875276826345544) (lf 120956816408716) (lf 120956816408716)) (lf 9003002018649834406084) (lf 3391803) (lf 123151745237036)) (node (node (lf 16040468655) (lf 9150593983432754987092) (lf 16040468655) (lf 16040468655)) (lf 69825498701911) (lf 126453166161964) (lf 7527091336166825705524)) (node (node (lf 3959775259) (lf 138000521707546) (lf 3959775259) (lf 3959775259)) (lf 2040037) (lf 864774696171208728) (lf 864791189785149494))) (node (node (node (lf 14161240211) (lf 1035953265466703930) (lf 14161240211) (lf 14161240211)) (lf 8043708269824413548682) (lf 8523800663) (lf 918820091662532636)) (node (node (lf 15235080355) (lf 119852807929928) (lf 15235080355) (lf 15235080355)) (lf 66526963769431) (lf 3440993) (lf 1116998268757737516)) (node (node (lf 12148170899) (lf 1080987063388209238) (lf 12148170899) (lf 12148170899)) (lf 123709958095064) (lf 1144034161448697946) (lf 1053941275965210676)) (node (node (lf 69823216705591) (lf 14496628824) (lf 69823216705591) (lf 69823216705591)) (lf 9224444022773874507946) (lf 8265060162915189489688) (lf 1144014369366540342)))) (node (node (node (node (lf 1597587) (lf 9150639002936354357302) (lf 1597587) (lf 1597587)) (node (lf 14161584323) (lf 118759068106840) (lf 14161584323) (lf 14161584323)) (lf 131407411994799) (lf 864776894657429532)) (node (node (lf 7822230218758660702340) (lf 1116998268757803072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040845519) (lf 2056429) (lf 98959939239980)) (node (node (lf 12282290339) (lf 1080989262411497544) (lf 12282290339) (lf 12282290339)) (lf 123159866671256) (lf 3473779) (lf 1008922871206674476)) (node (node (lf 105015777091735) (lf 9150612004428334268512) (lf 105015777091735) (lf 105015777091735)) (lf 195719848542276) (lf 1053925882802307096) (lf 954862082821095476))) (node (node (node (lf 1237127) (lf 112155286896698) (lf 1237127) (lf 1237127)) (node (lf 125908377247941) (lf 14497022040) (lf 125908377247941) (lf 125908377247941)) (lf 811059) (lf 819740898920677404)) (node (node (lf 972878684850651272) (lf 1144019866924793920) (lf 972878684850651272) (lf 972878684850651272)) (lf 14295916691) (lf 3482023) (lf 100060390408236)) (node (node (lf 1450121) (lf 9371954907919625748556) (lf 1450121) (lf 1450121)) (lf 14832853205) (lf 3473791) (lf 1053967664244621356)) (node (node (lf 16711622839) (lf 9372063008604333998182) (lf 16711622839) (lf 16711622839)) (lf 16040911075) (lf 819738699897421848) (lf 864791188308705334))) (node (node (node (lf 1433759) (lf 1008922871206674490) (lf 1433759) (lf 1433759)) (node (lf 48933166964805) (lf 999917876880851032) (lf 48933166964805) (lf 48933166964805)) (lf 1728691) (lf 8855301932278463594524)) (node (node (lf 12819095707) (lf 1035940071326974024) (lf 12819095707) (lf 12819095707)) (lf 9003002018649834291348) (lf 3424597) (lf 131948912001068)) (node (node (lf 12819226791) (lf 8855473099850629562452) (lf 12819226791) (lf 12819226791)) (lf 123710025195679) (lf 98965375107124) (lf 8633895980591412068404)) (node (node (lf 483373) (lf 16846274670) (lf 483373) (lf 483373)) (lf 61030076604459) (lf 8486367048604578218008) (lf 8855301946572114755638))) (node (node (node (lf 46730922074117) (lf 1144039658134208570) (lf 46730922074117) (lf 46730922074117)) (lf 5167996997) (lf 7986667575) (lf 8855392004271011168284)) (node (node (lf 1351717) (lf 128649974693960) (lf 1351717) (lf 1351717)) (lf 66526426882073) (lf 3424613) (lf 5771952172)) (node (node (lf 1482805) (lf 1053968763756265558) (lf 1482805) (lf 1482805)) (lf 1859683) (lf 1117024658312331376) (lf 864790089333997620)) (node (node (lf 140200686117039) (lf 108864000294982) (lf 140200686117039) (lf 140200686117039)) (lf 16175177957) (lf 8855392002071987912728) (lf 9150539923744552026166)))) (node (node (node (node (lf 4630814725) (lf 105557948629050) (lf 4630814725) (lf 4630814725)) (node (lf 15235342531) (lf 130854232883310) (lf 15235342531) (lf 15235342531)) (lf 9372026984762366017742) (lf 85767678689308)) (node (node (lf 711652314142883974) (lf 954868679890862144) (lf 711652314142883974) (lf 711652314142883974)) (lf 794701) (lf 69826438225983) (lf 954862082686615596)) (node (node (lf 8486322024707295297670) (lf 1144040757645852744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1117015867454554264) (lf 3408249) (lf 1144030862041055276)) (node (node (lf 9076653869361651925158) (lf 9371981940512506298464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906676963) (lf 810731499703140376) (lf 981883680853770292))) (node (node (node (lf 1155211) (lf 123151745351738) (lf 1155211) (lf 1155211)) (node (lf 1026937276964839618) (lf 7453250308979743342630) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2007267) (lf 85766739279900)) (node (node (lf 120407060603027) (lf 8855446067257749012544) (lf 120407060603027) (lf 120407060603027)) (lf 1531272257522516036) (lf 3490073) (lf 1053942375476805676)) (node (node (lf 1342130966025822242) (lf 1008922871206690900) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 15101305037) (lf 85771235573788) (lf 1080990361923141676)) (node (node (lf 136902151184565) (lf 2056328) (lf 136902151184565) (lf 136902151184565)) (lf 15503777959) (lf 864774695634288664) (lf 100061329965110))) (node (node (node (lf 10134659219) (lf 1117009263874179130) (lf 10134659219) (lf 10134659219)) (node (lf 58829979623499) (lf 8781532989073698357310) (lf 58829979623499) (lf 58829979623499)) (lf 2007253) (lf 85767678918684)) (node (node (lf 14966841503) (lf 981901273039798344) (lf 14966841503) (lf 14966841503)) (lf 103367511405016791359471638) (lf 3408215) (lf 918839882200645676)) (node (node (lf 16174817457) (lf 9150666041026793046100) (lf 16174817457) (lf 16174817457)) (lf 140202699612319) (lf 131950724382778) (lf 98960878813236)) (node (node (lf 532509) (lf 138001461477438) (lf 532509) (lf 532509)) (lf 131407546245347) (lf 954846689523990552) (lf 100061330079798))) (node (node (node (lf 117108525670547) (lf 1144042956669141050) (lf 117108525670547) (lf 117108525670547)) (lf 130305886871693) (lf 17114783975) (lf 1080949679992782876)) (node (node (lf 10773132750418740527108) (lf 1008926169741606984) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 66526426865737) (lf 3457383) (lf 126450682888236)) (node (node (lf 101716973625493) (lf 1117024657037197398) (lf 101716973625493) (lf 101716973625493)) (lf 7181492323) (lf 7084252369413516525592) (lf 8855301945472603127860)) (node (node (lf 1144019871287656606) (lf 130854232850542) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1957999) (lf 1080947480969527320) (lf 1035927976699150390))))) (node (node (node (node (node (lf 1335429) (lf 9371954895824997842998) (lf 1335429) (lf 1335429)) (node (lf 106115624272048) (lf 891820487486259268) (lf 106115624272048) (lf 106115624272048)) (lf 132507192090855) (lf 8486529178191163850776)) (node (node (lf 117108257235077) (lf 105558888218688) (lf 117108257235077) (lf 117108257235077)) (lf 1062970472097464460) (lf 25233924214) (lf 8855464061865049227292)) (node (node (lf 15369412773) (lf 1144034160575987784) (lf 15369412773) (lf 15369412773)) (lf 66526963769369) (lf 3408241) (lf 954875276826345516)) (node (node (lf 1098979476296204436) (lf 9150593986731289870426) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15772475619) (lf 83566776385560) (lf 1008905279020531764))) (node (node (node (lf 10000375941) (lf 1008911876090232890) (lf 10000375941) (lf 10000375941)) (node (lf 55530236715075) (lf 7453250300183650320406) (lf 55530236715075) (lf 55530236715075)) (lf 9372022478413690945710) (lf 1144000075715149852)) (node (node (lf 1261056275853262868) (lf 8855392024062220468288) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 5839167571) (lf 140203773386943) (lf 1035926877187244076)) (node (node (lf 1368201) (lf 1144046255204073544) (lf 1368201) (lf 1368201)) (lf 122610245066907) (lf 3539321) (lf 136347495612460)) (node (node (lf 106115288719541) (lf 9372063005305799114848) (lf 106115288719541) (lf 106115288719541)) (lf 130307497435301) (lf 810731501582188568) (lf 8265123228703135580212))) (node (node (node (lf 85771370446980) (lf 136347495497786) (lf 85771370446980) (lf 85771370446980)) (node (lf 56630687899719) (lf 7969849217236121141290) (lf 56630687899719) (lf 56630687899719)) (lf 2023635) (lf 1035913683047759900)) (node (node (lf 86322065875085) (lf 9371999937318829768768) (lf 86322065875085) (lf 86322065875085)) (lf 119311307530389) (lf 3359031) (lf 116553870164012)) (node (node (lf 3020251173) (lf 8855419056655101018196) (lf 3020251173) (lf 3020251173)) (lf 1826911) (lf 9328836652) (lf 1144050653250650156)) (node (node (lf 16711688377) (lf 138001461084222) (lf 16711688377) (lf 16711688377)) (lf 1974503) (lf 1053925882802421784) (lf 864791188845625398))) (node (node (node (lf 12013723795) (lf 1026943867054456890) (lf 12013723795) (lf 12013723795)) (node (lf 129206509461699) (lf 8781650082664010203198) (lf 129206509461699) (lf 129206509461699)) (lf 8121147479) (lf 1080949679992668188)) (node (node (lf 15235063971) (lf 1080980466318344264) (lf 15235063971) (lf 15235063971)) (lf 66526426882133) (lf 3440987) (lf 1035933474257109036)) (node (node (lf 3959840787) (lf 1117012562409111638) (lf 3959840787) (lf 3959840787)) (lf 1144037465621381278) (lf 136348770959446) (lf 1008905279020417076)) (node (node (lf 35738356244535) (lf 1441928) (lf 35738356244535) (lf 35738356244535)) (lf 9224444023324234498218) (lf 1080947480969412632) (lf 1053942375476953142)))) (node (node (node (node (lf 1335435) (lf 9150611981338590085174) (lf 1335435) (lf 1335435)) (node (lf 12953518256) (lf 882787999732498454) (lf 12953518256) (lf 12953518256)) (lf 140203907735759) (lf 810733698323677212)) (node (node (lf 117110136348821) (lf 1035933474257174592) (lf 117110136348821) (lf 117110136348821)) (lf 16040714443) (lf 2089211) (lf 9372026939125384740892)) (node (node (lf 1368103) (lf 1080987063388209224) (lf 1368103) (lf 1368103)) (lf 136903762026649) (lf 3359091) (lf 1080976068271767596)) (node (node (lf 11437512784544503578662) (lf 9372026973210245202010) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15772442787) (lf 83568655433752) (lf 918833285802065972))) (node (node (node (lf 13221666949) (lf 1080969471201902650) (lf 13221666949) (lf 13221666949)) (node (lf 55531042086981) (lf 972878684917268506) (lf 55531042086981) (lf 55531042086981)) (lf 974947) (lf 8264952078723155656732)) (node (node (lf 972861642219094152) (lf 1035933474257289280) (lf 972861642219094152) (lf 972861642219094152)) (lf 5839151123) (lf 1148555359906676926) (lf 1144013269854748716)) (node (node (lf 1515685) (lf 1008918473160179788) (lf 1515685) (lf 1515685)) (lf 9224371956933029609626) (lf 3383707) (lf 1117015860944044076)) (node (node (lf 12953526455) (lf 9372063007504822370404) (lf 12953526455) (lf 12953526455)) (lf 61029808136231) (lf 9371756720948718764056) (lf 9371954894725486215220))) (node (node (node (lf 1433739) (lf 1053954470104891450) (lf 1433739) (lf 1433739)) (node (lf 126457663250566) (lf 972885283463430212) (lf 126457663250566) (lf 126457663250566)) (lf 2056371) (lf 1144000075715264540)) (node (node (lf 990878240020267148) (lf 112155958018120) (lf 990878240020267148) (lf 990878240020267148)) (lf 9003002018649834406036) (lf 3391821) (lf 125351036928044)) (node (node (lf 11745452199) (lf 9371954912317672259668) (lf 11745452199) (lf 11745452199)) (lf 69825364451415) (lf 128652189450284) (lf 819754093999734836)) (node (node (lf 11584834533905444192282) (lf 138001058578458) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 2040049) (lf 7822284261949826400280) (lf 8412580088802280210486))) (node (node (node (lf 1220629) (lf 1053967664244621370) (lf 1220629) (lf 1220629)) (lf 8634004080183119200394) (lf 8523800631) (lf 8855355975473992138780)) (node (node (lf 12013887651) (lf 123151745466440) (lf 12013887651) (lf 12013887651)) (lf 53332287348761) (lf 3514795) (lf 1144019866924613676)) (node (node (lf 12282388643) (lf 1117015860944044118) (lf 12282388643) (lf 12282388643)) (lf 15101313244) (lf 1117015862219309152) (lf 1080962874132086836)) (node (node (lf 106115691372719) (lf 101166479376426) (lf 106115691372719) (lf 106115691372719)) (lf 16175177963) (lf 8855355973274968883224) (lf 8265096208204882935862)))) (node (node (node (node (lf 1597603) (lf 9371999931821271629878) (lf 1597603) (lf 1597603)) (node (lf 15235326147) (lf 108864000327750) (lf 15235326147) (lf 15235326147)) (lf 140203773485263) (lf 85766739165212)) (node (node (lf 7822230220957683957892) (lf 1144019866924679232) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 6510190665) (lf 2007277) (lf 864790088797028396)) (node (node (lf 15503515811) (lf 1144039658134208584) (lf 15503515811) (lf 15503515811)) (lf 1117015867454554264) (lf 3506547) (lf 1026937269984591916)) (node (node (lf 105015642841239) (lf 9371972933313251541088) (lf 105015642841239) (lf 105015642841239)) (lf 195719848542244) (lf 1080947480969183256) (lf 8265096207105371308084))) (node (node (node (lf 1368199) (lf 116553870278714) (lf 1368199) (lf 1368199)) (node (lf 117111747289221) (lf 15973417070) (lf 117111747289221) (lf 117111747289221)) (lf 679987) (lf 8855256896282189807644)) (node (node (lf 1269787) (lf 8412697187890150195264) (lf 1269787) (lf 1269787)) (lf 14698569923) (lf 3514795) (lf 918834384642424876)) (node (node (lf 1515657) (lf 9150611993433217990732) (lf 1515657) (lf 1515657)) (lf 14832853197) (lf 3506559) (lf 1080989262411497516)) (node (node (lf 136901614297241) (lf 9150666053121420951658) (lf 136901614297241) (lf 136901614297241)) (lf 15504007367) (lf 8855256894083166552088) (lf 100060390441014))) (node (node (node (lf 1695903) (lf 1026937269984591930) (lf 1695903) (lf 1695903)) (node (lf 5973286983) (lf 1071975470918910040) (lf 5973286983) (lf 5973286983)) (lf 9224480056518695862450) (lf 9371810766343270563868)) (node (node (lf 14966579355) (lf 1053954470104891464) (lf 14966579355) (lf 14966579355)) (lf 52232641372183) (lf 3473749) (lf 136347495383084)) (node (node (lf 16040452263) (lf 9150621005030519259220) (lf 16040452263) (lf 16040452263)) (lf 140202833862863) (lf 1116992772475125814) (lf 8855256909476329340980)) (node (node (lf 483357) (lf 16443179184) (lf 483357) (lf 483357)) (lf 1630363545429098570) (lf 8633941001194523066392) (lf 9150449851752004452406))) (node (node (node (lf 46732801155093) (lf 1053968763756265530) (lf 46732801155093) (lf 46732801155093)) (lf 182524098199620) (lf 17114800375) (lf 9150539909450900865052)) (node (node (lf 55528357404707) (lf 131948912230472) (lf 55528357404707) (lf 55528357404707)) (lf 53332287332425) (lf 3457381) (lf 119852807815212)) (node (node (lf 1387137825643986964) (lf 1080990361923141718) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6913040483) (lf 1144050654123114616) (lf 8265006135112823734324)) (node (node (lf 140200686117023) (lf 111063023550538) (lf 140200686117023) (lf 140200686117023)) (lf 16175177933) (lf 9150539907251877609496) (lf 9371900852629469298742)))) (node (node (node (node (lf 9463472261) (lf 918839882200645690) (lf 9463472261) (lf 9463472261)) (node (lf 14161633475) (lf 828744804740546580) (lf 14161633475) (lf 14161633475)) (lf 9372026984762366017710) (lf 1026906483658686492)) (node (node (lf 819738705199775878) (lf 8265096213702441074752) (lf 819738705199775878) (lf 819738705199775878)) (lf 7584096329) (lf 1720444884563640414) (lf 98961818288172)) (node (node (lf 11879637157) (lf 1080992560946430024) (lf 11879637157) (lf 11879637157)) (lf 1558297154224275530) (lf 3424633) (lf 119852807929900)) (node (node (lf 9076653869361651925142) (lf 9150639026026098540640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15369789637) (lf 7084360455804573614104) (lf 1008905279020646452))) (node (node (node (lf 1269899) (lf 125351037042746) (lf 1269899) (lf 1269899)) (node (lf 954875284410613892) (lf 972878685722574886) (lf 954875284410613892) (lf 954875284410613892)) (lf 2007251) (lf 954848888547131420)) (node (node (lf 711654513434574986) (lf 8486529200181396406336) (lf 711654513434574986) (lf 711654513434574986)) (lf 1531272257522515988) (lf 3227941) (lf 1144014369366392876)) (node (node (lf 95668988559498) (lf 1053958868151484500) (lf 95668988559498) (lf 95668988559498)) (lf 15101304989) (lf 98965375057964) (lf 1144040757645852716)) (node (node (lf 12416622745) (lf 16443113608) (lf 12416622745) (lf 12416622745)) (lf 131407143297191) (lf 83567716024344) (lf 1026920777309962294))) (node (node (node (lf 10403094675) (lf 1144030862041055290) (lf 10403094675) (lf 10403094675)) (node (lf 120410416455883) (lf 8781541996272953114686) (lf 120410416455883) (lf 120410416455883)) (lf 2007221) (lf 1008892084880998428)) (node (node (lf 2617548835) (lf 1008922871206674504) (lf 2617548835) (lf 2617548835)) (lf 103367511432038939215052822) (lf 3424599) (lf 954868679756480556)) (node (node (lf 1466419) (lf 9372026969911710318676) (lf 1466419) (lf 1466419)) (lf 1144037465621479630) (lf 136348770959418) (lf 918833285130829876)) (node (node (lf 434221) (lf 138004682702958) (lf 434221) (lf 434221)) (lf 131407546245323) (lf 83568655663128) (lf 981884780365283382))) (node (node (node (lf 117110136283283) (lf 1117024657037197370) (lf 117110136283283) (lf 117110136283283)) (lf 130305886822541) (lf 17114783927) (lf 1116978477548617756)) (node (node (lf 12148056227) (lf 1035947767908483144) (lf 12148056227) (lf 12148056227)) (lf 48933972287513) (lf 3359083) (lf 128649974579244)) (node (node (lf 1098979476296319140) (lf 1144046255204073558) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 7181459523) (lf 7822122132363240767512) (lf 918833285130944564)) (node (node (lf 1144019871287591070) (lf 882809989696618558) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 62129856929895) (lf 1116976278525362200) (lf 1144014369366655030))))))
set_option maxRecDepth 524288 in
private def p18197 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x83a055c0ab01952b9e0dc818695cb110c2814ae3888612221edc37907b50c8e1548322959705445654ae1868a016c56fc03d01992b7619b832a95b70e1c1f24ad9867e034256bc06b017d276e1f889da818302fc060806d01452b5606c809c93a30e3c4e84ad38682117424d4ad18686126a519c21d0436115a4f5ca33026a27aa207c40f09192b3e0b4817e959b0fcc1984ac9882e1232561c40907d12b0606e81f895530fdc24d4a8581ba2a1204cc093013201840bf4aa1884a108c1c383309523017401a41998a1a090a0cbc199032e115a542c15915092776148824e93b70e0419849d980ba0272297c291049514ae1a082ce8a53116424d452182b2109228bc51703f114661a0849a8047008c01d451782b2123228ac3f30935144e009806703020432270c4e10871143e271831e8a1b085c10a8456812b02540d1c3430199066e0cd8449034513d6290851289bf148426f44ef8a4213d2267c52b099d12fe28c84be89d713bc27544e189de138226cc4ef09b11416286850489fb143427e44f78a1a13da258c52f096113fe29784fe800314a400044398a2e10e2259c515087112c62878438800312cc00044af86862a821f3c041152109b6021826c809700f4025418388be060a0c2c45f030909be021826e84e7010c139411d89220f9a01bc037023904fe020813e828301040a040e9808203a2256c48f096112ae24784ae8953123c255448d891e12a21f5c48f09590b3e22e82ce865b124c196433189220faa197c493065d0cae24983308147124c1954035806a028a024c03d0091011e01e8046813b00d404e43a988b60ea216ac45d05a90b4622e82d0859b117416642d388ba0b4a1f4c49107d10fb624883ec87cb12441f2418188be06020c3c45f030d05fe22f817e849b116424640bf807e02fa061c03f018500e601c824c849f00e4127428b84320a2a4eac3f9093527461c68018939f017404fc035013d028601a80a0939b007c01d42518072094238fc34d0e3d272e14883c0807700cc01d49bd958204d44de487d82b6016a43dc3b10a2213ea138c04304e1050e0208142902f057410645118a56144421c474382962b2a3a0c03501b602720a2c0410289147e0e8876c899b14ac26644e5807a2b0a269c52b09c9110e290851e834b14ac26940c5834a1d0443d887d018a276a101c137138d03160628203102e113c221819f035e1d0a101c2030e85205e1068491102d1d0e24784910da61d0c0f486e890fb21ec3a081a513a2123c248887d0da61d0c0f486e9035e082243ec87d13a1205e40b882c90fb123c24889cd0da521ee4ec8741834a113c221848f092221ec554887d1396031456680d5159207fc0d0815d02361d0420f89d50e7521f624784910e8521ee43e89d110f6113c221848f09221d0c0f481ed0dd21af40d78123033927363a181ed0d79205e2478491102e079c0f688c6902f123c248881703d21f4a43ec133018a21ec2278443091e12440cf87430d7a07b44ee487b89221b4a0d2c44f0886123c24881d510fa06944e68aa91396031456680d5159207fc0d0815d023621ec43b841f13a927360d281d5139a04cc4e7411f823e06724e6c87d089e110c24880c50266067c3e1820b159e20b20d2c1d510fa113c221849113b227340628ad113b6083441681eb0f8604940d24ad1818a21f42278443092208240cf882d0f862b3e0f589dc93b3272c55480d515922762251c46d069a128a566c48f15522b2e06a8200818b034c0624aa98296274a4eac40313a914b6297852d15512b2624781ff035e0802563c05704012b1653884f0957b10e455e84f0958700a40234ac1938204dc4ec40c5807e031255fc4050d4d030601f80c094e703545394abd8a5e143a55dc1af041d2ade0208ab6957314c4280c52b0a01031624980c4956f05440a14ab5807e031603280c48a6b04b4107450b8a6a10a425ac4b50a152ace23184bb094129ce24984cb807e031225cc46314e507f6231848683f707f402a81fa81db12e426540eb81d603b422b4ab183ae187a557c2bf096f136424484b70a492ab655184bb897614b2555c46509092aa623184a2898b14ac2624aa788be2a9a25dc4bb0a36122216cc471048e0b62553c16903011b9637281d10d9d06ce23d845903661232552c46309112a8e23784a2898f14bc2634aa18106032a54fc09b03212a7622c81c70919144e289843889ab148426a4a9b891e11dc25544bd896e12f254cc4d109c714bc2714a9789a2136e29784da8723004c00a8390952b026c16d4a93889610f453e4a9182a204fa547c3f3066e099414044ed8a3e14842764a8d85ca2a2e15382bc9513001400a823e86c708641b14a8788be06e40bf43b7891e126a125c0390495039e1db83bb08ad014e02880530031039607280e708ad0a2e01c828b04952a1614a805a9507116423b848c90fb123c248887c950311dc23e83d086c7010c145826c86bf0d8c02b835e94ff042c081801894fb0d1424d40e981d204fa53dc487072e29e628e84f38a5613ca53bc33d093529d612e832294e7121c250851b14e314bc2964a6f94de252c173896c94df0bb417c894094db11a42444a6b85660ad400c4a6986920aac18f48ab91560bb4178888a9157221c18188aa8ff329a43ee83030ff129a617682f10fc124ce14c829f1265) (ReplayFast.packedGroup 6 0x18c63b781d70c612e0e23b83ea96fb0bdc17c82e311f1190e17b82e30bbd18be31781e103a6190a317c76703ae18ba580c1d303c218fa3acc46308d21d623bac77503a21d722b6c33f0ad92ab62378aac95ff036c01a4a4587e62bfa289c05d0a2514de2338b7c877f100429b42d1854e29120e4c1c905a1055e0ab83be95f306e4580454987e22be2036c0d700d9053e040854881d3053c0744b81805204325bfc29502a6016a598c077152d27ae0f989ea95cb2b942444a9196620472050c0a1152202d21b2c29501ba129c1b246818d02075c4324b7d85ce0a9c16e4b7b86760b3a48ec3b5123a0ffc49143b58806100448c4327876a10a2036c06d064d2de6158832c96ef0e2c00c449f88c6127a507c3b9141d107e1f9838d04c60f9220ec41d00b2107a5bac2e905de0bd44a64b73804a00ea2aec46506ee15742434b6596ca121a5b8c34501a12dbe1a082d296db0fe422d8ab9867a0eda25dc2a90579127e25d849e93cf2ae401989e6957304cc55c4b6b867a2aa24fac45105a527ce4f989f496d314b40fe4b67882212a21f1c3e3028129f61fc8a7c93e7094c4f94a0984a628225b2c4b10a352d8e22f8a7c96c3118c24f4b5784ca0f925aac33509352c361bb839496130cdc57d4ab9806627a228cc3f70a3128f619c849a89c32c340bf42d988e2138416c4a1788a2115407946838cf20bb43414a0f85260942506c21304d927ae23f84a8864f0c9c26545718442115a2b6c0cd15b215a602f84ca89d31414274456383e615860d7820a8abb14742798394881b10342adc47d091915661598240836b11ec0da824c8aa708b42a7c3790729153619f836e8a9306ac553454788fe07cc1f5454584560e5229bc34b0a6e10cc21883d71572127a29bc34b0a6e14222a0c22d160d14f624c853b819a032c013804a848b0de412283d68a7305b403f81848a130d2c18f44ef87fe0df41eb43dd861a2c221e9c06f030d0ed6277850885a30c3c1264275844a0b42005c275076a150c0f1853d0aba2d2c2ad8051009e0134005803f05362b842ac43b596aa2bd216bc405145909d65aa8b490a8209d45a582d703aa151c1ee824d076a0f4c2a743dd8a7600f4006800306160c4404985450a7201cc04d8a0c87a70f4c028804f009a11e423b854d084e08042a9840503da294a1dac051009e010c020844508f211dc2a5439d80e62a5a16bc549147909d62a4827514790aee03782be84eb09d40ea854684eb2d545ab83dd068e09d415d856908ee1234126839d06290aee021803f06720cba13ac34716aa11644de8b4900a2013c026800b008600f4008800d0006003c01f80c90416033457080810106080419c8173057611dc2468457076a094411f89eb0ac209d416b8a1684eb09d450745618ac60d242b043dd96ae2d54028804d007a15b41b08a1a873b11644de8043007a0034007803f0686033c24d82c70592023c215828302e6115c1ee839d07f515b601e803f067203322b4c5710ad20d342b6457186920d3c2b84b5783aa2d5a2a0c1d50a8115260ea854896bf07b4595452787de149a5aec43916b7136415e4b5989b210e25a7c3f509350a1e1a282868a970cc41f683ef084915262a085490a8a152c5ab4a3b866628ea2a5c4691696152c17c84890a3a06945ac45498a822d545a48b5d16be2d3c2a4803f0a722d6c29d80b91442026c2a34b5b807a00fc067808f16b52d7e5ae803d007e075c29d8083019d2d761a18b5783ae14ea5aacb5516ae06e45adc1d30a7d2d6601e803f019a032419c806f16a215225abc54316ab07540dc81df0aa92d4e0f684b89477010c01f8353065d288e511818d14752d4615482be969f010c01f8335169d2a7e23a8a9e952f0a9c17482be948b11d404d82e900e60b6c54b82be944f04ec12e8a27148928f60ea8550944f289c0c68a3c812b00f40068003007e02540644b4f85620caa561c4990199149e021804115850e5e1bc839681db06440768526969b04ac1074b4b807a00fc19f80cc969300340268034968f00ac02540ef81de03c422b4b4583762d0e042818688d711ac2504b418526093a59fc0e3027d1cce0ed87328a5b14b428d4b3d86f229ea59dc89503b61c0a59cc39b166f29e42434b3586f20e6238cc8a503b61c62599c429096a148a3aac75503b21f4a598c3ed07e609b21dfc3bf006d2cbe1f9811c80d701ac2654b2d81a6019401a453789d614dc274850508020f5c217849e965704ec2008a48955b07b45564b298296080200fc01f00951d0e3a180ca8ee71dcc0ef86d8964f1d9c0ef86cc8c770cec1b9450b8a16128230ac63b03a2075c0ea86148c772c9c31d81db0c252c9e0ee81e30d812c961bb839696470cfc1b64b21867e0dca0e1c1c3163f02040c04b1d810206fc0c04b1b8676126a58cc33b05992c5e02f80be962b10042504b1383ca082a588c3ef09352c3e0e4824c848b0e542778502847b08f40048244961b114c1d44b0b8922126a584c33505620b3a583c1a509e60e5421982bc960b0ac41694b038376061a57fc33708c60e0413280a315fe0f92580c107030d2bfe1fe8347093d2bf611a83a895f7117c24d4af987020f9257bc33704ca028a276c4ed09112bd60ae820e95e714742444af1811a0b4a1c1c38507060062577c2b101452bb6047818495d7020c1674ae9838a)) (q (ReplayFast.packedGroup 6 0x31ae109801898b3316441e82fd10a9316617c8c5898d3077c0e986cc98cf07540e986ae98cb016409f4c6385f21702630c1ed106d087e10f826c8fdf068456a819c8fc31fbc18187e098a7314c3a348819102079c40d4c5f81760cb23f0c7db0fc20be43f540ed88c603b45524c5d83aa076c41947d794fe313c62e436586ca1f5a62ec07b0301316e0f487b695ff2bfc0564bdb97ba2f6a62cc303106d315e0d08c5580d2115a629c9b902762202205c331081604fa628c07b00311ca625d8728989f05ac0b680188a7308cc29c4c4b82de312a626c7030e5e0bdc38d4c4b82e2006229cc08f0a711f5e41881ed0fad259e1a689668a7314e40c2816b0031310e047818697a702ec0654443868e110a4a7cc4317a6253a624c081030d311e1a78838988b07a40f587bc97272e4c3fa489f913e0bf417c888a988724a44b082f7134d2f4e17e82f91225172e0f385ca85f70bec5e94c4182e6115a3e2c82103da1f2a1b2c1eb03d21f120cdc36501b6066a61ec47b18790186030806308ad30fe1a180d0987b05c40ce4c3b8672028a61cc2b90659110e2218b60986f124461ac33f093530ce61a8c3305fe0b943004c35928a17e417988ea985730ac1738c2b06021742619c8fb05d217aa137c2b704dd06d617081b49857227417a85ce985330ac61482ff05d223e2618c5a506121e022f8c2fd061217c2617cc2f05ce0c042c74c2f8e260bd42c6493f927e0bf417388f4927f2394178893e985b2214178889c815f2cb40574c2b928617dc17988e8985317a417285fe8fa71f4c2eb809b1161309e1bc8544984b2cb406543d786f20f5a26fc34f09bd308e5f38484984306e457a4bdf813628aa3becbdf0ef92e26609817e952b10045998aa489bf0aac54a44dd87fe2e2216dc2a708ea026c26f82db016e137406582bb834a0aea60fc1bd04153076117822d11a1306e1ff814698330d0c16745918b220c2437c4b7787122dda60bc23105a53056200814695c70ff4246452d88c614b2299c4a315c614ca609c0ff020a0062608c34704b60c7a607c1c515e930360828184828f10a428384f30a020e5c0a383d894f3121453c8396981313cc0d2839718120afa26fc47509bd302e1fd849a97ff076c2ca44df8136137c190450f8a1e13c2497c34f125d2fb65c18bff06c12f3e0228b708eef2f3c3bb495592aa2fb44d24ac5958a0e5a39ec1df0e7930260378c0781ea0612602c1210341300e07a817e97bf07645ef4c01844a0e623becc010ef925961a5834d12c91c7e1a5871e861f020c18782ce87b30de41ec4c0183be1baa5ffca9b052a2e0a5fec08f01a1137e26f82da97f70a341b04bab83b61c82274c4e907ad147e5d5851e8e6b076c39a4bf983b6164a5ddc22f17752f4e5e988db05de17722fdc5fb11de0ba42f047a58f4a0caa5fbc8b103b61c8a5fac3fd068e2eb25f9c05902a60d842554bf183762c7a5e8c40117a117ee17282ff0bf52f4e17583050be1139e14d8bd289ab139c26a84ba97df0b8c17b88f691270a6c14b889297db0ffc4ce4a8d84522a3225bc469096e12ea5f5c22909752fa60038017047d253e4a7830311d52e4e40282f70fd5227e44f830311091fbe3f782fd0fc12df65f58b7d17262fa25bacbeb16fa2f742fb8b7512852fae5f78bed17d52fbe49e894d05e2237a5f6c2e705fa23ba5f5c91105ca25ba5f4c94305d623a25f3c46308d211944094be5813a066a1c2c38502020ea25f1c29b053e1dfa5f0c28d051e2eb23d6c37d07fe0f623d2c28d06cd1e7e3cf87ad06921e923cfc34d06961e722d3c5a70b520bd43cf4bdf8d56076c3be4129841604a410645a7860e0bb42d347278b320bbc3934bdd860e0bb418185de97b72f6c17a830911dd2f6e2f082f10bf5033e01f803d019d2f6623484670f992f1e1a18bc705992f5e111801897ab01641b04b4f88b62d3a1dfc25d077d2f4e14b870097a32ccc0fe4bcf83be07643714bcd88da128226fc4df09cd2eae0ec8baa979707ac2514bc9869e0d2c4b74bc785a6020c18d4bc5818e0b4a5e1c1df0dcd2f0618188f0977f29e42424bbd83be18621c5c117071603ca59bcb370a9d2eee5ad854e974708b42a98b5b96b613e215ec22f057929a653484848ef32e8c3bc4bb9845e2c1a5dbc1d903be1bba5d4cba909f10ec612382f10912148c27e83b0976b058423984b097670df42028b88976312040d04baf82ba10b255fcabf0d5d2eb623b848c8ae30b9c30e44bf843e15c207ec4bf01f92eae0ef86e8975313641624ba7845e2a2a534c51d09a629a25d2c479078118ae226849a89db075c315436b89da0daa3bacba50ee92bc61a0823715e12b8e2318ae2974b07640e9881c974707443b547778ece07443bb4b8b83a62e2a5d0c34f0f3d2d961be846516c92e7e26c84f895cb11f41e044ef88ca2b942774443888614ca5cec2f905fa24325cdc437057d2e6628e8486972f14742454b958802101448d4955880210144cc4643880210144aa42fb85f6190a5c9c2ed0606236a191c2a90a110af6154832315320af24b5c34f12d52e460f28b68971f2aac1168b8d960e14723bdc4b70589028605080b28a3f147c3bd4b8b83b220824acc3ff12b114b629684889713091c1d84b87845a2a3248fc24b07810ed61da891e970b10045594443888607f2235c40308d5) (ReplayFast.packedGroup 6 0x278a12cc33d06e5095e12c8257141109665058259140d00e62228453089600e2691c08d00fa2dda49ec37705ce24f2603cc070735334e11782f919a528f62498a3c971b2e342454d2183ce2faa68fcbe10841103e1ad840e9a3b123c568493d927a2a2a649c4671925346e1fb8b5497d7059454f4bdf86160b3a5c3c09d036e00d24ddc93d170d26e61868aea936f2ccc24349b585fa2faa4d9c479161d26c617a8bde927b2e7c1ca476d867a0dba354c6a903aa1db246fc8df136610144db48df8802100c4d845fb936a26ec1ff89b88183030419745f38be6016c1ae8cc28be70d6c56445f1882203a41f645df928a0c04300442586620f940a984248bbb177417885f08bbb177417a830111b517762ee82e70bbd0bee17d85fb11be17cc179893c99c300bc670415583a61a6201bc13902aa00da0d6c1ad159d185e0eb86169a3306f468ac17f089209320e4c4770391344e00f80ac823f07cc08f46d783a61b5a1d4c3f107510b8e68982e31a29345e0b2851085c70b8c37a4d158de6344e17b82eb0e253446494891305da23ea0b9c0eb02e52f5e04682c917ad030e23e83570836123205fc1e303ae1b5a051c0bf0186035c0514d0f9466092a686c0070026024a560c1551581342e045807b16ed342601781989a0f10244f54d05837605fa28bc51707d5340e0f381ed112d009e066802701951eb609d87ac830706fc19d8089059e115415982b5030500e651980389a0331143e649a79196269a45ac35511692d5e1f98b5697f7005c09f814502a6107a588c1bf1891279620484a8931f12445884237846e2dba08fc1691932069c08f820893070744444497f869225fa4b1c963069a260a4c2c98512ca263a4f1c0d717f502964fc89e5014a278a67fc38707020f4267ec123041133ee1128bbe99f3090467bc02b01a103b60f6816501360bd40764cf585ce2e9a678c449088e33c2679c1d50ecd309661280ac99e3023c0c280f5199208941cd45bb81ba0d9a2d8c5b10b7607ac0f685bc851f1074212828f066133be1f98ada87530e041d443e382a60f8a63dc33b05a5317e06c803498ab019c62a40338066016a462c2cf15d62c5a43cc17f154e00b404946ed8dda074436b475b8b6607540ed875a9027231443c81e71025204640888c103ce21d2440c8810f9e07b4414488183d607a43df47c1918a07ac0f487c08b97172c35986c103da1bba2e5cc7b0d7e079c36c45bb8b62172c2ec45b18b6216ea1b2c3651101316e0e886c6916b0ce462f45b383b2077c0e986c085030d141404097805e025a2d8c5b10b65217e0f58c5a8fef1fdc42f81e71151219643287ff03ce22d2676c1db03ba185a0c1cc13030533ae0478343019d33a615382e7057d15561fc855499cf06a455341a3807a00fc0d14555868208d41444543867e0eda29fc5430a7e07542aa454383a6077c2a14ce5985e076c61544e984ba13a418f4c7780a20134021803f18ed2f365388bcc99c7013c026800b03f107fe027804d03fd152e028804f008601042a54ce18592090a600c017002a05ca4fac2a5086630046644655868208d44fa8afc8ca7195432b846b0ca52efe5df854e99bf010402189da99bb0d441b74cdb845e153a66cc3c107a1335e17e83010b412af655e839499ab04d41074ac5958a2c52568c45d15a1315e0ce81a101b2315c04e4cd3960e2bca668c4111759333e37388c3027620aa666c6ef0dce11ac3754b5588ba124c5aa4b6186962d82665c30d05a9143e1548379045e0e5412e850e997f154c17e8bbe80c70a5465f405f80be018c1964cc986860b4a663c1a9159d101e2038ada918b231441581ed0fa1331620e8421052a0faa661cc8307d533061a082d4886f10dc16e4cbf82b2108a58dc45d163532f6077813e99770cec1b74cb98266083265bc46908ce1f7265ac00518e132ce3558cb183a61b52638c0150481143600b801502e61432032c06518e132be04f80050075325e1f88c96995b099456e4cab86660d4c1964b31834a2cc2654c1e10d35329e0e986c48a670bb429941ab835632960f9820a9947023c5534ca189220fcc2944c9f820e326264ec26b0145141e28384289937069c5534c99834e2b3a584c493161103c60a1813f01e20f9264bc38102392de6204811c947f0cd45bc418d947e06345284c9584b60f92575c34315d5324e17c836a992307140594c8b88a611140d04c3982be12c20a0c0ef02810c3e1a1830e95fb0fe457e4285867230e20dbc47b036e322a141c28509320a0a0e1cc4f0385323e3e181d50d792e761998b9c991b11dc24681591705322e188824c991305b40c04c87861a2dea642c20b190707dc0fa805a973b0d4c1b74949973a2394181894895470d2c5514c8180aa015c2114adf807e2b7a144c03d00860a22064c0c917932cb40564b9388a611140cf45b183d216c23f0c7e1172514e611d853892cf0ac415a84ca82e305c426548cb9792259c4c348819102232a3ebc79709761e9a26ac10b0fad0c8e26a832298fb0344066807b18f930b60e886948e5f30b417382fd110d1c9e393872e98ff08cc15982d298fb00fc00c4c6b808631aa63dc1eb03d21ac263cc1d10da130e605e8c3898ef0d9c19741498292053408e4c75829204fa639c1e5097131c6069809c98df074436c40e381c60512636c0d50995))) (q (q (ReplayFast.packedGroup 6 0x7360e88834836b03a40da8245078e34f460e8d3d06c6087c47288e911c6119415e89eb0fb605940e642bd91ca0de412e83fd07ae140c15e83db09d1087e18f892106f20aa4117854f043e13c4230847f096205943f5431f85520e1c5dd821f05ce11fc18f88f2870f08bc48c893d11e90d8e1f78409175d0c7e117837708ca24f455e81650fb909160da849701d20f1c122822f063e2254447893d110d0c7e0e881b4848b10f40dac0e9107e20dc41d8847045e0aa46bd81b5108609741c38841081a357c1a384bb15320c7a0dac8371a0e357c25b87b681d335cc07481b506c609146b643db89ea0d1c0b285470fb509160da83db08220914074888d06c5104607481b506c6075437f43db81d206d469e8363908620fc41b883b048b08bc12e850f17ea09120dac0e9036a234446c883511ae233446982a906f207440e988830efe34943ec84691a2e2e62192c16516c906d607481b5106e237447288e111d2074444281d30f0234943ed816508d207360e682bd8556236a0e6c37904ba12cc21c850509d60f6c0e68a74843f0974117821e836b03a40da8d3d045e0af448289010a9e13e426c8cf511d90af607483d1036a34f40ea822f08fa1bfc12e821f8a1e2b8c12241b5908620fc41d88470552357c5dd40e9891e06d421f844708a2115410f83b7057a334420885f101d228cc148891e857b35cc10f82bd111a087c15e81b5054a0c9411783631b06360447f82e116b62c321b1cd8313050c9610f8d3d057b20fc15e8836843f06d422a8451088e10fc24783d10822087c2f883c1146614ba10fc451088e087c1b1832500b2015c57284ad023634ca2adcbb9172d138e1738838876f111c10f832515910e1e1178d6a836b06d41e48d731ad206d429482bd045e0e1c47f8b0d03a213e444484d91b020b8454588ec870f06d46c18528857b08bc41d8841161a13e426c84bb05c236046bd41b5836a12641e88387082222041b18ae5024a046c091855a836b123c1db8ac108b211dc5f0826d0442115c0af83c91ae635a46b7825b036a34f411782a91afe360417082bd097602e426b84d109ee138c5868d65063e198c4858473868e15320dac2a9107e21041178377161a2af427c847309b21edc0da84ba95830edc1e8838706c61044572811b024a11f40218c55051a12a46428ac09aef20fc42387b7107a11a4669455b88fa156c254820f1581307646e890511fe307449e88ec876f0edc6bc8d731ade35dc2948d691b0708bc6c14d8583aa1c026c1cd7f1b020b8425d84d709ee2c3442081d50df9360623b8a9c9aff35ec6bec1d503a21b6a6bdc6c303b62072642c9e7190935e61db83d11aef0e1c20883ec9aeb21046b5c93d10710f8621e883e876f123c1db8d6b08b22a6c1f0849a9ae720d46b8c1d50de135ae1db8d6a9adf20ec6b6c1d50ded35ae1e88b6788fa2d9a6b4c837111b075437945299a7a20fa24bc1d1110910f60e8888c876f054424783b7092e2a0465e43b7891e14a41db843d07ca10441e84d67852a0d9a64ec9e71a5e327400c4d6592360a6c46a49d193ce27426b1c35309192e264f38b88987f0cdc28a42ef85de30fa6b0c35306d9357e41c82e7106d3156208855a98a3279c0458c50974b315404e40e9870e0fb40748ba489bb0df426e4d5d809603426adc1bb041535661fc833d15f5355e0dc820e9aab0d1c5914ae3868e2b8a589c307162614b26a9c2a71a2d35460478aed08aa33226a7c08f15da11541674d4d9a9a061216dc34705b526ee116837713750f4e07a83d29a9b11545bd4d4b811e3322582c335160910a61ff84289a9313cc2a749b788ca0ffc4db418d831a28aa6a3c08f199211540c04d4586ee0a9c2388d43845a2af267fc469136d14be23e8cff0822156c29783c09a8302240dd8535160533660908cd88c2f075430b4d3f88360f4269ec1d50df534ee1f2833102a632f20a0c151028134e631e8d3783c61b0a428c851106a0a6c4224851852e0a7c4284d358d9e078c3224d1383c618f25d0c0cb01a22cb468947a786860b523cfc79f17421e9a626c1d30d8d1be637c8c4c9a6712341004325864a0a3410f47ff88ce1ffa698ca6b05a534be15c82b700310da62548368840f06ec1034d2d880229925bfc04116fd2b5e06a8ad697432e843d74d2b86960d2447d42e385c61be617e82f90df134a61c6826b07d9349e14583c091bf126419845e983ae078c363458183c61602177cbdb12220bbc2f442e385c61c522fdc8df0bf534960f981a70415304e22a82b3056a304c5764c3f97b617fc47c830512dd15161bb8544985311fc1a983ea982f343c1e04bf385d60aac1a482d897bf08b45ae4adb90be2122440c41115b5025e5448096902307a42964441910220420a0c4490882113c22a81408c6318c40e981e10c95019e0338c5e8147028c19544a383da128a5e9c3c513291ffe23484630ffd146622e85189323232c4c84931853e0a644984b7980f2021c00c45f1870e17c2483c055120d2bbe19d8bde807310f401c4ab58682305a031c4a700c5282e1f78b7894130cd4577440787de101a069c0d315690b6e17482da88170fbc2054a0788ce0ec248fc479123d18ee186863a93c7020c61f44df88da137a483c1f517e5144e00285128bbb177461448fd86722f4a225c8ed120e0d3447e44458652) (ReplayFast.packedGroup 6 0xf7c1fd42799afe071c01540eb81d201ac046804a80d700ac0748343119e0ac415a80cb00da31b45c1402b81d20d0c015806b00fa13b4075844705622252075ca81091e03a422e8d7f005601ac046808f068613b40668083012a01f4166849b178e08c413c801901d60fac06b84cb06b6092c28184a9041a053402d4503894e0f442818ae487d71e241f5488983e6338c27544ed81d235fc015806b059a023401e88d1088e114419b84ed1112234e65c820a911335fc44484ea89db123469f84ec91a3123c1a1845d0936223613f8bc68be30d6421084aa8a5f31b4265835907d50b365a5854d06ae0d6402d84eb02b60832035c48f0686117424d806b0686111c15882b5111a032a035c343199209fc068402b81d2123c1a1845d09360fec01582b105660edc1e885f10a5d00ae01580e9091e01ac041831b011e234454082cc91a3158c6bf406b86860344468844700d523461a180cb119e0ac415a888c919f0d0c03580d0919b0d0c16782d5056633e244ac0cd111b31b403683ea91130a4425383d1022e2b923c4ca0918d900ae0748a8100550dce56c806b968e3322015c48f0686117424d83fb005601f4046878900d60b1c1b9406b96962744247806b08ad1e261a98d6307be2822035c54d06b201ac2d0c04b019900ae247854d06a60d6401545598f12168417a878280630d0c0478d4f0f4e2dec01885588a1b2eb46468d1f14110b361a1845d059e0b34046850d04811b6e23b8bad191a1b6c28b48818262309243ec45108aa305a015c34308ba126c015896701951f664e68ad88eff0354065402b86860b4c56c80cb04fe00ac63884ca8db7015c210436d868626e4041830d06da01b406546698f02078432d46639a1a061232ec66905ce197232fc9e71a6119664f38b7e8ca3279c69745f393ce304a29cc9e716f1149e4f38d228a1f279c2f9450593ce2f5a0c1c9e70305140e4f38b7689f7279c685438393ce0e0a27ac9e710f913b64f38cc289d7279c64141c393ce070a274c9e718d513564f38c7c896f279c26a44b393ce313a24bc9e70a7111864f38c4a887f279c570443b93ce2a12207c9e714fd016e4f3805a8033279c00c433793ce29aa192c50109f509be096842c845f33b432881e30db5058e1a98cab04de0cba074c325079e03a41178337064a0fdc2478afb02aa058a117c163045e223218fc1c5063108be117861702c508be0748325063e103c206816316fa34f40ea81550e061bc437f86f51a4a08bc1bc82a708ce1ad40b28b5c881f279c19c8527131e10ec2078c8313c910f638186f119ea1bd2206c3530a990c960b1888d02c6185c2068325063e047c074843902c6075469e81550dfe06f46928a830d6a059437a8379054e11d418a84b1189213c407a8396881b10344468162881b103418f832502c610fc0e38a8305c235c4117843d11ee2e9c26b84f7161a0f2448d443d845e0a6c21e84d709ee2c341e4890a887f2454469829b121110f65d3829b11dd0c960b1824502c63614192852902c603a4206831f16fa074c446843f13d60ff421e84671a4a1e0a21fccb703aa121428e8b07044a2a3c35a86ff06f2345c15386f4881b2e74074432582c62234192840d08232364492829b12211036192852902c62df40ea855b0de10c9607483530a52058c0eb83250a9a19a2192c353064a0b841738b230cb90c961a9855b0a9a196218fcd7d02c70c7c1e78162863f058c41f80e9108a06d441b831f106a2c241f98324863f104411783331ac220e41708a8b09ae13dc586831e82c703a40b1840d07ee2c240da440d81d220fc0b18847106e20d421f8837045e211c1a9840d1ae910fe41e8c59039b08bc669842f08622d6c1ca4163908e20fc6bd8163039910f6599848482c7058c0da443986a61db20b1c83702c60a9c41c41cd9af6211441b80e9106a07342a3835308230a6c41e43db97722bca1ecc3010ab5073641f822f108e35dc3db835308d2157459b884118aa210a074c0e9079e073210fc21f0c790f5e6078b74870f1124229816b13ca0f9c505436b83ae19a216dc1d30f1103a66b480e91b0a211208fc345194103a607481cd06d6047c0aac1d502a9047e07481cd1afe0dac0de820b03ee047c30b8345070d047e0de8477023e2a0c0ea86170dee1ad42c58315068a0b6c37a436b907e1b0c1b58d1287a7057c0bf438797e2020403580ca86d70d146508325864a210a16dc2db0a990c963618c1b063f0f2442042bd83a613b210fc1e10eb907366b48d7f01d214a40e6821f048b0754381421f81d235fc29481cd03aa1bdc0e981d501d21a6469282a903aa087c35a816508d21bfc30b83791a2e12c428e84f1090a0e5c61780f51621087e22f82a903ae123c1f98b63157218d432f846905f2121428e84d31a2e0ddc3318881182231520e6c84710760aa40b181b58eba077c36141639a4a1edc23481631086357c0dc8a7907a62aba0b1cd250f6e11a422f848f07e62d8c55c863d18b220f4557848500de01cc28e85bf06d613cc581834701ea3154592884081d3058c1e780e882c703a40da88d1106a23340e68883078e058c15488d311b223541bb8465043e235c12283fd13d60c943ec416382ca058c3ec8d250efd091627a850307b204ec378421f91b2235423288d306ee0aa468387d91a2e147446782e71555)) (q (ReplayFast.packedGroup 6 0x1b3a335c22308c1199664b89db082e09b2330c061012500a6014802d01a119764dc8bc68cb71a9c0ea876a8c7b077c0e986d08bf317e431ac6ab03aa1dba2fcc1df1961177e244851d034a13145cd817686ab0d541b745bf820e331a2dac4830625160e0ec87788a671b9c0ea882a8a63075c415452d83ba076c30f452983ba1a0a289c1d5105114360a786148a0721d40e888c089db17140eb858287332e7c1cc44df83a2076c36844cd8666126a002c0050095130e19c80bb0a7503c607883e889470084169447383b61b320cac169032a027402e818087af02441eb446f861223ea21eccd7186110d62ef82e705ea17e2209c1a10a2621e21f5c547052a27aa0d3c1a719450f861a68c9287af01fc00c439b86a2153216dc1f101390a763b481d50d49079e1fe8c72803706d400d88470392308416d41c9836a2cea0c7c16d031d06d607e81c903ae34e407ecd7f003600ac23980fd036a0b8468887f903ce2f740418aeb119a113428c41e7907a0f5c6a084c2836b0d0c22e898f03ce104c0da8d3d07c205540f68aa50a3629c4551851d068611744c7839b0926075428c829d0de10e6e231890106f20e6c68b43e1954a118c28e890d06f2345c1cd83d783a61e1a1cdc2a50686023c67d82d2836b079c41f883d036a35042df834308ba263c4218aa50a3a13cc047839b10760ac4169822507d62cd21cdc34b03722c4a0f3c34308ba263c0158849122e1fb4491846906f2122428e84f31a2e0e6c04783eb13e903f6239801b1afe0f5c00d8d7f08e6079c1f080fd181e2ab4015846f086a0ce40ba4435955a2a9428d8a710a3a05d4249843d0986128c21a44c38bc203b4477443d834a2bec1fb81d5087a1bca07ec01b1afe11cc1f0881703ca03f2239cd7f00360f841bac375082a0b84253443583a61e0a20ac4730a590f86015884918420e6e0e9878a83cf35fc00d81e70f6d0dd60f2881683cf074c610874a839f09ac1f2418f867e2b645b5801f15fe0dba0bac44b06960d3c477413d99d617ca087c081037e02c207ec83d0a6620e2075c3f716c5006e00d824481c317cc167401b8036185c69c801b82aa079c1a1841308d2023c20a83e1021e075400d82e101d5006e38081ed02ca33ac0478175154a14b45c2851d068e13cc266818f0dee0ac451f8a09199202dc1098225039e0e6c60380e1027a12cc261801b01f9063e1a786f4821f079c209841507c2023c234802b09da0b8455284df0a3a20ec27982b119e233241128b0d07360e5442080f506ea10d40c3810f037203a2087caa50a36131c2348ab30a5a063c1fe8347021e349c50444ed811e0d0c075cd4f0f4e03d407544df80562a9428d84db09da03a46a085bf09be20e2276cc470a590f8641f83e11a8211be2f180ed11e11056015850d10910fae07a8ae683cf05541f581f900560fac222841503ce34e40eb81d50cb6199c33083df03da11bc1ed8b850a0619921f5c3eb0489138e1708b2087d7079c01584e303aa13b4170852907d607b425386f90de514a61708b21129d13b60ea84ed0df61bcc0ea86b50e0207b423183db03aa2e1437f85038926117c61f86f089db00ac38244e388be00ac41f883709c61edc2348849108a0f6c41a849317a230fc42141e783ce185c0f38d38888b21240eb866a882b11143db42bb857614c21f5c2e116421f820f3c24503ce00ac1f5851d0a5210540f285030b6a13b41808c6111d513b60f284ed03da356c2df45b58fb60c046ad85b48a07104c28181ed0a1b07543824503906e21144248bb9106a0d143618c15108612441f98afa882b00ac0f384150a060d1c5b488eb060213b2281c2e116462df2276c2e10bd6253c0dd808101a5129e6aa8b68882b079c01583eb0a3629c4294851d082611a425381d50dee1bcc0dc81a517720aa45a88d1700de0de40c086ff0de2113c20a44a7906e21144248bb9162a20d44218491082b0fcc5b144138f6e075435a40d3867e032c06980b087d7121c0fe84690fd9079e0f3822e87bf197432d436b8826105402d41e786d606fc01581e7162202040df833f0196034c09880ac86d700ac07481fb0bba0c641ef8a5081d303a41b587c683cf2df418981fb03ce0dac52843df826629321b5c0e91a0620720f3c7ed0fd61f1c3db87df0fba0d3c40840e995b6079c42f87ec805700ac1e780e881df03bc0a24245848a211a0fcc36b108d03a60fc815507d635fc01580e91a820f7c0e4444583ae18d21f5c3eb0c2e34e41f5c0e900560fac0aac15503690fae247833b08ba2dac206808f06e6032c22382b50a5d060e186818287bf11742478343011e126c1fb831b11990af60f28bea843f0af410f4279998a12a2015c02b03f3075c69b402b8056072630b863c81d7089459c406b81d601ac54d40eb81ba2f540fc406b88ee129c662805517d900ae6bf802b1b0200ac074834300d60c2c07582c90392033413c8445050509e6074802b0686072406680eb00d601f408f8b8318da0f2428641c981d235fc01581c9139a071c4f440eb80d600ac23b848f01d20d0c22e849b019e2dc4065804504fe09f432f82d30026025603683ea80d735fc0158477153a03a46bf802b039201ac0478095011a01f423b8343091e117424d830b058e03ac0668279041607d41ef8445094e0fec65e89d107d90f7e23b8bad07d6) (ReplayFast.packedGroup 6 0x4f404785c7199208942a785d3117e22b404d837d048e0ec416f843707fa10141a381e509562302156c5b3093a0ab41be861501621194242851d09e6146c09e808f0b8e3324112854f1756091c50383fd080a2fe426d84c7013610dc16f81e5068e12ac28142ad893a18540588465090a0ab428e84f3027a023c2e38cc9044a153c399449d8c2a02c423284850a36131c28f813d011e33241128595093a171e0838496893b157439a42dd88ca121428d84db098e175c3e988b11186091c21b82dd05be0794219834707620ff424e84ab118d16564ba860b1a4221da2c6c80d1012202c16d87fa846f115411b435586660d520c7c14f031d073617c81cc892f125c081cceb0205141667586fe89f3075431444dd8686353a25bc02b122d0ace1598ab488270b1c28243ab82d221e21bdc96711890b6e23884dc859f12dc3c4422783b222942eb8b311161081e0ec81df0d6502c600e85b280cf089c1bd8394803b1ba40dc801d1a82019c24081690236327c6638aa7029e06ac0ce80f500de01fc076819303ca2bd41cb811309f21364674868108c62b12033c0670dd200746a0848301620b6c5be40b180ce1ba4005801d1a82120c5be8c0f0e961de40894067803a1ba46a081b909060b3c58e808116220b6c18980b5016204ac033820685b702040058ae91ab60cfc3a58742859f00743748d410bd1007600e816909021ba40dc81b582360684553805d05b6067200ec6e9003a0b840dc857907562c845ed401d836a1b0400e41b58dd206e416784830af20c64209858d036a0f14323859503aa21844d887be8b2b1c844d886ba8b1b16340ea87bb0b8226c4429458d8e261ae44d8858c8827104c0ea85c710c626c43e144138b2a1af44d88722859f00743748483011e33ac1a18625059e0c6c0478af919d606e43ef8c210fb5007637481b9003a0f14308848102d2046c2098cc68c2300742f4c3c5032601fc0da80ec8af700bc04c41b589060e4c21881b480ff17a431f81d50c35007637481b9090601fc00e831b075615e64e78c89013d0eae1d581e303aa15ec31989b10c810eae1d581d70b0e1b244d886b08757184430e89b10af10076374807f00161d2c00e407f837212040b4811b154e06740d0807f05b5007607687ff090a1474279801d01ea041c1cb8192803b1ba40dc817f02be00741e28192803b1ffc07683ab14f200740f181d5078e193c54a811281db188c0f181d50c9100763ff84850a3a146c3118bbf06f2007428880ed0d62075c30840ed81da075c2c386c70d9103b6309861d0af203b431346238da6075c31146e989061a743de82e10c2a1be40a78b1d08aa2bac37487868f7b1a7430a85d10df2053c58885130d2e03d42348a78886332fc2188ba28f0f1e1c0ed8c5a8dd30bf407e469d8c2a1744360869d05c233942f9c1a3011e17cc60c45bd86f21ba22bec57d03ae16f2360c48102d2046c0d48aa7033a068403d8ad48d3b1a741e28512892f33ac24b469d8f7a121428d84c70a3a1a5c30a8bbf14f20de411280f51aa21fac34e81d510421ba4411469d8d3a1b846a986c08fd718543de8bbf044a29e407a8d5106f2121428d84c70a3a1a5c0ed81d10d3a1b24374c2a7187230222e8c5d10dd2075441645d183b60744369422f8fd608bc18485d08fd7076c0ee857905ea18723dec46708d22f640e887bc8fc3111c43e47df8be62ad437747dd845a08ac42545d185e217423b4c7690db91f163fb87c503d607443dd419988be342460681988ef31f743bc88fb05ce23aa3eecbd1127d1de617882fd12891d86082802f030d1b7e22a8ab5046d1b1e15780de87af09fc56c40e199d6038211bc16b07ae08dc259469d8dbe1b1c3898d210b19141e2008506886f026c21b8a9e8c4b06e422a82b505662e222c1c1d503be1dba258c37f0d3a07543b0437f83be3132156c58317861de20c9cd3503aa2ac2089c1130c960754312411383ae078c36a410b88fa1234105841b1111037e263809b0326037c08984c100020dfc15684b08207023c6a88cc90216040a3edc33f0372082c377801500120fec0258afb14e603323a5c1b90187030c64240b381661d2c62f40a1837e356c05080d919211f060828b448e9702d402e80b28a671f0440944df89be14ca232c4650e950d2e4b1834b12d5191e2e281d50b251886323862103ae1b42323c1e303aa191a06acad701aa2c5c0c040e1811e03823dbc1d5104d1dce63387728d871b0c0ea81d30d251bbe3c4810501fe1bba3dac1db05c51e260bf8187011612ca377cc5109660602341cc5d18de1bba14ec68305391a5e34b81db03a21ac234bc7b503aa1aca2d9c5b30eb630b434b47878dbe0754410476983aa207a331c16b0cc51d2e23384690ff9196e31e865a8207040c19b4737822e0cda37fc343011e31fc6a782cf056a103a37bc1c50ded1bee39281e30cf91be60838b108def0d0c0418ba08b0316042c746f383be1afa378c0d706cd145e29780bb06a6145a375c6eb03a2076c36a46eb8dd6075441746e787f22c22372cc8104011b3e1a383708d2b12ec3d540a38666028a307c69503aa075c0e9860e8d2b18a434a81e10c2518a60f181df0c511b0e3a481df0d611aae24181b4831f06fc22f8b1d0102113c0c745138dca076c28946a783b61aea352c73703aa21c2341c1d303be)))) (q (q (q (ReplayFast.packedGroup 6 0xa8e0dd8d19169a26cc54182a3124e239c5ca8bef14ad0a8e0dd89f905ee0bac4a040a9837602a429a8c9881530f2405442a192da26941a78984840f25944bf89848153081c150841d12aa06ec0e580a913f90a86151811284ef0164563424781ba16ec02c8200846f0df41ff847102ca0a9c123887a840f0b8423b83c9040e08dc1e682a1005508de401899912da243c434894b08ea05941be8247054e0b64571887a840f044c1e6829f0055029e2fd80a68397061c2728a10830714d40c341678af6061a087c3b5124501760de8c99193605a423d83ab00ba301204ac2b50129040e43882db10d903f630482db0c0d02be05e8018810f00ac3c540798aaa195457e8079010e0e0a000c69700021742055c4f3034a0e5421982c2811311a41ed40758f0e0be4038c23703a211ca018c45b1479000600080fd0b6601d41708031011202bc37c80708113000407e85b300ea00c40448071000203f42d98075006202ac19e82e10102032c596810e811302ac17084690112059c66040ab85c2120c0558b7d015f022411a8cc081571ed41708469090e146c5388089055e3302018c0fd00ea00042d982e1006202bc055407183ba076c2b88070815707740ed8ced05e21872018c07501fa1ed4018807505c216cc2828614806301d417085b308d203f4243851d000202ac01880af00e213cc0ee8102815f0cfc0408ad9015e032a055c7b505c211a4243851d011202ac2948379039629ea055c2e108d202ac0c184dc82070b9c081866c806302246a68031030703d459e410399b619e2055c469090e146c53882ac80eb18542d980010df203f42d980ab08d2121c28d851d0f0e144c2de8074815716cc07e800101560224081833b061a0b5411a846902cf089459b81830a59040e234808906760c3416a8225166e321c226803106760b546a683a7163500c6296830d006102be00f80ae8157000407e85b3040e185423484870a3a133c67581670206141424b8343015608941198235081e0f2c05e81d1059e09dc0ed825d0d95081e103861485bf120c33982f107bd0b764fb89fd07aa27ba167c85110990abe1128b37055b0ab45e08968855b0bc44848bcb096d09d61bc84f30a220e5c117c15f180503f607e86148397072c07a815f0309072e1bc84f30a22153c152827483072d2c0c140fd800208bc23484870a3a134c27981cb00020ab4157872f01fa10c428942af8002072c23484870a3a13cc2698787055b0cfc4dc8083061a0f7415280cb0f4e02dc112854f116e1b3c19041cb839608bc00042378f6e1b8a117c6f90b65072e23481cb113e121428d851d0b66144c3c385bd1046075437041cb9156072a113c2370301072e113888b03960ab41e5822e855b08d40818776845f22f414c88988397072c45d4227868611740008483040e0f2c113823507f218ac32e40fd890603f2113c22711260a7c44d42279126220a103c513039711a453c8b3701ea08946a885b28003072c67280008397000411782070396000417085f303b607642c242078396162400082e103be167c2f9857c8397000417081cb0be608ba0e5c00106120bd424186f503be15620c5c5a505f216a20b3cd4719d608cc167413d92a624ac2a288e481ef21bc1ed884e814f107452b40678ed207440ed86c480031a5c0338bf7014e1a742328067090a146c26d80010e3203dc5ff8465090a146c26d84c70136348429b8843048e165207bc69d0fa6230c29b82471121029e033848b0a3a1aa4000822680cf1a5c03380a70b661a74536852309fa07440ed80f700ea1bac16d86d081ef1bf44db8700814f0f2c05384690d5632fc28940df997e1aaa053c0010f0d01d60ed81d10d9101c60ee81db0c35019e5ec8001090a147427980670f961f1c2a987cf078a1f1c3e68bd9090a148c27e80f70fa1019e000848317b2121428e831909e6019c37481cb078a1aac038813d113a154c45640718b9e154c2e9406780022f64242851d09e6019c443889d115e154c45683cb136e22ca033c00117b2121428d84db0a4613f403385cf0baa1734153837d16ca091c1d9818b0a6d019e0008bd9090a146c033845f09060c6429284bd09b6131c29184fd013604f4092812f026e27240b38207054e14dc15680a700de01c403a81851056333c22a815f089205b45f580df01de027c51142ad97b2121428e837d048e345c40e42079146229c16d888482cf0f2c04d84850a36136c263851d09e6059c29b8207111e154c45f4207848e1aaa0b3c09b1142228c4428379048e0ec421b82df07fa10140f28347095622a2033c4830632072c09e85cf0baa167c1538066827b27e465789b08223117c61a40fb844a02c609e8d4a80cf0df45da4001816211942428523096a0ab400087e50fce1aac21483cb0fd1000615680b108ca121429184fd05ba1274281800100ce1f3407bc2db07961f52033c2ad093a140c0588465090a148c27e82dd000207643a782db07961d5a000c465090a081c1be852309fa1474279874f0ea21a4c123839700ce03dc07d83b30e9204442608001055e059c2884503855a0b743aa449d855a0b74058875303b21f4216ec61501621194242851d09e604f404785c719920894647854f0d4e1f3a156c615055a1dd42e386aa855b18540588465055a0b742d984850a36136c263851d09e6) (ReplayFast.packedGroup 6 0x3264682816b006e00b40a98c99014200743e081531a0a05b40b58c7501da011c1e884530892115464c83130186356a076c3a909d2276a061cc75001606e4248845f078a030c00d8175165203741b784991a760a2c4f9404782a61f0402381b91a0a05ac63a8c99001612cc0b6845308aa00741e483cd0256307c076816502ea088c4f98267005614820bac23d09d22b320b2c41f07da34a411e8267190a16ec4f980a91435058e5a083ec82a706e429a414b926624ec14b89a2828f0a3c08e414185160ee42a4413b82a604fa081c11d07d2010c4e8403782ba0f1c01b40fd805e090a00ecc21003903b60198277049d03565a082228183256c1148938803b03b422f801d00fe06e40988a87030e113c22484530042198203fc1b913d1007600e81bb19a900b60dd820e803b00b400e81bb0182061c037817f089e2b3c06a820f1ab602846ac814b02820b8407e888906ae0dbc24c84e1044a01fa07ec201015609dc1aa827105b901fe03f848a81ab06ec5678483062602ce059820a80ff14740d282c500fd0306083802d003b120c00e83d0817f28cc0298d0e8157056437240a982ea112c6958912810b24740424037806e0822048c023007602440c340a78592026e11882268127024c18282eb0bfd024e30282f312dd01ce4e68a1880bf081c150405d841e04d44f4404988a6088a019c9dd16822eb2016c033005a0b842ee8d19037a09345418479186610740988049172a27f2024c9fd0802190c20282e512ed00b6024802d03f206e402e8049005a0c6405383c500be05a424081b480bf15e4515807300be250c04d87f480e702a42fb405d8372017202fc0730136017a039c63900e6203a02fc67f00e625ca02ec049005a01743a58d250015017618c83d1020e2be404c802113f100b61e4805f012600b40de805d0af2107448e8a2d123a0f3405580bf0136185c41c40bf8d6a051c3f140ab8bca162c60d85e280bf024c02f802c815316041538ba309d9017e1e483cd00be02a406a83cd054e2e8c0c940a981fa160202fc1bd079201742bc805f0156030404d80a88157107405589591459024e05f807f005a0f241e680930b0203560c9855309e213fc039867b0c3a1eb4320407380e60352049c477037a017410581e5156e0f341e4807f091e00b42bc82a701fa040c5d1858d0f7e202404986ba82070a9c04d8475144a058c081839d0c8a04ec30f410389ae134427e84c717d6040a0b1c379045a28a455e815f033103f61538ba301fa164c30380930b89030642981d70ce502e642b813b0e2d02a63f887bb0d720b6c049c3250f59017e2e081d70afd00b60de805d0af202a405c89270bce199c3f488f711ce0e74039809b05a2134450f8347069e131c481833300be307c04981e5005a0f4c54f40b98152017405c80c10cfa17f403983cd12e203561168ba90aa5030602e80b9037a15e406080d50c6e026c1e4868f083a0b5c34540d580ba02e4060839d09ae13f41e483cd054e2e8c4d689a908da2eca060c2a7079a2e8c30440a9815202fe1e6802a817325044af85f5037a15e43f9809b079202ae20e8643145902a605486fb037a017415380ab017218dc325809b08ea082c0b281e5032213240d28275151a1a1c5b6866e81730a9c02e839d1746134426381bd079a21c440682bd041502ae15385c90b6e059423a8ba30c120f0c5b6860d056a17ba054c1bd00ba15e433a85f50fe6250442d809b041607dc06a8a210172251c1998353087203045f08162809306e40244085972a249a024c31505f628d2019c0a9025608dc0fc8d5b037600cc0d5812b054602ac05f82bb05ca260420081cb13be02146ac804914390aee4b082bf0802277c6ac40bf8376356c0958033054606ac52b8401017e1a42055c1e5059e02ac17289731302154c2008326854704ac0db41ab80c60dc2019c1bb041e356c0a581ab03ee0284005803306ae0dc211bc0a90256356c0f281bb05c208dc15182c3125223e4474840108da0a9c0e582bb09410b0e05482a3046e0b840958d5b03760b0c1e280aa857f0a6449640ab83ca0b3c0f281cb00de02ac5d182bf12e626bc2688401179902ae1538973130208b40558506859f250c4b0840108da142a161c1bb0bf6107451b42a38256356c0dd82a30056211c5b681cb0e062adc042813b0092284a151c1bb035608dc170812b05462db405f82990ce10ad61be822916b90a8e1e882a30ace030a151c2b5054e0a8c31c864d0d1211d40b283791a850a8e5d182a2856b19dc0eb885c855b04ec38d42a383ae21ca11bc12b054506de3a281d510fd04ae0dd820f036e0c4468a812b014102a60dd80a916fa0c4c11b82ad05460ad449488f9122210041a68a5714aa32046b342b596fa0ad44a6896f054e2e8c5e942b5853e0a8a156c31316fa06ec15689110d0a25344b7886b134624cc153820b174603544ca8a2f0dce02e44c342ad855a0a7c12242ad83560c4c5be81bb124a1a3440c897d12ba21fc10582a708ea059406a8a2f0172263415689ab0dce0abe14b893a855b0de45ef423783760c4c5be80a703560ab4488894d133620144b7886b046e268a156c2a3053e07e2151c68d03ae21fa054c1bb0152346454189b3083a2d34151895513f90a8e0dd80a9161e11240c08a8313661074151829f123a02140dd80471439)) (q (ReplayFast.packedGroup 6 0xf340fc810f181507e610a801d009205fc0fc813105ad012622a804883f3072c029815701c203ac6a383cd003a07ec0fc821a81d7007400081fb06ca0f442fd85c70df20c745ba8a6481c30f241c480eb078a08f40708121188508560e582131a8e00740fd8215044235fc04881311892093c16242218396351c00e80e904ae04d4098801f049e285210ac221079a055c1fd81cb0426351c12d801d03f6117c1708a3d042a086e10d82dc8443072c109822102ae014c00e800106ca07ec07585fb14be2974129841082af002400a8011002e014c0e5838d02ae0f940cc8499027e015402c828980960a241b38c9c8513132c06640e181d60f040708449163e0c6a13ac4410f8a14cc0c885b106ee0a9c2388b59152d085622087c50b9603a411681d503b6317403883231049055e0ab8213042a09d40988d1484eb007416b424f98920bea10ac2130396351c10a821b839604c46248314842b084c10b81570792072c6a3801d03f60b740fcc4410f8a03a40c889bb0a65055e109821700a6072c0ab83d083a323240e8887e8387308c28e85130f0e2ee4033415784260e34075cd47003a0f140e480eb19b20f046248127063a095a075c44902fe0c4c16740538396070c10489bd00a60d1456f86ef0422351c13a80eb003a000410d81fb083a0f2415140538396070c104801d03f607e4377800f0082000c0068b4902ae2b7c19c82150002014c1e485730ad615942a8855f144e155a10acadf0082013c14984991542101c12841f98396070c1048017042208746a3821503f20f3c00e800106ca086c0fd8288842b070c10a82930792093a10ac1cb038608446a3821b041200740fd821500020a8e1b28289858605e210ac1c30422085410bc107075108560e183b907a1082602182190ddd070e0e581c3137a03ac10481c30396085410b83c90839085e1e682750ec2026c1218017042e0a8a13ac3f3068a0a240d5c6ef071a2fec0d54215803a07ec10489bd0396070c1a2845f04ce2d8c0008c8106ca09d413f81cb038608241a28adf0dde033400a82150586132a13ac1cb04ea2c7c040845508a6033c11186ee84eb072c6a3831704e908260e18209079e072c02186ef0386082400e8263000207ec22f836505ca2c7c37c8c49089e0b52172c1cb003a070c02186ef04c600041098d4706ca08241fb81fb063a2dd44f08b628413072c00e80430dde098c0008261002a107464082e5079200740fd836504122d8a172c4cb04fa2b0a104c44f138e04c40bf41c384120f3c0e142c3867230ec19582950de10afe22087c50a660644153837707320b02029c6ef00a6013c21341c384120f3416181cb057e059c58f808108aa114c0b5816d061e08f411181c300a6010402780cf11be108a15fc209079a072c15f823d021e2d1c5fe42bf804200740e582bf05af095c6bf42d5839210ac16b810f09350b3e00e80e1059d08260e58209189204c404086f905aa08f45e484ae85ab007416a42d9871a07e2104c01d03960c6c2f989bd16ea0824010801d03f6117c12b8a03047a2a243b0839f047e2fa410a8365020e00040bf8449051d0b0e16181cb003a312402186ef042607ec09882d905bb02446bf42d9803a27cc07442d78262024216ac1c905a304c44f9419183222192167c1c9059304c412b42c38396010c37782c30426351c00e82fb058a08260fd8208858b095c4e6813514290b0e0e580430dde084c15fcd470629064668081ed188a208a0c1c191030509ae1358222857b0d943e280e9056a2f9c3bd417986262df41af817914c50aee22083650f8a0ad411682c509ae136427b8525090a10bc1ca4229845608a44a842b586ca0bf43e24167820a2d0a042c0a9010a299a060c29f02cd02e652d8a47018208ac11480b885470fcc566813b07c908a6114822d126d08ae115822d12590a864998410851f0ea41f884e91a7509d65ba8a50844f07ec04f85dd014a089a138ca61148e0f54532426789221452126c493099908de1b285fb14a5089e2d88a02837712cc5fd81ba841303a4528420789222b4a0fcc3ef08160f920e5c01d0c2906f61278c65014106ee22981ab0965051e09f8146814709ac05141b98416083c19f8b2901ba0dba0dac0a50b7106ae1318acc83330e341f641938f4a0cb20c8c34b13120d244bc4183869626720bcc8cb134e26441a489808043008c01d8021030d05d639c81d510e5059e400886713261cac5af899682cb08ac116870682c70ef409c4091812227fa0a9ca0d084901fe617871b05fe166200ec01d0372060a00ec07f003a0204045803a828703742a640a799d6029c6a3409b99d6023c04d412b842e005400b8bfb02e9038608780e1047903ce1fc8b62817f117c03d808b02f2343c05f8059028603ca087c343068a08f200ec1b90039030e2f385db05361782048c2531401007600e8d41012227a2023c0470c060a642f640a18516058a04cc28b16821522049c9f3005500de01b82ee810b02140874047852e0a7c2f7403797b6024a016c05f12620a7c497401d803a06e466a401d9aae06e4016801d02ba056c0968c990cc6059c0bf8187075211242298c750132002402380a107a2346418a8c1f006e222420b81f706ae34ca050c3c90632095c00d40478516283c1f6403798ea09dc100852106aa2a42016c1b902a6) (ReplayFast.packedGroup 6 0x225c2ec83090072171c45484bb147a22e2006c01d001e0f145f38107090e146c538821708be00bc0c28455089205ac0b6838109220a3c11c84df08d603a414c800c805f007400181c1001e0f145f384870a3629c428e81a5042e08940df806f005e01442e3807b185602145f4809f09be11ac3e28b5105820a9452281d51049027e2e58ccc810b0894274854907fa0af425c405187e2124422f80510596126a028c06f044a0af423585310ca500f600080488073075c32b4021810a09b446f401b916a016a007c0030382003c1e8401580720282008c3f3040d003e0018137001e00f40e5833f000606fc0e0801d08be04cc0978011019e0614227801b0dbe302c19f8014803707ec19f801500020d940104015819e0212008c08f011603f411e812b0632177400081fb06ca2932007c1cb007a003c02880b1000606fc0e0812f08be0614227833f0022302a007c1cb000600740288001038202c40df8125003607ec00a836509f60c644e3817d001e0eec05f4051839602c400181bf0382007409981c90632095c1dc828b19de07ec0288365045227fa028c1fb013e0ad4028409f940630ac0ed807e810b33dc048405183f6280c3e28441045a293a027c31b0be500f6001801d038200f2024c0850dd900f607081c8801f27fc0078a02802b000402780510029008618c85dd1405003e12a8a00801b00340f681eb103d00363dc81e90f91000e0e5800d08be000c0c7800f16d6113c1e78181011e004618c8258801f00340e5833f08be000c4c78011020e063c071801d079e07ec0008365001e023c3ec89f0802300740fd81cb001a0cfc22f8003131e00040c7817f18861154227844916d62d3c1e780ef06ca003e11e81c90632177405c40038396003419f80110dde003c001803d09a9004604f8011001a072c22f810f079a008415b824d01a603040c083fb04c20f5c02440d38412277461d40c1803a004408783cd00de072c040808f018207ec07540c1818208bc0934021821e00340e5802101020c440694021801a043c1e6801d03f600440e5833f00420604068845502be2734577812713e100860e5810f02ae00740fd802100220f34037808f02fe03d406089f082af072c0878021011e0f34008809f083a00740fd815f043a049e3e284410a6606446a280e8821f004404f841d003a00040fd823681d700844f8409f803a07ec0e5809f0302023c0bf810700222c7c07a806f018204c44f840c18f8a1104074822d021d027e00681cb00a6072c00884530a961bbc004800d067e026c0e5801108a6152c377800902d6057c00e8187188601bc04f83cd037606f413a8021047a07ec16e409f839605b400884530a961bbc004816b08921154248845f051e00441e8409b82f6024606881bb009502160ea81db106100460e58011163e05fc09683c90302023c2ee8319149500460e5800d003a0f141e481c900a60044377800300a233ac010824b0632090c12b401588460052029c33f010222046244011879205b400e81fb0396027c008820904220ef41dc8d470bba0c640c6808500a605ec0988226810b07ec0008365102a2064696881a80a705ac0cc8c750042058a008c16d013e00441e483c508a6112400e81fb001a072c02981870262048466c808500023204048809b0fbe177418c818d0369026e22f83fb049902460e5816d001a0cfc26580ca810b002400881bb00962b62029c1cb07920f1400e808f00de07ec18c85dd03920aec5284015808207ec2b985510abe15dc2ba8365165500360e580150dde00740d18adf06720d1424c804100060034029810300020244028823f079e0f2410a8251010902462b2856f052e091200ac09b00a600740fd81cb079e0f1c0608015000202440bc813118922dca048c09b01d60fdc0e58017003a014c00a8145000203041e583cf03920f1c0fd8d4702ea055c0db822d0502086452c809109be0ebc0938a40836f256c4ab840512c1055e52e8a49045a055a075c0170396026c00e8053002a051400080c107960f3c0e483c703f603ac11e8c43026205e650284df0ba2101462e874681d700040fd8d4702ea08ac52e8a4318a6137c20285d0802b002400a801707de040c63a842c818300741e583cf03920f1c1b28533088200041f7838d07ca084c6a382b5171e1f1204dc0530182107c04d80eb003a07ec10d8a5282af256c156885c810b014c00e81fb03960d7c0428d47012204c4624831505f60b12075c01d00a6030420f800106ca0f3404d84410a66172c3758c1b0ba1026e06083c503960074029841f000207ec1e481c906ca026c10482111a8e2df41898bfb02ea09c452d822d12b5026e00e81cb00a6030420f800107920d941e281c903f603ac04d821317f606dc5be831304e20a7c4cf40eb87920e240048011002e351c07582230ca205e2075c3c904c205e2070c6eb053e01c2060c1cb00a60384104821102ae00740fc80eb079a0fec00b814508be28f410a80c11afd0876502821b8dd617441ff84de818307ec6a3821b01821a9210dca390fba07540b242158b9631740ea81db0dd601c42e88067077e20920fcc21d002e06f20abc21d003a09241e483c50392055c000814a82af002400a8011002e0f940cc8499027e0154144410f8f8a06442d882e9057d03864de815700a6072c22f80e101d6))) (q (q (ReplayFast.packedGroup 6 0x51a003c3c507960ea45f4838107e2001c04f402587522a245f483f1005e0094076813b008100be241806f010a0fc41d4838107960f141898003012e2a245f481af0272046405a81470a8e1d04017406f87e201bc22d833b161501be1f8849108b630d41c083a919be02141e583c500de07cc614800680df2fa40d7809b013e051c037815b004a04e204ac4470129021604280b980061b0a042c08500060f2c056c5f90142074c0ef8c6905361b12050cbe30145022e00185b2801f14740d2808b0142077c00780b88143077c060408b8a3a06943eb80a1053602b2018c3f10061021604584e30109022e001808b018e074c0ef815501c70a6436240cf83be1b4a058c1df0161031e23484850a46031c04580cf09fa000c35480e301d2029c001825d03aa13bc1e2876a81d3000c3ce878505b60f143d440e38d360a6434c40d983aa1d92045c0cf018e11a4242851d0796000c06c86a9078a022a067cb9d019d038600185f881b3077c65940d385620dca067c0c70796000c2fc80c903a6077c3b98a950da503263548bd10ee5031e1f8808508b630da061c45b07e230da060c72d09ce1c3a05fc1d30d95003e14d800f0e0d02e639487148163074c36940ad8d2a1e62053c69b03aa1d7a052c79917a21e6a051ccf30d4502863c684bb0f2102463c582990f250206040862c810b0f2c00180850c61022e3d887ab0f461d5c1be82ab1a2e1dba042c003043e0a640408bbd0c5902060f18ca880f70a7c4898299126901d6001862f06060552017c0a5005d01c61f88b5480df2a245f4823f0ca2028a003c3f107520e045f48a8900de1064003813f01d901be64b8549027e0164506406b80de0512033c0330e4d01462478aa8809b106420b805a80930c1c63140478602170a01ec0f710b100d61a48c928067164418382ed0b1d0086275820c801b015402b81f70be100264838b3e8007000c1e48008800700240e081cb000605a423d814f19ce06b403d80668007000c0e58345001207041e6801d001a123c5418477006600ac0538b6300420204045807b062a145c066803b04fe27ca010c01d001200341e7845f0006072c1a2826703822a0c0538477030e0604098816d00ea0c5401088fd006a02b2010c06b0db5005e328826115ba031c14340038396011c00b800302d2053c6738cc700f601c40044017891e005c0e580470042117c00483cd079e0fec2a1849b0686021400483cd0396117c2478017079e0fec24d83430a86011c54180b10629005e0e58047004200740288017009a000c0b485bf029e339c663808b00f603fc01e89d101220f3c0244091847a0c540de82c900e21042026c04701220e1c026817e8123028400b80510396011c0108091010b053c04240918396011c04880b182ce0204624813100960322048c0a1002e01440238021010b021404840a1802e008400e83cd0542074200bc1cb008e008400e8017000605a40a78ce7198e01ec024807188f6019e09087ee802f072c023833f002e117c2a1806700f6022c1f8898f00a201c40bf84490a5e1682038c047047a00ac1e8803305a1019e0c08187020a01c2028c1cb008e00746518c431a8e171c00680ff020a00ac02886eb0532019a04fc14700b2054a04dc1150232051a027c04f003102460a5802a811f0cc41f28419167d021618a8a8280eb145c065406f827e0f9c02a8059083201ba038c0cf012101be1b484ac801300740044047803a0704004c0210091001e00480070832105c09f826d066100be02380c2804300bc2df802f0042003424780f3039500860178107003a000410b800d0396171c5f48a890042022c0374021842e041c2e38be907e20e0466f81850892008408e83e70951008622f81850892123c22a8d3b04260f8c20b8a3d004101be07684e9027e10642a44053826227a2028c241196a13a416c404f8ca209aa020c103008227440e78018809b10241f7826e807b01340ff854b013a2e4a017c03d005e0144029804f003a3392029c03d003a1432028cca30395013e01e8169005e072c0a7804f0902046c5d8819d01b20652027c03d02d200bc0bf80f5003a2e5c2798513164a137a01ec00d007a0074000802f08be072c19f8053009e01ba00bc33f06a628ec14286ef002e002464e403d805e007400081cb00a200f41a28adf0355014600e8001005e072c1a1804f811e310c0588ceb03021d8404d402f80a206fc241804f00a20cec0d4800d005e007430a808f016232d4065851708922bb40828d5c805f01440df8483005e013e02781ca805f00740d48001001a117c01740518352007400681bf00a2117c037c0010a261e1c017806719ca156a028c1a9003a144c3c38075171a08b4355403d80e2144c3c381cd00cd00e60928ae4805f0fcc55c400d805e0f2c006402f801a000c0e0801d005e00e41b2800109220fbc0888614807300bc00e81fb001a000c0e080490c2a00041f78203022100be00181c1003a00f400181c1003a01240e5801d007200bc0e5800d078e007428984df0aba03ec0e1403985c217cc03a402f801a072c1f7849116c5003e25d870a801b007400181c1007a0074375801d00060704024801d0d06003400e800f078a2f9c243851b14e2076c2e5846b18f1003600e8003001e0f145f384870a3a069410b83f1044a06fc22f800d1066) (ReplayFast.packedGroup 6 0x1ffc019848501361ffc019807b090901561a2808501950146010802d003e0d14017808301962b2c3bf89e30ffe0804044896706f6056416982e1044a09ec1f48bbf00dd008601682cd004100ae08b83c0804300b4017845d003e00841a2805100aa11f401584a880ab00b4017845d003e0044010800b068a014468e84830126015402b82790842111c25580d7111a0332049c20d002211741a280511a3a13d40ad80b104f209fc01cc447178d0086016801f005e34740fb8089006602cc23e801f005a00bc68e81f7011200cc0598093041e07dc0058d1d0072259c05a80b1004102d61a2827f178900e60fb81f5068a032c21f8527083612341488038816700bc22e802d003e0d14028848b1a3a07dc04481e50022026c03dc06f136e146c263851d1966077c03d8757018e1e8a04dc51b098e18f42d587530f422fac3b54093805a007c0178d1d03ee0e4c05a8205016209fc04d810b052204d4049409b805a007c04d802e81630d145b880cd00fa259c265835b04be30ea04dc45d068a014404bc48307260f42044c3450106278c065827f010b259c5b7402f91a600bc0428205011216d409a80b2811308142418317016228d2042c02f0906083c5748b7509060c5c09b89ec80f714040ef86a90b3a16b43d685aa80e307f4245848708d203ea036c48b1666019e200877280b7062c18083070f2d01261f9826516ae01241b5842480930d1413280bb065d011e06c86a0805f00bc016854d06ae0d6405a8889041900be0238049005e077c0e986d301e61b62017c0490726011c3ac86a901be00ba024c02d003e0fcc549804911a60374100815102b22cba024c54d0059011e016801f00831db41fb8b4b02ba2ebc21d820c806301240238854803f0104016801f05c22c8424181df00621bdc033403185c22c84171402b87fa026a00fc04100b6007c1c9802d006201040368d1d07f61bdc361802b091614740ef851b098e13cc2a2829902c2165c392873d01ee2a7a036c48b0a3a2ee41bf4041814e007c018863507260a64015403180620e4c35580a3052e010402dc1df194d010604281d50d3500c600f839300620fec0168041137a2b42020c02d0a9a0d1c02d815b00820224036801b0009016e574820d172201ea018c02d1696120c038815b164201040448b2900b600141058031063d022606b854c810f0ac400d4005808200142654071805a2d2c574820d03ca15341a380dd16d2080403d815102b20104038832901a634a405e83ed011a0e3c00c407b80f6030200fc39301121174016801f0686263c0438c0f00560f1c5ed86c308d2121428e84f3012e077c07c8c27194d025e3548c27014d02261c98483003e021c1b18c0f00562dd41e386c308d2121428e84f30112077c0b2854f01f1022627986a9012e15043c64087805a303c0ae801f09060e4c19f820d081a0794015808708ba263c59083c705c21194242851d0a3613cc263808901b605840ef80f906f2309c074851081f31cec2a2870c81b71aa4613875f0b462fac3c74089991e309c1cb86b701f21d32043cc0f007b0c64590401f8ee60e4c016803d068611744c7801f0d56021c36183c716a6074c35481d5157d021e0fe851d09e602140ef8089184e1b12042c767052e1d7a00fc085181e0e4c3ff801f090a14741e38086810b0dd4016403d81fa303c06d808507261aac2418b7503fa1b0c28e803d16a60f1c07f403d88c60e4c01e87dd166d03fe27985410cb6101409e40db981e036c1e38be701fd036e016815d041a079460784830632129a042c08501b503f6607815d078e2f9c07f820d03ce03f207fc393010e10d457940fd87de10b207dc80706061fb207bc1e516cd03ce5e886d481df077c076c6a917a218d2012cb61004a1422075c2b116ae2bdc1fe844281d31c2c1558708806700cc0ef85a681b71ebc3cd81cd0f25031e5f5876e818316bc3cd83d90f2501ee0ef807a816b056c005805a816330bc0ef843c814731a405140a580fa104a04fc0030c6900fe01f8c9c810f13cc04381df013d021e3c987b30a8a021a04fc73f0e0a1514388409b8d8633fc2fc401b96960e6c00d4097984e336c3c0408583be0212044c34308ba263c36940858e621c440e6871c80f7166c35f87110e3a0c04044407180e20102021cc01097d00fe01f8043065d00c61a882691411001e003808a804b0ff464a401f803e0bd417885ea803f11bc3004007810a007c4f5847f03e6001c03d8024803f00c4170802d07962c840038085012e007c5ed4097890629bc4a48bd1129d007e0d8808313c6007c05a4031800e0214012803103e611fc4f5807b829a05741e28cc480eb0d0c04680d080e331b4002c0050ad901be05886a8806300b41e58085000602b40d7803080830cfc29d40318416079420a8772805f0294354402d8006183a012cabb0109003e0d8820e800f01bc00383a90476003c5ed80250686020c6ae402580de01d4007c3c5001e02140038491075208cc66f823b08c201bc1f883cb035e00b45688113004a01ec2224025822600942018620805b07cc23f89eb0a8e19940cf80db0cb1009624f805f01520a64016400f80e2001e037848316fa0ea400383cb006201bc1128003001e122a003c3f107520e041e28be90796337c0428007004a0524017847f0a1d00be1f883810292)) (q (ReplayFast.packedGroup 6 0x1b0c32d80a30962013435480a7002e07543b180350ec9005e350869f04ba005a026c04d03a605840ef82a916ca1b4a034c00300c6183c01280ac80cb03342b480d080b30164031c0030ac6007c14e405f803e0176001829c80b3116c02c8a3d005901661fc83a3000d015e1fa8d1d0059011e026804680a301dc2ef404d83be02fa013c495067e111c22a8071009a0254013404d867e2c841638d5c803b00742454033800600cc02687728067015c0168051003e069c051803303be075405382970eb900ce00184f900a2007c0fe851b14e2077c02b81a7014600cc0ea876516c201643548c15080a1dbc1e3865a80b3069c1a0845d131e160c14f875c8067014400f81df00ae069c1a0804d18ee346c0198635182a1aa202bc00300ae077c05181d509620f843b14057809a01560018772809b0134028c0030eb5013e0e98177096201dc0204021838e017200ec04f003a18ec028401d80420bc4173805505be015c00e866880430154010867300ae0074580879480af0774397402185fa008202ac4e300a3000c02882ed0145014600180a306060082027cbdb05c200660018018809b158c00f40418006010200bc467002d01160018b26808300e40ef8586802b0aa400a4033856200cc0758af113a100e62c281d50b3900de0ef807e806702f415c8cac805f337c001849100220f3400281af07960f1401b803307e2040466f8039005e010201cc007007101065be8313146900de66f8005035e0134020403387960f141f88381028e07bc0a4820c800b000c24880050022000c29f4005800a003e5a5802c800b06bc107856103e213d400781ef000600140788295006500162b081f1000612641f98055000a183a007c00f0ac207c400184f5051a00ce2a6860e804b116c2478a7c8043008400187828043074c41c401785da29a2009c45b0025005628e851b09a629c4012401387f229da008c011079a005c00983190031004e00b80110026008419d8014804306bc29a401588b6005200bc1af00220f3418d8037002e04d45254017835e00441e68037063627e200ac9d5000d004e0228011835e32942b081af002a1204009811b03e2004455d84f5002e322c010837119760c62010c2951395005e009801700332c8430740178ac207c404e81af002601a44ec80110632117419d8c7b093632d413f8a10802b00440d780148027004401b831b035e01cc00880370636004a00acaf507a1004e0d789f8802306bc00980110c1d004e0d7847b079206cc22c8315006607c402780190c1e0d0c01d801500a206bc23d81a102be0f3c1e4841d03660c541a1803b0026116400b835f13f6060c054805f146e28c41d6840307fe015c4d0401583e206cc18a81af08f6004c1e4811f00b20f9c09c8015004100ee01d8b730945013e0918aba806706bc01940498ca2291200dc33f010608d466540119642004400d8318808b0f3401f401b80360112008c04f00220122017c381046a0d0403c838502120cdc32f802f0a71016623d8013021a2e0403a405793162fcc4bd40178686329451e801707f5011619f80570089006e248811f003501364f5806f009901465d28391013901062a383eb03e627ac028836080430d0c2b1849100261174031812300ca06840b880210082023467b4033806633f402c4071897e09ca037c35d0a8d018e29e849a80b330f45f2404588f60f2422c820f041600cc09184f50ada0014022854d051a0a444de8c35003209fc02c8c8b0cd6068202cc459170e0e440cb4057841e00cc02accdd09e9012657a820f041600cc0ad80870ada13d4024854d00c60a441e8848102360f042288a930a4e09fc63d4017856200cc5788017032608c4057405199fa066a00dc20f0066056c09180050032006a027c30b036500460088048806707c410540218042130c4ee8367052a010402c803304810126107820b02b607c40438004803311ec22c845108aa315a00bcb0505620cd4578807d0032098400b832b016a0a0a020cb05011a01f44e8804e807f00fc35681d50ee100fe0ef86d680730a844d182af124900ce09f8d28805f08c420f826301a9004e009816f022a1fba015c08b003f000c00f402186720a1401f401f804200bc22e802d003e0d141c98033008200ac112823116420b8467087ff15b2032c242827f016e147461a8d49018900ae0178033005a117400f836d002200e40d18021068a025c02b8049056631ec02a865f00a2111c2288c810055015e61a803b138a04cc4e04049812e00840178033005a007c01c81a30091014612582910a99012622e8495037200440928133025e083455b82770156050c3f08b190092039c600824a8093149c03e83c108920e2c00c80a504fa09842b64039811a2f3a019c01f0066004401740338066205c010807100de1dcc0778cb308022cca019c05700a20794010802f005a068c22e801f068a120c13b82470072149c019898f00921dcc5b4879f03be074c38f86cc8067120c016801f005e01440198039868a032c3bf8967063614aa019c02109061ffc0288033090a14742798057005e00b40d1806f14f2153c07a82250072149c046807d156e117403d80890e6e0212044c12313a502160b9845680f72f1c50b833680af00bc016845d003e0d14133802f003e015c28c815d13a5015e0f280510042) (q (ReplayFast.packedGroup 5 0x1e00b84690036062400380f500a2074c00980150082009c0ec81df00061ddc36e803105361df200ac01708d2122400d818900260074006800b002a009c5db401580160e041f8851b14e2001c08481010006007c01480150eee009e0e2802a803f337c02440178066007405c802f0115004e00e803301860fc4248802d002e006c0fe851d03c2077c0d280270026186400f8028806700b400e801b03a6077c1e580330da900b60068054803700b4001800d00361dca00fc9b50049006e00f801d0036030c00180ec80470bf4012401f8036000c011401d8006001414e401b800a0f2c02e4009819e1aa2002c0050116057455d801e800b007400280031965001600d81d3000a022c00e80090db200ce5e886d2800b006c045801f000a074c01980448037022c00f8003001200743578bd10d52000c002801a80670a7c012401d8116007c004803303be007401a8003000a019c354403583be027a00ec1df013e2ccc00e4027804e0932015c053000d002e00080030906009400580370879002e000800701ea000c00584b1001a00ac23184690de500ae0e980510081002e0068031000618d40058091000600c431a802b152a1aa2015c02700560fc42488003006218d40128299006a30d4040400b801612440158013000600c4011c6350037009414f80a2801700c40018635001a0322000c02d0056001c1d2802b0002001c012812f0262008a000c00100361bdc01280030016010c02386a900720c2403640478086009400d81d303be038a021c03101c1008e4f981410131006e013802b07f2001c0188003004a00f400d8c35004604bc4e24007805600b40188003004a001c01ec0a3053e17e2003c027000e0fe44de8c3480630f2c015c02b00be144a014c003008d009e01381370051009e01389d6805326fc013c133026a270a012c00302a9005e00184b0801b0024045400b8002002603180030012009430740098012018c22d80590006123c003856300160fc41c0808f076e010c072806b0cc9002e2b1800b001a018c003800908b601642478017067600b42a18029004e03940184017801a120c016801700790036001860f001a005e0318007025a2ba2006c00900c6001c0808109002e07cc671803101ea0f2c006403188b6000c2478d1d06860cdc1d383a105a60184620400d80060034245851d006200d605086348063131402781610d85005e0318129000d003602d81d3006100260168063002e001c00483cb08fa0164061833f005200340258064802f018c5b680098006183c0318025000e005c02c8009192e12940944017805a018c034805708fe11f402c8003004a) (ReplayFast.packedGroup 2 0x616cc0108003007e022c002805d00020f2c001803d004900060008007000600641868009001e0042004c007067606bc226803b1389000600080078012001c00b81890036009c5c54009802e062400540078046005c0c4801b001a000c0e980070ee600245e880310bf1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18197 : (runProg 6 (evenMask 217) (s18197,get4 s18197 0) p18197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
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
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h40 h64 h80 h84 h86 h93 h100 h104 h107 h116 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u40 (R u8 (R u7 Z338 7) 8) 40)
  have u4 := (R u40 (R u8 (R u7 Z341 7) 8) 40)
  have u16 := (R u40 (R u8 (R u7 Z343 7) 8) 40)
  have u24 := (R u40 (R u8 (R u7 Z344 7) 8) 40)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s18197 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5488,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1605 u93 93),(R Z6849 u4 4),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2827,(R Z4875 u107 107)⟩,⟨⟨Z478,(R Z5586 u93 93),Z478,Z478⟩,(R Z1971 u104 104),(R u121 Z3059 121),(R Z5028 u107 107)⟩,⟨⟨(R u84 Z894 84),(R Z5683 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2258,Z3803,(R (R Z5255 u86 86) u100 100)⟩,⟨⟨(R Z1337 u94 94),(R Z5816 u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u121 Z2538 121),(R Z4742 u107 107),(R Z5353 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5511 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z1704 65),(R Z7178 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2874,(R Z4932 u86 86)⟩,⟨⟨(R Z544 u107 107),Z5611,(R Z544 u107 107),(R Z544 u107 107)⟩,(R u40 (R u8 Z2049 8) 40),(R (R Z3233 u61 61) u64 64),(R Z5200 u86 86)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5703 u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R (R Z2318 u46 46) u61 61),Z3861,(R (R Z5279 u86 86) u107 107)⟩,⟨⟨Z1391,Z5849,Z1391,Z1391⟩,Z2593,(R Z4787 u100 100),(R Z5385 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5527 u93 93) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1761 u100 100),Z7597,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u121 Z2953 121),(R (R Z4970 u93 93) u107 107)⟩,⟨⟨(R Z649 u93 93),Z5642,(R Z649 u93 93),(R Z649 u93 93)⟩,(R Z2160 u58 58),Z3500,(R (R Z5222 u86 86) u93 93)⟩,⟨⟨(R Z1072 u86 86),(R Z5758 u107 107),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u126 Z2391 126),(R Z4196 u86 86),(R Z5307 u86 86)⟩,⟨⟨(R u84 Z1435 84),(R (R Z5988 u4 4) u24 24),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2665,(R Z4816 u93 93),(R Z5426 u93 93)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R Z5553 u93 93) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1902,Z7783,Z1902,Z1902⟩,Z3018,(R Z4996 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5666 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2242,Z3722,(R (R Z5238 u86 86) u107 107)⟩,⟨⟨(R u57 Z1239 57),Z5788,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2449 u107 107),Z4524,(R Z5330 u93 93)⟩,⟨⟨(R u62 (R u30 Z1519 30) 62),Z6588,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2749,(R Z4842 u100 100),(R Z5447 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5494,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6859 u4 4),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2853,Z4891⟩,⟨⟨Z482,(R Z5590 u100 100),Z482,Z482⟩,Z1975,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5045⟩,⟨⟨(R u84 Z906 84),(R Z5687 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2262,Z3828,(R (R Z5259 u86 86) u107 107)⟩,⟨⟨Z1341,Z5831,Z1341,Z1341⟩,(R u121 Z2547 121),(R Z4771 u86 86),(R Z5361 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5515 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1723,(R Z7249 u28 28),Z1723,Z1723⟩,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R Z4938 u93 93)⟩,⟨⟨Z587,Z5616,Z587,Z587⟩,(R u57 Z2089 57),(R Z3258 u128 128),(R Z5204 u86 86)⟩,⟨⟨(R u84 Z1007 84),(R Z5707 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2336,Z3868,(R Z5285 u86 86)⟩,⟨⟨(R u84 Z1422 84),Z5854,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2611,Z4792,Z5392⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z5531 u93 93) u100 100),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1803,Z7659,Z1803,Z1803⟩,(R u121 Z2957 121),(R Z4975 u93 93)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5650,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z2177,Z3574,(R (R (R Z5226 u86 86) u93 93) u107 107)⟩,⟨⟨(R u71 Z1158 71),Z5770,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2402,(R Z4224 u86 86),(R Z5313 u93 93)⟩,⟨⟨Z1439,(R Z6016 u4 4),Z1439,Z1439⟩,(R u116 (R u84 Z2701 84) 116),(R Z4823 u93 93),Z5432⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5569 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1911,(R u57 Z3022 57),(R Z5000 u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z5670 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2246,Z3738,(R Z5243 u86 86)⟩,⟨⟨(R u121 Z1265 121),(R Z5796 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2453 u107 107),Z4624,(R Z5334 u93 93)⟩,⟨⟨Z1557,(R (R (R (R Z6783 u4 4) u16 16) u28 28) u80 80),Z1557,Z1557⟩,Z2769,(R Z4847 u100 100),(R Z5451 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5498,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z1689 65),(R (R (R (R Z6936 u6 6) u16 16) u28 28) u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2862,(R Z4922 u86 86)⟩,⟨⟨Z486,(R Z5594 u100 100),Z486,Z486⟩,(R u71 Z2021 71),(R u126 (R u121 Z3155 121) 126),Z5056⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5691 u100 100),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,Z2287,Z3835,(R Z5267 u86 86)⟩,⟨⟨(R Z1364 u28 28),Z5837,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2556,(R Z4777 u86 86),Z5365⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5519 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1743,(R (R (R Z7413 u16 16) u28 28) u80 80),Z1743,Z1743⟩,(R u57 Z2940 57),Z4949⟩,⟨⟨(R Z595 u80 80),(R Z5621 u107 107),(R Z595 u80 80),(R Z595 u80 80)⟩,(R u121 Z2115 121),Z3263,(R (R Z5208 u86 86) u93 93)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5725,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2346,Z3882,(R Z5297 u86 86)⟩,⟨⟨Z1426,Z5864,Z1426,Z1426⟩,(R Z2634 u52 52),(R Z4799 u93 93),Z5409⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5539 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1817 u107 107),(R Z7737 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2961 121),(R Z4979 u100 100)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5655 u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,Z2186,Z3707,(R (R Z5230 u86 86) u93 93)⟩,⟨⟨(R u71 Z1169 71),Z5777,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2429,(R Z4248 u86 86),Z5321⟩,⟨⟨(R u62 (R u30 Z1504 30) 62),Z6260,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u116 (R Z2713 u100 100) 116),(R Z4829 u107 107),Z5438⟩⟩,⟨⟨⟨Z444,(R Z5574 u93 93),Z444,Z444⟩,Z1921,(R u57 Z3032 57),Z5010⟩,⟨⟨(R u65 Z856 65),(R (R Z5674 u100 100) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2250,Z3775,(R (R Z5247 u86 86) u100 100)⟩,⟨⟨(R u121 Z1277 121),(R Z5804 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z4672,(R Z5338 u93 93)⟩,⟨⟨Z1585,(R (R Z6839 u4 4) u28 28),Z1585,Z1585⟩,(R u126 Z2803 126),(R Z4859 u107 107),Z5468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5506,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z1698 65),(R (R Z6997 u6 6) u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2866,(R Z4926 u86 86)⟩,⟨⟨Z492,Z5601,Z492,Z492⟩,(R u40 Z2042 40),(R u126 Z3207 126),(R (R Z5196 u86 86) u100 100)⟩,⟨⟨(R u84 Z948 84),(R Z5698 u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R Z2292 u100 100) u107 107),Z3854,(R Z5273 u86 86)⟩,⟨⟨Z1386,Z5844,Z1386,Z1386⟩,(R (R Z2585 u54 54) u58 58),(R Z4782 u86 86),Z5379⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1757,(R (R Z7453 u16 16) u80 80),Z1757,Z1757⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4964⟩,⟨⟨Z609,Z5631,Z609,Z609⟩,(R u121 Z2128 121),Z3339,(R Z5212 u86 86)⟩,⟨⟨(R u84 Z1017 84),Z5748,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u126 Z2384 126),(R Z3984 u86 86),(R Z5301 u86 86)⟩,⟨⟨(R u84 Z1431 84),Z5871,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u116 Z2645 116),Z4811,(R Z5420 u93 93)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5547 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u40 Z1829 40),Z7769,(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4991 u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5661 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2210,Z3713,(R (R Z5234 u86 86) u93 93)⟩,⟨⟨(R u71 Z1175 71),Z5782,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2437,(R Z4380 u93 93),Z5326⟩,⟨⟨(R u62 (R u30 Z1513 30) 62),(R (R Z6496 u24 24) u28 28),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R (R Z2741 u54 54) u61 61),Z4837,(R Z5443 u100 100)⟩⟩,⟨⟨⟨Z470,(R Z5580 u93 93),Z470,Z470⟩,Z1956,(R u121 Z3046 121),(R Z5023 u107 107)⟩,⟨⟨Z882,(R (R Z5678 u100 100) u107 107),Z882,Z882⟩,Z2254,Z3782,(R (R Z5251 u86 86) u100 100)⟩,⟨⟨Z1317,(R Z5810 u107 107),Z1317,Z1317⟩,(R u57 Z2512 57),(R Z4734 u86 86),Z5347⟩,⟨⟨(R Z1600 u93 93),(R (R Z6844 u4 4) u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u126 Z2815 126),Z4867,(R Z5474 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1606,(R Z6852 u4 4),Z1606,Z1606⟩,Z2830,Z4886⟩,⟨⟨Z479,(R Z5587 u100 100),Z479,Z479⟩,(R Z1972 u104 104),Z3071,Z5036⟩,⟨⟨Z899,(R Z5684 u100 100),Z899,Z899⟩,Z2259,Z3805,(R (R Z5256 u86 86) u100 100)⟩,⟨⟨Z1338,Z5818,Z1338,Z1338⟩,(R u121 Z2541 121),Z4745,(R (R Z5354 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5512 u93 93) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1706,Z7203,Z1706,Z1706⟩,Z2875,(R Z4933 u86 86)⟩,⟨⟨(R Z545 u107 107),Z5612,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u40 (R u8 Z2050 8) 40),(R (R Z3234 u61 61) u64 64),(R Z5201 u86 86)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5704 u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R (R Z2320 u46 46) u61 61),Z3862,(R (R Z5281 u86 86) u107 107)⟩,⟨⟨Z1392,Z5850,Z1392,Z1392⟩,(R u116 Z2599 116),Z4788,(R Z5387 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5528 u93 93) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1762 u100 100),Z7652,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2954 121),(R Z4972 u93 93)⟩,⟨⟨(R Z650 u93 93),Z5643,(R Z650 u93 93),(R Z650 u93 93)⟩,(R (R Z2161 u46 46) u58 58),Z3521,(R (R (R Z5223 u86 86) u93 93) u100 100)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R Z5759 u107 107),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,(R u126 Z2393 126),(R (R Z4200 u86 86) u93 93),(R Z5309 u86 86)⟩,⟨⟨Z1436,(R (R Z5990 u4 4) u28 28),Z1436,Z1436⟩,(R u116 Z2694 116),(R Z4819 u93 93),(R Z5427 u93 93)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R (R Z5555 u93 93) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1903,Z7791,Z1903,Z1903⟩,(R u57 Z3019 57),(R Z4997 u100 100)⟩,⟨⟨(R u65 Z843 65),(R Z5667 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2243,Z3733,(R Z5240 u86 86)⟩,⟨⟨(R u57 Z1242 57),(R Z5791 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2450 u107 107),Z4528,(R (R Z5331 u93 93) u107 107)⟩,⟨⟨(R u62 (R u30 Z1520 30) 62),(R (R Z6738 u4 4) u28 28),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2761,(R Z4843 u100 100),(R Z5448 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z6865 u4 4),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,Z2855,Z4894⟩,⟨⟨Z483,(R Z5591 u100 100),Z483,Z483⟩,(R u71 Z2016 71),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z5048⟩,⟨⟨Z910,(R Z5688 u100 100),Z910,Z910⟩,Z2280,Z3829,(R Z5260 u86 86)⟩,⟨⟨Z1355,Z5834,Z1355,Z1355⟩,(R u121 Z2548 121),(R (R Z4772 u86 86) u100 100),(R Z5362 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5516 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1724,(R Z7253 u28 28),Z1724,Z1724⟩,(R u116 Z2905 116),(R Z4940 u100 100)⟩,⟨⟨Z588,(R Z5618 u107 107),Z588,Z588⟩,(R u57 Z2095 57),(R Z3259 u128 128),(R Z5205 u86 86)⟩,⟨⟨(R u84 Z1008 84),Z5713,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z2342,Z3875,(R Z5292 u86 86)⟩,⟨⟨Z1423,Z5860,Z1423,Z1423⟩,Z2613,Z4794,Z5394⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u86 86),(R Z5532 u93 93),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z7693 u24 24) u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u121 Z2958 121),(R Z4976 u93 93)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5652,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z2180,Z3579,(R (R Z5227 u86 86) u93 93)⟩,⟨⟨(R u71 Z1163 71),Z5771,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2404,(R Z4228 u86 86),(R Z5315 u100 100)⟩,⟨⟨Z1443,(R (R Z6236 u16 16) u80 80),Z1443,Z1443⟩,(R u116 (R u84 Z2705 84) 116),(R Z4825 u93 93),Z5433⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5570 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1914,(R u57 Z3029 57),(R Z5001 u100 100)⟩,⟨⟨(R u65 Z851 65),(R Z5671 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2247,Z3739,(R Z5244 u86 86)⟩,⟨⟨(R u121 Z1270 121),(R Z5797 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z4644,(R Z5335 u93 93)⟩,⟨⟨Z1560,(R (R (R Z6787 u4 4) u16 16) u80 80),Z1560,Z1560⟩,Z2770,(R Z4848 u100 100),(R Z5452 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5502,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z1692 65),(R (R Z6972 u6 6) u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2863,(R (R Z4923 u86 86) u93 93)⟩,⟨⟨Z488,(R Z5595 u100 100),Z488,Z488⟩,(R u71 Z2022 71),(R u126 (R u121 Z3156 121) 126),(R Z5193 u86 86)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5692 u100 100),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,(R (R Z2289 u100 100) u107 107),Z3837,(R (R Z5268 u86 86) u107 107)⟩,⟨⟨(R Z1365 u28 28),Z5839,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2560,(R Z4778 u86 86),Z5372⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5520 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1746,(R (R (R Z7438 u16 16) u24 24) u80 80),Z1746,Z1746⟩,(R u57 Z2945 57),(R Z4952 u93 93)⟩,⟨⟨(R Z597 u80 80),(R Z5622 u107 107),(R Z597 u80 80),(R Z597 u80 80)⟩,(R u121 Z2117 121),Z3319,(R Z5209 u86 86)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z5736,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u126 Z2377 126),Z3883,(R Z5298 u86 86)⟩,⟨⟨Z1427,Z5866,Z1427,Z1427⟩,(R Z2637 u52 52),Z4800,Z5411⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5542 u93 93) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u40 Z1819 40),(R Z7740 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R u121 Z2962 121),Z4986⟩,⟨⟨(R u71 Z742 71),(R Z5657 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2187,Z3708,(R (R Z5231 u86 86) u93 93)⟩,⟨⟨(R u71 Z1171 71),Z5779,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2430,(R Z4252 u86 86),Z5322⟩,⟨⟨(R u62 (R u30 Z1507 30) 62),(R (R (R Z6308 u16 16) u24 24) u80 80),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,Z2719,Z4832,Z5439⟩⟩,⟨⟨⟨Z453,(R Z5575 u93 93),Z453,Z453⟩,Z1922,(R u57 Z3033 57),(R Z5012 u107 107)⟩,⟨⟨Z859,(R (R Z5675 u100 100) u107 107),Z859,Z859⟩,Z2251,Z3776,(R (R Z5248 u86 86) u100 100)⟩,⟨⟨(R Z1282 u93 93),(R Z5805 u107 107),(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z4716,(R Z5339 u93 93)⟩,⟨⟨Z1586,(R (R Z6840 u4 4) u28 28),Z1586,Z1586⟩,(R u126 Z2806 126),Z4861,Z5470⟩⟩⟩,⟨⟨⟨⟨Z35,Z5508,Z35,Z35⟩,⟨(R u65 Z1700 65),(R (R Z6998 u6 6) u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2868,(R Z4927 u86 86)⟩,⟨⟨Z503,Z5605,Z503,Z503⟩,(R u40 Z2044 40),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z5197 u86 86)⟩,⟨⟨(R u84 Z952 84),(R Z5699 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R Z2293 u100 100) u107 107),Z3858,(R Z5275 u86 86)⟩,⟨⟨Z1388,Z5845,Z1388,Z1388⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4783 u86 86),Z5381⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z5524 u93 93) u100 100),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1758,Z7489,Z1758,Z1758⟩,(R u121 Z2949 121),(R Z4966 u93 93)⟩,⟨⟨Z629,Z5632,Z629,Z629⟩,(R Z2131 u107 107),Z3341,(R Z5216 u86 86)⟩,⟨⟨Z1032,Z5750,Z1032,Z1032⟩,(R u126 Z2386 126),(R Z4056 u86 86),(R Z5303 u86 86)⟩,⟨⟨Z1432,Z5872,Z1432,Z1432⟩,(R u116 Z2647 116),Z4812,(R Z5421 u93 93)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z5548 u93 93),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1871,Z7772,Z1871,Z1871⟩,(R u126 (R u121 Z2996 121) 126),(R Z4992 u100 100)⟩,⟨⟨(R u71 Z749 71),(R (R Z5663 u100 100) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2212,Z3716,(R (R Z5235 u86 86) u100 100)⟩,⟨⟨(R u84 Z1213 84),Z5784,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2441,(R Z4396 u93 93),(R Z5327 u93 93)⟩,⟨⟨(R u62 (R u30 Z1515 30) 62),(R Z6500 u24 24),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R Z2744 u54 54) u61 61),(R Z4838 u100 100),(R Z5444 u100 100)⟩⟩,⟨⟨⟨Z472,(R Z5581 u93 93),Z472,Z472⟩,Z1957,(R u121 Z3048 121),(R Z5024 u107 107)⟩,⟨⟨Z883,(R (R Z5679 u100 100) u107 107),Z883,Z883⟩,Z2255,Z3786,(R (R Z5252 u86 86) u100 100)⟩,⟨⟨Z1322,(R Z5813 u107 107),Z1322,Z1322⟩,(R u57 Z2515 57),(R Z4737 u93 93),Z5348⟩,⟨⟨(R Z1601 u93 93),(R (R Z6845 u4 4) u28 28),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R Z2821 u86 86),(R Z4869 u107 107),(R Z5475 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5492,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1637,(R Z6855 u4 4),Z1637,Z1637⟩,Z2836,Z4887⟩,⟨⟨Z480,(R Z5588 u100 100),Z480,Z480⟩,(R Z1973 u104 104),(R (R (R Z3092 u52 52) u58 58) u64 64),Z5040⟩,⟨⟨(R u84 Z904 84),(R Z5685 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2260,Z3806,(R (R Z5257 u86 86) u100 100)⟩,⟨⟨(R Z1339 u94 94),Z5820,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u121 Z2542 121),(R Z4768 u86 86),(R Z5355 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5513 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1712,(R Z7228 u28 28),Z1712,Z1712⟩,Z2876,(R Z4934 u86 86)⟩,⟨⟨Z550,Z5613,Z550,Z550⟩,Z2083,Z3255,(R Z5202 u86 86)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5705 u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z2332,Z3863,(R (R Z5282 u86 86) u107 107)⟩,⟨⟨Z1393,Z5851,Z1393,Z1393⟩,(R u116 Z2602 116),Z4789,(R Z5389 u107 107)⟩⟩,⟨⟨⟨Z291,(R (R Z5529 u93 93) u100 100),Z291,Z291⟩,⟨(R Z1764 u100 100),Z7654,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z2955 121),(R Z4973 u93 93)⟩,⟨⟨(R Z651 u93 93),Z5646,(R Z651 u93 93),(R Z651 u93 93)⟩,(R (R Z2162 u46 46) u58 58),Z3564,(R (R Z5224 u86 86) u93 93)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R Z5760 u107 107),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,(R u126 Z2394 126),(R Z4216 u86 86),(R Z5310 u86 86)⟩,⟨⟨(R u84 Z1437 84),(R (R Z5992 u4 4) u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u116 (R u84 Z2696 84) 116),(R Z4820 u93 93),(R Z5429 u93 93)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R (R Z5558 u93 93) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1905,Z7793,Z1905,Z1905⟩,(R u57 Z3020 57),(R Z4998 u100 100)⟩,⟨⟨(R u65 Z845 65),(R Z5668 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2244,Z3735,(R Z5241 u86 86)⟩,⟨⟨(R u57 Z1248 57),(R Z5793 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2451,Z4548,(R Z5332 u93 93)⟩,⟨⟨Z1553,(R (R Z6754 u4 4) u28 28),Z1553,Z1553⟩,Z2766,(R Z4844 u100 100),(R Z5449 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6884 u6 6),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2856,Z4895⟩,⟨⟨Z484,(R Z5592 u100 100),Z484,Z484⟩,(R u71 Z2018 71),(R Z3120 u128 128),Z5054⟩,⟨⟨(R Z915 u86 86),(R Z5689 u100 100),(R Z915 u86 86),(R Z915 u86 86)⟩,Z2281,Z3830,(R Z5264 u86 86)⟩,⟨⟨Z1358,Z5835,Z1358,Z1358⟩,(R u121 Z2550 121),(R Z4774 u86 86),Z5363⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5517 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1726,(R Z7256 u28 28),Z1726,Z1726⟩,(R (R Z2928 u104 104) u128 128),Z4941⟩,⟨⟨(R Z593 u80 80),(R Z5619 u107 107),(R Z593 u80 80),(R Z593 u80 80)⟩,(R u57 Z2097 57),(R Z3260 u128 128),(R Z5206 u86 86)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5715,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z2344,Z3880,(R Z5295 u86 86)⟩,⟨⟨Z1424,Z5861,Z1424,Z1424⟩,Z2626,Z4796,Z5396⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5535 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7701 u24 24),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u121 Z2959 121),(R Z4977 u93 93)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5653 u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,Z2183,Z3591,(R (R Z5228 u86 86) u93 93)⟩,⟨⟨(R u71 Z1165 71),Z5772,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2407,(R Z4236 u86 86),Z5316⟩,⟨⟨(R u30 Z1455 30),(R Z6252 u24 24),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u116 (R u84 Z2707 84) 116),(R Z4826 u100 100),(R Z5434 u107 107)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5572 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1919,(R u57 Z3030 57),(R Z5003 u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R Z5672 u100 100) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2248,Z3760,(R Z5245 u86 86)⟩,⟨⟨(R u121 Z1271 121),(R Z5799 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2503 u80 80) u128 128),Z4648,(R Z5336 u93 93)⟩,⟨⟨Z1566,(R (R (R Z6789 u4 4) u16 16) u80 80),Z1566,Z1566⟩,Z2771,Z4852,(R Z5453 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5504,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z1694 65),(R (R Z6988 u6 6) u24 24),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2864,(R Z4924 u86 86)⟩,⟨⟨Z490,(R Z5596 u100 100),Z490,Z490⟩,(R u71 Z2023 71),(R u126 Z3197 126),(R (R Z5194 u86 86) u93 93)⟩,⟨⟨(R u84 Z945 84),(R Z5695 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R Z2290 u100 100) u107 107),Z3839,(R Z5270 u86 86)⟩,⟨⟨Z1373,Z5841,Z1373,Z1373⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4780 u86 86),(R Z5373 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5521 u93 93) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1755,(R (R (R Z7449 u16 16) u28 28) u80 80),Z1755,Z1755⟩,(R u57 Z2946 57),(R Z4954 u100 100)⟩,⟨⟨(R Z598 u80 80),(R Z5624 u107 107),(R Z598 u80 80),(R Z598 u80 80)⟩,(R u121 Z2119 121),Z3335,(R (R Z5210 u86 86) u100 100)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5737,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u126 Z2380 126),Z3884,(R Z5299 u86 86)⟩,⟨⟨(R u84 Z1429 84),Z5868,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u116 Z2640 116),(R Z4801 u100 100),(R Z5418 u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5544 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1820,(R Z7763 u28 28),Z1820,Z1820⟩,(R u121 Z2963 121),Z4988⟩,⟨⟨(R u71 Z745 71),(R Z5658 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2188,Z3710,(R (R Z5232 u86 86) u93 93)⟩,⟨⟨(R u71 Z1172 71),Z5780,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2431,(R Z4260 u93 93),Z5323⟩,⟨⟨(R u62 (R u30 Z1509 30) 62),(R (R Z6348 u16 16) u80 80),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2735,Z4833,Z5440⟩⟩,⟨⟨⟨Z455,(R Z5576 u93 93),Z455,Z455⟩,(R u40 Z1925 40),(R u57 Z3034 57),Z5018⟩,⟨⟨Z864,(R (R Z5676 u100 100) u107 107),Z864,Z864⟩,Z2252,Z3778,(R (R (R Z5249 u86 86) u100 100) u107 107)⟩,⟨⟨Z1288,(R Z5807 u107 107),Z1288,Z1288⟩,Z2507,Z4724,(R Z5340 u100 100)⟩,⟨⟨Z1588,(R (R Z6841 u4 4) u28 28),Z1588,Z1588⟩,(R u126 Z2809 126),Z4865,Z5471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5509 u93 93) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z1701 65),(R (R Z7000 u6 6) u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2872,(R (R Z4928 u86 86) u107 107)⟩,⟨⟨(R Z541 u107 107),(R Z5608 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,(R u40 (R u8 Z2045 8) 40),Z3231,(R Z5198 u86 86)⟩,⟨⟨Z969,(R Z5701 u100 100),Z969,Z969⟩,(R Z2294 u100 100),Z3859,(R Z5276 u86 86)⟩,⟨⟨Z1389,Z5846,Z1389,Z1389⟩,(R u116 Z2587 116),(R Z4785 u93 93),(R Z5382 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5525 u93 93) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1759 u100 100),Z7572,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u121 Z2951 121),(R (R Z4967 u93 93) u100 100)⟩,⟨⟨Z632,Z5635,Z632,Z632⟩,(R (R Z2157 u46 46) u58 58),Z3437,(R Z5218 u86 86)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5754 u107 107),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,(R u126 Z2388 126),(R Z4068 u93 93),(R Z5304 u86 86)⟩,⟨⟨Z1433,(R (R (R Z5972 u4 4) u16 16) u80 80),Z1433,Z1433⟩,(R u116 Z2649 116),(R Z4813 u93 93),(R (R Z5422 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5549 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1879,Z7775,Z1879,Z1879⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4993 u100 100) u107 107)⟩,⟨⟨(R u71 Z751 71),(R Z5664 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2213,Z3718,(R Z5236 u86 86)⟩,⟨⟨(R u84 Z1226 84),Z5786,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2443,(R Z4412 u93 93),(R (R Z5328 u93 93) u100 100)⟩,⟨⟨(R u62 (R u30 Z1516 30) 62),(R Z6536 u28 28),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2746,(R Z4839 u100 100),(R (R Z5445 u100 100) u107 107)⟩⟩,⟨⟨⟨Z473,(R Z5583 u93 93),Z473,Z473⟩,Z1960,(R u121 Z3055 121),(R Z5026 u107 107)⟩,⟨⟨(R Z885 u20 20),(R Z5680 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,Z2256,Z3789,(R (R Z5253 u86 86) u100 100)⟩,⟨⟨Z1328,(R Z5814 u107 107),Z1328,Z1328⟩,(R u57 Z2518 57),Z4738,Z5349⟩,⟨⟨(R Z1602 u93 93),(R (R Z6847 u4 4) u28 28),(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2825,(R Z4873 u107 107),(R Z5476 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5493,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6856 u4 4),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,Z2852,Z4889⟩,⟨⟨Z481,(R (R Z5589 u100 100) u107 107),Z481,Z481⟩,(R Z1974 u104 104),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5044⟩,⟨⟨(R u84 Z905 84),(R Z5686 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,Z2261,Z3827,(R Z5258 u86 86)⟩,⟨⟨(R Z1340 u94 94),Z5821,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u121 Z2544 121),(R (R Z4770 u86 86) u93 93),(R Z5356 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5514 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1715,Z7232,Z1715,Z1715⟩,Z2877,(R Z4936 u86 86)⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z5614,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,(R u57 Z2086 57),Z3257,(R Z5203 u86 86)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5706 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z2334,Z3864,(R (R Z5283 u86 86) u107 107)⟩,⟨⟨Z1421,Z5852,Z1421,Z1421⟩,Z2605,(R Z4790 u107 107),Z5390⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5530 u93 93) u100 100),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1773,Z7656,Z1773,Z1773⟩,(R u121 Z2956 121),(R Z4974 u93 93)⟩,⟨⟨Z683,Z5649,Z683,Z683⟩,Z2166,Z3572,(R (R Z5225 u86 86) u93 93)⟩,⟨⟨(R u30 Z1081 30),Z5765,(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2401,(R (R Z4220 u86 86) u107 107),(R Z5312 u86 86)⟩,⟨⟨(R u84 Z1438 84),(R Z5996 u4 4),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u116 (R u84 Z2699 84) 116),(R Z4822 u93 93),(R Z5431 u100 100)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5566 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1909,Z7795,Z1909,Z1909⟩,(R u57 Z3021 57),(R Z4999 u100 100)⟩,⟨⟨(R u65 Z847 65),(R Z5669 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2245,Z3737,(R Z5242 u86 86)⟩,⟨⟨(R u57 Z1254 57),(R Z5794 u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2452 u107 107),(R Z4616 u107 107),(R Z5333 u93 93)⟩,⟨⟨Z1554,(R (R (R (R Z6782 u4 4) u16 16) u24 24) u80 80),Z1554,Z1554⟩,Z2767,(R Z4846 u100 100),(R Z5450 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5497,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6909 u6 6),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,Z2859,(R Z4921 u86 86)⟩,⟨⟨Z485,(R Z5593 u100 100),Z485,Z485⟩,(R u71 Z2019 71),(R u126 (R u121 Z3151 121) 126),Z5055⟩,⟨⟨Z917,(R Z5690 u100 100),Z917,Z917⟩,Z2284,Z3833,(R Z5265 u86 86)⟩,⟨⟨(R Z1363 u28 28),Z5836,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2551 121),(R (R Z4775 u86 86) u107 107),(R Z5364 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5518 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1729,(R Z7358 u28 28),Z1729,Z1729⟩,(R u57 Z2939 57),Z4945⟩,⟨⟨(R Z594 u80 80),(R Z5620 u107 107),(R Z594 u80 80),(R Z594 u80 80)⟩,(R u57 Z2099 57),(R Z3261 u128 128),(R Z5207 u86 86)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5718 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2345,Z3881,(R Z5296 u86 86)⟩,⟨⟨(R u84 Z1425 84),Z5862,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2632,Z4798,Z5402⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5538 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z7708 u24 24),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u121 Z2960 121),(R Z4978 u93 93)⟩,⟨⟨(R Z703 u94 94),(R (R Z5654 u100 100) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,Z2185,Z3672,(R (R Z5229 u86 86) u93 93)⟩,⟨⟨(R u71 Z1167 71),Z5773,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2413,(R Z4240 u86 86),(R Z5318 u107 107)⟩,⟨⟨(R Z1473 u61 61),(R Z6256 u28 28),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u116 (R u84 Z2710 84) 116),Z4828,Z5437⟩⟩,⟨⟨⟨Z440,(R Z5573 u93 93),Z440,Z440⟩,Z1920,(R u57 Z3031 57),Z5009⟩,⟨⟨(R u65 Z854 65),(R (R Z5673 u100 100) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2249,Z3763,(R Z5246 u86 86)⟩,⟨⟨(R u121 Z1276 121),(R Z5800 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z4668,(R Z5337 u93 93)⟩,⟨⟨Z1584,(R (R Z6819 u4 4) u28 28),Z1584,Z1584⟩,(R u126 Z2800 126),Z4856,Z5466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5505,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z1695 65),(R (R Z6994 u6 6) u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2865,(R (R Z4925 u86 86) u100 100)⟩,⟨⟨Z491,(R Z5597 u100 100),Z491,Z491⟩,(R u40 Z2041 40),(R u126 Z3204 126),(R Z5195 u86 86)⟩,⟨⟨(R u84 Z947 84),(R Z5697 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,(R Z2291 u107 107),Z3840,(R Z5271 u86 86)⟩,⟨⟨Z1379,Z5842,Z1379,Z1379⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4781 u86 86),Z5375⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5522 u93 93) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1756,(R (R (R Z7452 u16 16) u28 28) u80 80),Z1756,Z1756⟩,(R u57 Z2947 57),Z4963⟩,⟨⟨Z599,Z5626,Z599,Z599⟩,(R u121 Z2126 121),Z3337,(R Z5211 u86 86)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5741,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u126 Z2382 126),Z3885,(R Z5300 u86 86)⟩,⟨⟨Z1430,Z5869,Z1430,Z1430⟩,(R u116 Z2642 116),Z4810,(R (R Z5419 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5545 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u40 Z1823 40),(R Z7765 u28 28),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R u121 Z2964 121),Z4990⟩,⟨⟨(R u71 Z746 71),(R Z5659 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2207,Z3712,(R (R Z5233 u86 86) u93 93)⟩,⟨⟨(R u71 Z1174 71),Z5781,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2435,Z4364,Z5324⟩,⟨⟨(R u62 (R u30 Z1510 30) 62),(R (R Z6494 u24 24) u28 28),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R (R Z2740 u54 54) u61 61),Z4834,Z5441⟩⟩,⟨⟨⟨Z456,(R Z5577 u93 93),Z456,Z456⟩,(R (R (R Z1949 u6 6) u46 46) u54 54),(R u121 Z3045 121),Z5019⟩,⟨⟨Z871,(R (R Z5677 u100 100) u107 107),Z871,Z871⟩,Z2253,Z3780,(R (R Z5250 u86 86) u100 100)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z5808 u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u57 Z2509 57),Z4732,Z5345⟩,⟨⟨Z1589,(R (R Z6842 u4 4) u28 28),Z1589,Z1589⟩,(R u126 Z2812 126),Z4866,Z5472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5510 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z1703 65),(R Z7043 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2873,(R Z4931 u86 86)⟩,⟨⟨(R Z543 u107 107),Z5610,(R Z543 u107 107),(R Z543 u107 107)⟩,(R u40 Z2047 40),(R (R Z3232 u61 61) u64 64),(R (R Z5199 u86 86) u107 107)⟩,⟨⟨(R u84 Z997 84),(R Z5702 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R Z2316 u46 46) u61 61),Z3860,(R (R Z5277 u86 86) u107 107)⟩,⟨⟨Z1390,Z5848,Z1390,Z1390⟩,(R u116 Z2589 116),Z4786,(R Z5383 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5526 u93 93) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1760 u100 100),(R Z7593 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u121 Z2952 121),(R Z4969 u93 93)⟩,⟨⟨(R Z646 u93 93),Z5638,(R Z646 u93 93),(R Z646 u93 93)⟩,(R (R Z2159 u46 46) u58 58),Z3491,(R Z5221 u86 86)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R Z5757 u107 107),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R u126 Z2390 126),(R Z4192 u86 86),(R Z5306 u86 86)⟩,⟨⟨(R u84 Z1434 84),(R (R Z5986 u4 4) u24 24),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2658,(R (R Z4814 u93 93) u100 100),(R Z5425 u93 93)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5550 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1899,Z7781,Z1899,Z1899⟩,(R u126 (R u121 Z2998 121) 126),(R Z4995 u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5665 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2214,Z3719,(R Z5237 u86 86)⟩,⟨⟨Z1235,Z5787,Z1235,Z1235⟩,(R Z2448 u107 107),(R Z4416 u93 93),(R Z5329 u93 93)⟩,⟨⟨(R u62 (R u30 Z1518 30) 62),(R Z6568 u28 28),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2748,(R (R Z4840 u100 100) u107 107),(R Z5446 u100 100)⟩⟩,⟨⟨⟨Z476,(R Z5584 u93 93),Z476,Z476⟩,Z1969,(R u121 Z3057 121),(R Z5027 u107 107)⟩,⟨⟨(R u84 Z892 84),(R Z5682 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2257,Z3801,(R (R Z5254 u86 86) u100 100)⟩,⟨⟨(R Z1336 u94 94),(R Z5815 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u57 Z2524 57),Z4741,(R Z5352 u100 100)⟩,⟨⟨(R Z1603 u93 93),(R Z6848 u4 4),(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2826,(R Z4874 u107 107),(R Z5480 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18197 ok18197)
