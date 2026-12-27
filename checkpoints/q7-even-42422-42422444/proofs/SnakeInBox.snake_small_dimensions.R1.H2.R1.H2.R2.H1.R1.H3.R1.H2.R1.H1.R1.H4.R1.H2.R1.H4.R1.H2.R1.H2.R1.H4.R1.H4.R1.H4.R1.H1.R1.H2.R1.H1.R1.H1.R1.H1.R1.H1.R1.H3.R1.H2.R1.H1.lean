import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s34005 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 6862999529118679597084) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979639883) (lf 1035927976699265078) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880488) (lf 6272559594774731063308) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 1269899) (lf 963864887586111532) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 8043645199630836695080) (lf 3288719399) (lf 3288719399)) (node (lf 7584096337) (lf 8486466149786613104704) (lf 7584096337) (lf 7584096337)) (node (lf 958517) (lf 7453205263087864905748) (lf 958517) (lf 958517))) (node (node (lf 10403094675) (lf 94569274638376) (lf 10403094675) (lf 10403094675)) (node (lf 16376045716) (lf 8633941012189639344172) (lf 16376045716) (lf 16376045716)) (node (lf 5973401685) (lf 1117024657037197412) (lf 5973401685) (lf 5973401685)) (node (lf 3490077) (lf 909815090625413152) (lf 3490077) (lf 3490077))) (node (node (lf 720662262378037388) (lf 136351925076026) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 8043744285419708792884) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 5682272789415183171592) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490125) (lf 7453376411968333201450) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335431) (lf 12483387450) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 7084387479601361141788) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058124478159274122) (lf 8855301948771138011194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177901) (lf 6272586616372495335436) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046280383705464964) (lf 100064618643510) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 1035920280117870632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107603027) (lf 9150620994035402981440) (lf 6107603027) (lf 6107603027)) (node (lf 16712106200) (lf 7674755343157132083220) (lf 16712106200) (lf 16712106200))) (node (node (lf 99516339626117) (lf 100067101294636) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120623145) (lf 8634058105779951190060) (lf 8120623145) (lf 8120623145)) (node (lf 136354006221012) (lf 765696606900404250) (lf 136354006221012) (lf 136354006221012)) (node (lf 3309863) (lf 792724797103849508) (lf 3309863) (lf 3309863))) (node (node (lf 123705863938193) (lf 136353133035596) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 7527109351664846848054) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731139018789) (lf 7305631303900850290696) (lf 57731139018789) (lf 57731139018789)) (node (lf 3375457) (lf 8560226095687728234544) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 1138788) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 9150449837458353291292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323589) (lf 963872581550260282) (lf 130306155323589) (lf 130306155323589)) (node (lf 1657386792662138928) (lf 1044912086343516172) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1695883) (lf 1080980468130512980) (lf 1695883) (lf 1695883)) (node (lf 132504104607913) (lf 8633886968994110799916) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308436063486623812) (lf 9150666036628746534988) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3514795) (lf 7305793441184017317910) (lf 3514795) (lf 3514795))) (node (node (lf 117657878806662) (lf 112162266251316) (lf 117657878806662) (lf 117657878806662)) (node (lf 12550758555) (lf 819754094939258932) (lf 12550758555) (lf 12550758555)) (node (lf 14832853205) (lf 1103492970789290026) (lf 14832853205) (lf 14832853205)) (node (lf 3391797) (lf 936856480001851428) (lf 3391797) (lf 3391797))) (node (node (lf 15235113123) (lf 123159932829786) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 8855301946572114755638) (lf 127008023044291) (lf 127008023044291)) (node (lf 127558852821190) (lf 7969741112153366380552) (lf 127558852821190) (lf 127558852821190)) (node (lf 3391851) (lf 8560262136579375169606) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1630343) (lf 1053928084040663068) (lf 1630343) (lf 1630343)) (node (lf 33538393350181) (lf 7822194198753371848744) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449731147) (lf 8043699256020504772672) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 7969903243938975268876) (lf 974931) (lf 974931))) (node (node (lf 9731940489) (lf 92369446043676) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 7822257251347178405932) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 9150566962934502342742) (lf 1761367) (lf 1761367)) (node (lf 3260687) (lf 7305631313796454940698) (lf 3260687) (lf 3260687))) (node (node (lf 8043618171440365453450) (lf 123157516910646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581239) (lf 8043645206227906461748) (lf 1581239) (lf 1581239)) (node (lf 1794263) (lf 5903588682303826657288) (lf 1794263) (lf 1794263)) (node (lf 3547567) (lf 7453376409769309945894) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952419553286) (lf 131956831289446) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047012361) (lf 8043744286519220420662) (lf 7047012361) (lf 7047012361)) (node (lf 8121032805) (lf 882780301137838088) (lf 8121032805) (lf 8121032805)) (lf 3424627)))) (node (node (node (node (lf 286731) (lf 3383707) (lf 286731) (lf 286731)) (node (lf 2751782921) (lf 810733701544968220) (lf 2751782921) (lf 2751782921)) (node (lf 113813212455107) (lf 8855473083357955145782) (lf 113813212455107) (lf 113813212455107)) (node (lf 13355992209000575549482) (lf 7453151215494289850380) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 42334217805837) (lf 864790088797028359) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 8265060171711282511912) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353743) (lf 8634058116775067467840) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121147495) (lf 792714901499183124) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 105564391079976) (lf 12013723795) (lf 12013723795)) (node (lf 3691307031) (lf 7896125292435443646508) (lf 3691307031) (lf 3691307031)) (node (lf 8120901719) (lf 1103492968507588616) (lf 8120901719) (lf 8120901719)) (node (lf 3277089) (lf 7453277327278972731424) (lf 3277089) (lf 3277089))) (node (node (lf 990879889489035404) (lf 119859653066816) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161600707) (lf 8634058110177997701172) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 7231799291609604079624) (lf 1859683) (lf 1859683)) (node (lf 3473749) (lf 8560199070791429079082) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 12886040640) (lf 1597579) (lf 1597579)) (node (lf 96768366002312) (lf 8264979100320919928860) (lf 96768366002312) (lf 96768366002312)) (node (lf 42336231399437) (lf 8265060181606887161914) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929871) (lf 7674539165976971395084) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 253969) (lf 1080966174479351866) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 9150638995239772962856) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 9150539935839179931724) (lf 14698586323) (lf 14698586323)) (node (lf 1007675) (lf 5903651740395191353366) (lf 1007675) (lf 1007675))) (node (node (lf 810733704834072708) (lf 116559775957036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8120705065) (lf 1080958476085919788) (lf 8120705065) (lf 8120705065)) (node (lf 50033349713947) (lf 1103492970118201376) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 1044926379994693668) (lf 3195179) (lf 3195179))) (node (node (lf 123156108116112) (lf 14227898452) (lf 123156108116112) (lf 123156108116112)) (node (lf 112163408068740) (lf 8264979114614571089974) (lf 112163408068740) (lf 112163408068740)) (node (lf 13134604253569890156580) (lf 765686706262540296) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490145) (lf 8560181070686570725444) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000343173) (lf 16107233392) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649251) (lf 8265123215508996046876) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886822541) (lf 9150566947541339553850) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057856689) (lf 7453250294686092181516) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 927837190414745734) (lf 1053962168901124186) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 8855301943827497320616) (lf 7084369473998944649260) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 121510599237843) (lf 9150548947436481200212) (lf 121510599237843) (lf 121510599237843)) (node (lf 3227913) (lf 8560172038198548529174) (lf 3227913) (lf 3227913))) (node (node (lf 32437673631771) (lf 123157382692916) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124077) (lf 9150404814656219037748) (lf 4094124077) (lf 4094124077)) (node (lf 15101305037) (lf 936856482887630916) (lf 15101305037) (lf 15101305037)) (node (lf 3178809) (lf 936859778536783908) (lf 3178809) (lf 3178809))) (node (node (lf 55528357437477) (lf 131956025983066) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035945575395639430) (lf 8265060179407863906358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 7674611221371986198536) (lf 1908841) (lf 1908841)) (lf 3244399))) (node (node (node (lf 756683911430455428) (lf 819747500486737960) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068316684945203691532) (lf 774711501595705384) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1712335) (lf 9150503900445091135552) (lf 1712335) (lf 1712335)) (node (lf 811091) (lf 7674521155976508391444) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 837764095402262572) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713690646) (lf 9150666042126304673878) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3195157) (lf 909811792090529818) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 131953610063926) (lf 18143888236557) (lf 18143888236557)) (node (lf 1499311) (lf 8633941016587685855284) (lf 1499311) (lf 1499311)) (node (lf 1843297) (lf 6493884492663606050824) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 8560199068592405823526) (lf 3293511) (lf 3293511))) (node (node (lf 100617059377319) (lf 136355548954736) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159877) (lf 8634040096878999814198) (lf 7047159877) (lf 7047159877)) (node (lf 66528037642281) (lf 8560181037701221892104) (lf 66528037642281) (lf 66528037642281)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11275427880) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 7084369465202851627036) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206375243971) (lf 7527136375461634375738) (lf 129206375243971) (lf 129206375243971)) (node (lf 129758144512170) (lf 666609718046916620) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 95118293082253) (lf 963869285364187188) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 954855486690852904) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353681) (lf 8486511185782886891584) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986798647) (lf 6494019607249497178132) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 119858042454056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388631) (lf 8043735273822407524396) (lf 12282388631) (lf 12282388631)) (node (lf 8120967257) (lf 720652914045222924) (lf 8120967257) (lf 8120967257)) (node (lf 3227941) (lf 7969876233336327274528) (lf 3227941) (lf 3227941))) (node (node (lf 1318945) (lf 128655746220096) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 1053941275965554740) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024067) (lf 7969669054559328321544) (lf 6913024067) (lf 6913024067)) (node (lf 3424599) (lf 7453367408067613327408) (lf 3424599) (lf 3424599)))) (node (node (node (lf 7158066364012550996100) (lf 14228217940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044931881915957384) (lf 9150422815860589019164) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1495237412451287052) (lf 7896161328929044070458) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13503521126143666798638) (lf 7231844329804901122060) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 385055) (lf 1008918476045942860) (lf 385055) (lf 385055)) (node (lf 132504104607919) (lf 7084360466799689891884) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134467) (lf 1008918473428697164) (lf 14430134467) (lf 14430134467)) (node (lf 1941725) (lf 792716001010810902) (lf 1941725) (lf 1941725))) (node (node (lf 7822230220957683957892) (lf 11543543852) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 9150638997438796218412) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 1044923082735419424) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326251) (lf 1044928579017981988) (lf 3326251) (lf 3326251))) (node (node (lf 1335331) (lf 136353669906516) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 7527136373262611120182) (lf 1630279) (lf 1630279)) (node (lf 61029808136231) (lf 909801896485879816) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 8560226106682844512324) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221666949) (lf 756690508633669660) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 1116978477548732444) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132620) (lf 1116994970223149114) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506990739632) (lf 7453277316283856453644) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 3288473613) (lf 1053965467436007520) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827363070096) (lf 8043600165833586163756) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 121510599237781) (lf 1008922871475208276) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178765) (lf 7969903249436533407766) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 131953475846196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575901) (lf 8043618184630142189620) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 972886379418288198) (lf 14832738461) (lf 14832738461)) (node (lf 3391803) (lf 1044953867785797668) (lf 3391803) (lf 3391803))) (node (node (lf 55528894275589) (lf 128657893703776) (lf 55528894275589) (lf 55528894275589)) (node (lf 5973270597) (lf 9150503894947532996662) (lf 5973270597) (lf 5973270597)) (node (lf 57731273498665) (lf 7453277314084833198088) (lf 57731273498665) (lf 57731273498665)) (lf 3375473))) (node (node (node (lf 92368641532038) (lf 1080956278874701864) (lf 92368641532038) (lf 92368641532038)) (node (lf 130304007577741) (lf 7822230227550390878248) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 954868680830386240) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 7231817312605183361044) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 117658213859356) (lf 14027071633) (lf 14027071633)) (node (lf 3557187621) (lf 9150422824656682041388) (lf 3557187621) (lf 3557187621)) (node (lf 14564384967) (lf 9150639022727563657306) (lf 14564384967) (lf 14564384967)) (node (lf 3162391) (lf 7453367395972985421850) (lf 3162391) (lf 3162391))) (node (node (lf 10478020867438799962132) (lf 116560715481146) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1441187618913386528) (lf 8265060178308352278580) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 193520556703776) (lf 7674476113383164837896) (lf 193520556703776) (lf 193520556703776)) (node (lf 3457353) (lf 8560262118987189125158) (lf 3457353) (lf 3457353))) (node (node (lf 6715398561535624495238) (lf 6715389547731715719196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5973352457) (lf 981884781036519478) (lf 5973352457) (lf 5973352457)) (node (lf 132506789404841) (lf 7969930263337716285448) (lf 132506789404841) (lf 132506789404841)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 12080734260) (lf 1335429) (lf 1335429)) (node (lf 3288670217) (lf 819740900799725596) (lf 3288670217) (lf 3288670217)) (node (lf 8043708269824413548682) (lf 8265006138411358617658) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177963) (lf 7453160222693544607756) (lf 16175177963) (lf 16175177963))) (node (node (lf 112711552835717) (lf 1080962875944468532) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 8265123222106065813544) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080987069898670224) (lf 1035933474257403968) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121032793) (lf 7453367392674450538516) (lf 8121032793) (lf 8121032793))) (node (node (lf 10182981059645083369476) (lf 128654135607336) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3691421737) (lf 963864884968865836) (lf 3691421737) (lf 3691421737)) (node (lf 136904298930389) (lf 936830094608564244) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 8560199065293870940192) (lf 3162407) (lf 3162407))) (node (node (lf 10625612834976808796176) (lf 119860458373196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6778626117) (lf 8855491096656953032756) (lf 6778626117) (lf 6778626117)) (node (lf 15772442819) (lf 7453178234893030866952) (lf 15772442819) (lf 15772442819)) (node (lf 3440987) (lf 7674737344151785357360) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483101701) (lf 14630871130) (lf 2483101701) (lf 2483101701)) (node (lf 58827831877675) (lf 8265006121918684200988) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 8634031091878768312378) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856913489) (lf 7969714092754625363980) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187975) (lf 963886877818667092) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 8043591158634331406380) (lf 106114751766673) (lf 106114751766673)) (node (lf 8043744303020015894674) (lf 1117004865827799116) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293443) (lf 7453232285785140805654) (lf 3293443) (lf 3293443))) (node (node (lf 10256777044238822162438) (lf 136350985551916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11585104750433446281242) (lf 7822239241346715402292) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14698569883) (lf 891803993939427366) (lf 14698569883) (lf 14698569883)) (node (lf 3178801) (lf 936845484885409828) (lf 3178801) (lf 3178801))) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 8265006136212335362102) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608643271) (lf 7231871349203642138632) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359079) (lf 7969903275824812474438) (lf 3359079) (lf 3359079)))) (node (node (node (lf 581639) (lf 954848892238331932) (lf 581639) (lf 581639)) (node (lf 33538393350187) (lf 9150666010240467468316) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465227) (lf 8855491099955487916090) (lf 5436465227) (lf 5436465227)) (node (lf 958563) (lf 7674728317161321299980) (lf 958563) (lf 958563))) (node (node (lf 5435957257) (lf 1080990363735162982) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 8855256905078282829868) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 9150621005030519259220) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 1044917584304865302) (lf 3293453) (lf 3293453))) (node (node (lf 120409073885339) (lf 112162400469046) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953542839) (lf 8633913994989921583156) (lf 12953542839) (lf 12953542839)) (node (lf 1843419) (lf 1044953869060997208) (lf 1843419) (lf 1843419)) (node (lf 3522875) (lf 7305793449980110340134) (lf 3522875) (lf 3522875))) (node (node (lf 1368103) (lf 15704342628) (lf 1368103) (lf 1368103)) (node (lf 7047094343) (lf 954863183272247350) (lf 7047094343) (lf 7047094343)) (node (lf 7047274537) (lf 7453367386077380771848) (lf 7047274537) (lf 7047274537)) (lf 3482023))) (node (node (node (lf 221195) (lf 864785695515344940) (lf 221195) (lf 221195)) (node (lf 129753983303820) (lf 7527091329569755938856) (lf 129753983303820) (lf 129753983303820)) (node (lf 6510223437) (lf 9150539929242110165056) (lf 6510223437) (lf 6510223437)) (node (lf 134155586912434) (lf 7969687075554907602964) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (node (lf 33538661720085) (lf 8043645201829859950636) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430036119) (lf 1080990361923141732) (lf 14430036119) (lf 14430036119)) (node (lf 3293463) (lf 7969903251635556663322) (lf 3293463) (lf 3293463))) (node (node (lf 88521223348365) (lf 12483067962) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 8265096207105371308084) (lf 4765294659) (lf 4765294659)) (node (lf 15101272273) (lf 7231790284410349322248) (lf 15101272273) (lf 15101272273)) (node (lf 3375437) (lf 8560081977201117233194) (lf 3375437) (lf 3375437))) (node (node (lf 8486322024707295297670) (lf 8486276978811053899804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535097922191368) (lf 1008906378800791606) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1117024664621465768) (lf 5682263784414951669772) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 7084360458003596869660) (lf 3288670247) (lf 3288670247)) (node (lf 58829979607107) (lf 1053942375477182518) (lf 58829979607107) (lf 58829979607107)) (node (lf 1925227) (lf 6493920523659648335884) (lf 1925227) (lf 1925227))) (node (node (lf 1400971) (lf 1116987274916986924) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 864783494143279144) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192721) (lf 8634040102376557953088) (lf 62128917192721) (lf 62128917192721)) (node (lf 2040053) (lf 7674566191972782178324) (lf 2040053) (lf 2040053))) (node (node (lf 12013707411) (lf 98967321215016) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8855301941074556616748) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 9150639029324633423974) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522845) (lf 7305658338692754096160) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489084564) (lf 112163071557696) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161584323) (lf 8486466143189543338036) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 5903633718300100444168) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375445) (lf 7674737340853250474026) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 12885426183) (lf 1597575) (lf 1597575)) (node (lf 128104984289447) (lf 7527109337371195686940) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 9150449853951027707962) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 7231817308207136849932) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046286980976582794) (lf 1080963975456096310) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494582086001678942224) (lf 1080956277062664232) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107619411) (lf 9150639008433912496192) (lf 6107619411) (lf 6107619411)) (node (lf 136905574121688) (lf 909808495971876884) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 117108525670533) (lf 102266124582956) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362510377) (lf 9150566939844758159404) (lf 4362510377) (lf 4362510377)) (node (lf 136354476007638) (lf 909811794976522266) (lf 136354476007638) (lf 136354476007638)) (node (lf 3326247) (lf 891803990382395428) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454621) (lf 117661971955796) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289221) (lf 7822257256844736544822) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604255219359170628) (lf 7453205256490795139080) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3408225) (lf 8560262124484747264048) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 15436144742) (lf 2483200005) (lf 2483200005)) (node (lf 129204361732267) (lf 8043699236229295472668) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724033677) (lf 8265123232001670463546) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657386792661942320) (lf 7231871351402665394188) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433735) (lf 1080981567642140758) (lf 1433735) (lf 1433735)) (node (lf 132503030800529) (lf 8855247897879028072492) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544308436063486623764) (lf 8265105231896812109908) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3383707) (lf 7453367393773962166294) (lf 3383707) (lf 3383707))) (node (node (lf 963870385950048390) (lf 116560312827956) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 102816283967642) (lf 8486322028001467220020) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853197) (lf 909820591472197674) (lf 14832853197) (lf 14832853197)) (node (lf 3424565) (lf 972885277557686308) (lf 3424565) (lf 3424565))) (node (node (lf 1017911383730471075) (lf 14630551642) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 127008023109831) (lf 9150449851752004452406) (lf 127008023109831) (lf 127008023109831)) (node (lf 127558852821158) (lf 8560036922513145774088) (lf 127558852821158) (lf 127558852821158)) (node (lf 3441003) (lf 8560262138778398425162) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1122313) (lf 1080949681804935196) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 7895981175048344272936) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 8265060184905422045248) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 5682272796012252938260) (lf 974899) (lf 974899))) (node (node (lf 10805715085) (lf 94568469331996) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 7896044227642150830124) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 8634085150467459645526) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 7453205266386399789082) (lf 3293455) (lf 3293455))) (node (node (lf 981886983751221386) (lf 12214632502) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1581231) (lf 8265006135112823734324) (lf 1581231) (lf 1581231)) (node (lf 1794255) (lf 630578717038575624) (lf 1794255) (lf 1794255)) (node (lf 3342661) (lf 7674737338654227218470) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120685952352403462) (lf 136354877866086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973352517) (lf 8265105215404137693238) (lf 5973352517) (lf 5973352517)) (node (lf 66527500738601) (lf 7453376393276635529224) (lf 66527500738601) (lf 66527500738601)) (lf 3473779)))) (node (node (node (node (lf 548875) (lf 10470088732) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 8486313007608072929308) (lf 7046766631) (lf 7046766631)) (node (lf 120410416455883) (lf 9150620988537844842550) (lf 120410416455883) (lf 120410416455883)) (node (lf 13355992207350703931434) (lf 7674512144379207122956) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 80999653353768227677749252) (lf 864790093561856052) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 918826689671823400) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353741) (lf 8855419045659984740416) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147479) (lf 882786895388770324) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 112161460944936) (lf 14161207443) (lf 14161207443)) (node (lf 7986405415) (lf 8043699245025388494892) (lf 7986405415) (lf 7986405415)) (node (lf 6510288981) (lf 666609718516678668) (lf 6510288981) (lf 6510288981)) (node (lf 3293473) (lf 7305793446681575456800) (lf 3293473) (lf 3293473))) (node (node (lf 2214846491) (lf 123158187999296) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 9150566944242804670516) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 7305586267904576503816) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 909820590599782442) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 13691314252) (lf 1335443) (lf 1335443)) (node (lf 127555161366694) (lf 837755299309240348) (lf 127555161366694) (lf 127555161366694)) (node (lf 44535388872717) (lf 8633995063081749282874) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929839) (lf 7969687071156861091852) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 385041) (lf 954875280517398604) (lf 385041) (lf 385041)) (node (lf 132503030849709) (lf 9150666016837537234984) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916739) (lf 9150548943038434689100) (lf 14295916739) (lf 14295916739)) (node (lf 1007677) (lf 7453178242589612261398) (lf 1007677) (lf 1007677))) (node (node (lf 954848892909928580) (lf 117659287601196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1405158271735988264) (lf 1116987273641754668) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1558312547387064394) (lf 936836691678330912) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3244331) (lf 909820588183601188) (lf 3244331) (lf 3244331))) (node (node (lf 123158188531868) (lf 126458065109076) (lf 123158188531868) (lf 123158188531868)) (node (lf 116561454579844) (lf 837769592960401462) (lf 116561454579844) (lf 116561454579844)) (node (lf 13134604255219358924836) (lf 792708304429416456) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3514795) (lf 7674755369545411149892) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 16107266160) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 8486484144393913319452) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 1035930175722520634) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057660081) (lf 7674611223571009454092) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1187857) (lf 1080983766665396314) (lf 1187857) (lf 1187857)) (node (lf 8855234388183685070992) (lf 7527091331768779194412) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311307530437) (lf 981901273710936148) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260681) (lf 7453376400973216923670) (lf 3260681) (lf 3260681))) (node (node (lf 32437539397651) (lf 12080414772) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124061) (lf 7084387492795500675124) (lf 4094124061) (lf 4094124061)) (node (lf 15101304989) (lf 1103500669115629636) (lf 15101304989) (lf 15101304989)) (node (lf 3227961) (lf 1044946171204288548) (lf 3227961) (lf 3227961))) (node (node (lf 55528894308389) (lf 136354072559706) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575865442438) (lf 918834386253217846) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129454243941) (lf 765686710825992200) (lf 62129454243941) (lf 62129454243941)) (lf 3285391))) (node (node (node (lf 79174032212100) (lf 92368305684520) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068316686594672459788) (lf 8486276985408123666472) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13893198023) (lf 7896161332227578953792) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 693635708891643924) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 8486340038001930223660) (lf 12550824083) (lf 12550824083)) (node (lf 14564384979) (lf 1117012562409193562) (lf 14564384979) (lf 14564384979)) (node (lf 3227925) (lf 7453232287984164061210) (lf 3227925) (lf 3227925))) (node (node (lf 15944730714125) (lf 136351656640566) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565600006318) (lf 8855301945472603127860) (lf 105565600006318) (lf 105565600006318)) (node (lf 53332287299617) (lf 7231754255613330292744) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 909818391576526886) (lf 3342663) (lf 3342663))) (node (node (lf 127005338443943) (lf 6346436651858344083484) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973254153) (lf 8855401025763917086774) (lf 5973254153) (lf 5973254153)) (node (lf 7584161833) (lf 7674755336560062316552) (lf 7584161833) (lf 7584161833)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 11543830572) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 7527091322972686172188) (lf 57727649128485) (lf 57727649128485)) (node (lf 129207314784459) (lf 7822284280641524072506) (lf 129207314784459) (lf 129207314784459)) (node (lf 129758144315562) (lf 5682272791614206427148) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 112710479126669) (lf 1008905281906409524) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433771) (lf 8634031081983163662376) (lf 1433771) (lf 1433771)) (node (lf 1080987069898670284) (lf 8634085138372831739968) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7986667575) (lf 7453250299084138692628) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 123156577386536) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 8634031084182186917932) (lf 12282290327) (lf 12282290327)) (node (lf 123709622509781) (lf 720652914447876108) (lf 123709622509781) (lf 123709622509781)) (node (lf 3260709) (lf 7453376406470775062560) (lf 3260709) (lf 3260709))) (node (node (lf 53328528793629) (lf 131954281152576) (lf 53328528793629) (lf 53328528793629)) (node (lf 1613893) (lf 1080962874132430900) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 8559964864919107715080) (lf 15772475619) (lf 15772475619)) (node (lf 3490135) (lf 7674728336952530599984) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 14362402902) (lf 1089541) (lf 1089541)) (node (lf 127555161366664) (lf 7527136358968959959068) (lf 127555161366664) (lf 127555161366664)) (node (lf 1495239061920055308) (lf 8043735281518988918842) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 13503521126143398363182) (lf 7305631306099873546252) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 647199) (lf 112159514984524) (lf 647199) (lf 647199)) (node (lf 106114751766697) (lf 7527082324569524437036) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430134419) (lf 9150593979034708475980) (lf 14430134419) (lf 14430134419)) (node (lf 16376496348) (lf 909809593067274262) (lf 16376496348) (lf 16376496348))) (node (node (lf 954862087519248516) (lf 126455380754476) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 33539064422427) (lf 6863008549512073887796) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832853195) (lf 96765278027812) (lf 14832853195) (lf 14832853195)) (node (lf 3391789) (lf 882802288551657508) (lf 3391789) (lf 3391789))) (node (node (lf 2617548835) (lf 119861129461846) (lf 2617548835) (lf 2617548835)) (node (lf 6912860231) (lf 7822284278442500816950) (lf 6912860231) (lf 6912860231)) (node (lf 108203214782563847118798918) (lf 936823494652755976) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457381) (lf 8560262135479863541828) (lf 3457381) (lf 3457381)))) (node (node (node (lf 73735) (lf 774704907143184412) (lf 73735) (lf 73735)) (node (lf 8633913991695749628042) (lf 8855473069064303984668) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854107422429315212) (lf 8634112156672061128762) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506990543024) (lf 7969786150348663422988) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5435957261) (lf 1080987065200279648) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 8634085149367948017748) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195149) (lf 7969930271034297679894) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 136351522422836) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074925) (lf 8264979113515059462196) (lf 4094074925) (lf 4094074925)) (node (lf 8265136760400524181660) (lf 972891876976427088) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3440955) (lf 7453250308979743342630) (lf 3440955) (lf 3440955))) (node (node (lf 88253503491431971867082756) (lf 131956428636256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047012421) (lf 7896161326730020814902) (lf 7047012421) (lf 7047012421)) (node (lf 66528037642343) (lf 7674638242969750470664) (lf 66528037642343) (lf 66528037642343)) (lf 3408241))) (node (node (node (lf 92368641532036) (lf 1116985075893731368) (lf 92368641532036) (lf 92368641532036)) (node (lf 96768634470540) (lf 7896017203845363302440) (lf 96768634470540) (lf 96768634470540)) (node (lf 53331750412365) (lf 8486457142587358347328) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 7305604288900155785236) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 119857237147676) (lf 14027202705) (lf 14027202705)) (node (lf 3557187605) (lf 7527136367765052981292) (lf 3557187605) (lf 3557187605)) (node (lf 14564384919) (lf 9150666044325327929434) (lf 14564384919) (lf 14564384919)) (node (lf 3211543) (lf 7453376403172240179226) (lf 3211543) (lf 3211543))) (node (node (lf 10478020867438799962124) (lf 117660227125306) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12953460897) (lf 8633995059783214399540) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401054597152) (lf 5534689829625983565832) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490121) (lf 1044926380397887526) (lf 3490121) (lf 3490121))) (node (node (lf 8486285992611741450374) (lf 6862963500321660567580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094281) (lf 8634058111277509328950) (lf 7047094281) (lf 7047094281)) (node (lf 136904835915945) (lf 8560226073697495678984) (lf 136904835915945) (lf 136904835915945)) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 12214919222) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 8486322014807327686684) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 864793389747929146) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 7674521151578461880332) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552966797) (lf 1116991672695062580) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 8486484150990983086120) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898653840) (lf 1053947873035321408) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 13872496543863466164312) (lf 7674728321559367811092) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99516339626131) (lf 131952670539816) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120623157) (lf 8634040091381441675308) (lf 8120623157) (lf 8120623157)) (node (lf 1117015867454570708) (lf 972858891627593748) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211559) (lf 909815093041643552) (lf 3211559) (lf 3211559))) (node (node (lf 10625756950164884652048) (lf 123158993305676) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6778691653) (lf 9150639001836842729524) (lf 6778691653) (lf 6778691653)) (node (lf 15772442787) (lf 7674539163777948139528) (lf 15772442787) (lf 15772442787)) (node (lf 3473755) (lf 7674755358550294872112) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630585349) (lf 15033491552) (lf 4630585349) (lf 4630585349)) (node (lf 58827831894059) (lf 864776897073512476) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 8855392020763685584954) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913457) (lf 909804095509135372) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433745) (lf 981901276328181844) (lf 1433745) (lf 1433745)) (node (lf 132504104607917) (lf 8264952087519248678956) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 8855473095452583051340) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 7453250300183650320406) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044239291965446) (lf 100067638165556) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 94905178115550791936065562) (lf 7896026217641687826484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14698504347) (lf 1103492970520854566) (lf 14698504347) (lf 14698504347)) (node (lf 3211569) (lf 972874282441244708) (lf 3211569) (lf 3211569))) (node (node (lf 12013854883) (lf 128657222615126) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 864791190724673590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 7305658325498614562824) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408231) (lf 7969930297422576746566) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1122439) (lf 981870490002604060) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 6641602578033813061672) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 9150639005135377612858) (lf 5436465223) (lf 5436465223)) (node (lf 958547) (lf 7453376395475658784780) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 1080992562758418538) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 9150404810258172526636) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 8855491114249139077204) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 720660605190799386) (lf 3162383) (lf 3162383))) (node (node (lf 837755303000948874) (lf 116560447045686) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953542831) (lf 7527136372163099492404) (lf 12953542831) (lf 12953542831)) (node (lf 1843415) (lf 5460866824533992112136) (lf 1843415) (lf 1843415)) (node (lf 3350935) (lf 7453367402570055188518) (lf 3350935) (lf 3350935))) (node (node (lf 56628540153895) (lf 16107044964) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436399625) (lf 8486457137089800208438) (lf 5436399625) (lf 5436399625)) (node (lf 66528037642341) (lf 7674728314962298044424) (lf 66528037642341) (lf 66528037642341)) (lf 3506545))) (node (node (node (lf 352267) (lf 918828891312324652) (lf 352267) (lf 352267)) (node (lf 129754184654988) (lf 8043600163634562908200) (lf 129754184654988) (lf 129754184654988)) (node (lf 7583965261) (lf 8043744292016778559552) (lf 7583965261) (lf 7583965261)) (node (lf 991349) (lf 720657306655916052) (lf 991349) (lf 991349))) (node (node (lf 1812111379) (lf 128653330300956) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 8265006130714777223212) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 972895731106496662) (lf 1117019159478976612) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162395) (lf 8560199061995336056858) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682645) (lf 126456320278586) (lf 121506840682645) (lf 121506840682645)) (node (lf 5033730115) (lf 954862083760619572) (lf 5033730115) (lf 5033730115)) (node (lf 15101272225) (lf 7305577260705321746440) (lf 15101272225) (lf 15101272225)) (node (lf 3391821) (lf 7305793452179133595690) (lf 3391821) (lf 3391821))) (node (node (lf 1384489) (lf 8633850931400998748188) (lf 1384489) (lf 1384489)) (node (lf 12101532535098593280008) (lf 8486511180285328752694) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 131957033582760) (lf 5903624713299868942348) (lf 131957033582760) (lf 131957033582760)) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 7527082315773431414812) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291179273090748661770) (lf 1080963973644058678) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 7231790286609372577804) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 819754097288069172) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 7822338313941447966760) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573325) (lf 9150548936441364922432) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007253) (lf 7969714097152671875092) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 100066832859176) (lf 14161191059) (lf 14161191059)) (node (lf 3691405351) (lf 9150449846254446313516) (lf 3691405351) (lf 3691405351)) (node (lf 6510288983) (lf 9150666050922397696102) (lf 6510288983) (lf 6510288983)) (node (lf 3178785) (lf 7453232291282698944544) (lf 3178785) (lf 3178785))) (node (node (lf 990879889489084556) (lf 116561118134336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 9150548929844295155764) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 675614713312362504) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391829) (lf 7674755355251759988778) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 12886007872) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 7822257242551085383708) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921925) (lf 7822338323837052616762) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994218401956012) (lf 7305604284502109274124) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7527046286980775231620) (lf 981886982677020730) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91882494649641645491159056) (lf 1116985074618499112) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107586627) (lf 9150666030031676768320) (lf 6107586627) (lf 6107586627)) (node (lf 1007723) (lf 8560226080294565445652) (lf 1007723) (lf 1007723))) (node (node (lf 117110136348821) (lf 105564659515436) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705077) (lf 9150593961442522431532) (lf 8120705077) (lf 8120705077)) (node (lf 136354476007636) (lf 1103492969715548186) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522857) (lf 909818389160312868) (lf 3522857) (lf 3522857))) (node (node (lf 123708011454609) (lf 119860995244116) (lf 123708011454609) (lf 123708011454609)) (node (lf 116561924366530) (lf 7896044233139708969014) (lf 116561924366530) (lf 116561924366530)) (node (lf 13134604255219359170596) (lf 7674566185375712411656) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3440993) (lf 7674737355146901635140) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 15435874315) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 9150539909450900865052) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301325) (lf 981886980059775034) (lf 121510062301325) (lf 121510062301325)) (node (lf 1657386792259289136) (lf 7453232280287582666764) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1695879) (lf 1008926172627337306) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 9150395803058917769260) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308434414017740820) (lf 963886875201421396) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178761) (lf 7674728322658879438870) (lf 3178761) (lf 3178761))) (node (node (lf 117659959222406) (lf 117659824472116) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362575931) (lf 8633895980591412068404) (lf 4362575931) (lf 4362575931)) (node (lf 14832853149) (lf 1103492971191943216) (lf 14832853149) (lf 14832853149)) (node (lf 3473717) (lf 909835981346619428) (lf 3473717) (lf 3473717))) (node (node (lf 55528357404707) (lf 126458467762266) (lf 55528357404707) (lf 55528357404707)) (node (lf 963883583311200390) (lf 7822338321638029361206) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 127558852591782) (lf 6494019600652427411464) (lf 127558852591782) (lf 127558852591782)) (node (lf 3457387) (lf 8560262142076933308496) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9740061023700435124228) (lf 1116978478823964700) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068316686594672508964) (lf 8043555127638289121320) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14027448523) (lf 918839883811356736) (lf 14027448523) (lf 14027448523)) (node (lf 1007715) (lf 7305586274501646270484) (lf 1007715) (lf 1007715))) (node (node (lf 11879456909) (lf 98966515908636) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 8043618180232095678508) (lf 12282388643) (lf 12282388643)) (node (lf 12618104419557713788998) (lf 9150593984532266614870) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3326223) (lf 7674566195271317061658) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (node (lf 1532087) (lf 864790091213045812) (lf 1532087) (lf 1532087)) (node (lf 1761487) (lf 6124949611188743929864) (lf 1761487) (lf 1761487)) (node (lf 3211591) (lf 7674755353052736733222) (lf 3211591) (lf 3211591))) (node (node (lf 100616656707747) (lf 131957099724906) (lf 100616656707747) (lf 100616656707747)) (node (lf 7047094341) (lf 963870382527004726) (lf 7047094341) (lf 7047094341)) (node (lf 7047258153) (lf 7674737322161552801800) (lf 7047258153) (lf 7047258153)) (lf 3506547)))) (node (node (node (node (lf 286739) (lf 10470121500) (lf 286739) (lf 286739)) (node (lf 57727112241161) (lf 8633886960198017777692) (lf 57727112241161) (lf 57727112241161)) (node (lf 129206509478091) (lf 9150639002936354357302) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207851638955) (lf 7969660049559096819724) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000833945388945089052676) (lf 864790093830291508) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 8855355982071061905448) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 9150566950839874437184) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 909808493555646484) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 116559507521576) (lf 12013756563) (lf 12013756563)) (node (lf 7986405399) (lf 9150503889449974857772) (lf 7986405399) (lf 7986405399)) (node (lf 66526963769429) (lf 1103463281961631756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178789) (lf 7453367399271520305184) (lf 3178789) (lf 3178789))) (node (node (lf 2214846487) (lf 12885721152) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 8634085131775761973300) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 7453160220494521352200) (lf 7181475939) (lf 7181475939)) (node (lf 3539285) (lf 8560262121186212380714) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 13691347020) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957384) (lf 8633913981795782049820) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1495239061920104516) (lf 8855355991966666555450) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13503521126143666995246) (lf 720652908609404940) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 647185) (lf 963882479772155980) (lf 647185) (lf 647185)) (node (lf 106114751783081) (lf 6715425585324827770924) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916691) (lf 8265123241897275113548) (lf 14295916691) (lf 14295916691)) (node (lf 208915397509180) (lf 7305631311597431685142) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 954862087519248530) (lf 119858310889516) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11511308769138041061416) (lf 8634112148975479734316) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1558312547387064346) (lf 972865488697360416) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3260715) (lf 936842186350477348) (lf 3260715) (lf 3260715))) (node (node (lf 1008911880453062800) (lf 128657088397396) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 954875284410613892) (lf 8633913996089433210934) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 882780298319003656) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 7969903274725300846660) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000375941) (lf 16644104312) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 1035913683048103964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117504253868195217548) (lf 1053944574500438074) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789224625) (lf 7969759128750899150860) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1140957193) (lf 1117012563684425818) (lf 1140957193) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 7822239236948668891180) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311307530389) (lf 8634058127770183745620) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293449) (lf 7674737329858134196246) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 126455917625396) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575925) (lf 7527109350565335220276) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1044942873944719428) (lf 14832804045) (lf 14832804045)) (node (lf 3277113) (lf 111058056986660) (lf 3277113) (lf 3277113))) (node (node (lf 55528894341157) (lf 15033204832) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489704943750) (lf 8486421108292781178934) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755045) (lf 7231916385199915925512) (lf 66527500755045) (lf 66527500755045)) (lf 3309935))) (node (node (node (lf 756683911430455428) (lf 1035920282600914984) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318390292621) (lf 6862999535715749363752) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 8043735284817523802176) (lf 1695947) (lf 1695947)) (node (lf 111830139851395718072385586) (lf 6125012668180596998164) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14026940553) (lf 112160655638556) (lf 14026940553) (lf 14026940553)) (node (lf 6863008549520194945170) (lf 8633913990591875072044) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 8634112174264247173210) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277077) (lf 7453250302382673575962) (lf 3277077) (lf 3277077))) (node (node (lf 18143888187405) (lf 105565599039546) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 9150449850652492824628) (lf 1581121) (lf 1581121)) (node (lf 193520556769360) (lf 7305541231908302716936) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408201) (lf 7969930279830390702118) (lf 3408201) (lf 3408201))) (node (node (lf 127005875314855) (lf 6641584557038233780252) (lf 127005875314855) (lf 127005875314855)) (node (lf 7046995977) (lf 9150548930943806783542) (lf 7046995977) (lf 7046995977)) (node (lf 8121032745) (lf 8560199052099731406856) (lf 8121032745) (lf 8121032745)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 11543863340) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 7822239228152575868956) (lf 2751766537) (lf 2751766537)) (node (lf 129206509461699) (lf 7896071256936496496698) (lf 129206509461699) (lf 129206509461699)) (node (lf 1062978719843958954) (lf 5903633720499123699724) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 112711552868493) (lf 98965107015732) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433767) (lf 8043744278822639026216) (lf 1433767) (lf 1433767)) (node (lf 1008921229322190992) (lf 8855446067257749012544) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2039929) (lf 7453277320681902964756) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 11275108392) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617260679318) (lf 9150539918246993887276) (lf 100617260679318) (lf 100617260679318)) (node (lf 136903762043093) (lf 909804098395127820) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309861) (lf 7674737335355692335136) (lf 3309861) (lf 3309861))) (node (node (lf 53328528777233) (lf 136352327729216) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042021443) (lf 8634112153373526245428) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 5903651732698609958920) (lf 15504007363) (lf 15504007363)) (node (lf 3359067) (lf 7969876242132420296752) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 14362435670) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 7822284264148849655836) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 8265096210403906191418) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503516619794991923246) (lf 7453205258689818394636) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723245044590002182) (lf 1080976070084001868) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390276241) (lf 7822230229749414133804) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698569923) (lf 1035940071327170636) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 936831191234150422) (lf 3162371) (lf 3162371))) (node (node (lf 10256632915856606773254) (lf 128654404042796) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 32439015923739) (lf 7084369478396991160372) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 134703730999332) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457325) (lf 891809487940616228) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 123159664394326) (lf 2885984291) (lf 2885984291)) (node (lf 6912925767) (lf 7896071254737473241142) (lf 6912925767) (lf 6912925767)) (node (lf 108203214782563847118798886) (lf 1044909887320260616) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506533) (lf 972885279034245188) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 810733704162213916) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 9150620974244193681436) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 8855473085556978401338) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506722107568) (lf 8560081960708442816524) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 2214731785) (lf 128652189450340) (lf 2214731785) (lf 2214731785)) (node (lf 3691421747) (lf 819749696892747820) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 9150593983432754987092) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244301) (lf 8560226081394077073430) (lf 3244301) (lf 3244301))) (node (node (lf 102814874558611) (lf 102266795671606) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094074909) (lf 837768493448773684) (lf 4094074909) (lf 4094074909)) (node (lf 15101288663) (lf 1044949471014486096) (lf 15101288663) (lf 15101288663)) (node (lf 3473723) (lf 7453277330577507614758) (lf 3473723) (lf 3473723))) (node (node (lf 88255274378863047984037892) (lf 136354475212896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294601) (lf 8043735279319965663286) (lf 4765294601) (lf 4765294601)) (node (lf 7584161895) (lf 7969786148149640167432) (lf 7584161895) (lf 7584161895)) (lf 3441009))) (node (node (node (lf 1138699) (lf 810742499986800684) (lf 1138699) (lf 1138699)) (node (lf 129754184655018) (lf 8043591156435308150824) (lf 129754184655018) (lf 129754184655018)) (node (lf 7583965263) (lf 8634031095177303195712) (lf 7583965263) (lf 7583965263)) (node (lf 1859763) (lf 7453178241490100633620) (lf 1859763) (lf 1859763))) (node (node (lf 7674638256168252833928) (lf 123155772080156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074901) (lf 7822284272944942678060) (lf 4094074901) (lf 4094074901)) (node (lf 119311441649815) (lf 9150639026026098540640) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 8560181047596826542106) (lf 3227927) (lf 3227927))) (node (node (lf 10478020865789331144716) (lf 119859250413626) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953452704) (lf 9150503893848021368884) (lf 12953452704) (lf 12953452704)) (node (lf 15101305049) (lf 5682263782215928414216) (lf 15101305049) (lf 15101305049)) (node (lf 3195211) (lf 7453277332776530870314) (lf 3195211) (lf 3195211))) (node (node (lf 8486322021408760414342) (lf 7084324429206577840156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047159817) (lf 8855419040162426601526) (lf 7047159817) (lf 7047159817)) (node (lf 136905372803241) (lf 8560262102494514708488) (lf 136905372803241) (lf 136905372803241)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 12214951990) (lf 1138823) (lf 1138823)) (node (lf 7046766601) (lf 8633895967397272535068) (lf 7046766601) (lf 7046766601)) (node (lf 8634058124478226456714) (lf 8486367067296275890234) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726061) (lf 693631310845132812) (lf 15906726061) (lf 15906726061))) (node (node (lf 6346382602072256233604) (lf 954863185621057590) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 8634058103580927934504) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 1080969471202197568) (lf 1728595) (lf 1728595)) (node (lf 136905574121688) (lf 7453376399873705295892) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 117108525670547) (lf 136350717116456) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362526761) (lf 8855401020266358947884) (lf 4362526761) (lf 4362526761)) (node (lf 123159866687700) (lf 891795197846405142) (lf 123159866687700) (lf 123159866687700)) (node (lf 3227943) (lf 7969930276531855818784) (lf 3227943) (lf 3227943))) (node (node (lf 10625756967207516225552) (lf 13691027532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 9150666023434607001652) (lf 55531042086981) (lf 55531042086981)) (node (lf 1053968771877191842) (lf 6125039683181291503624) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3490139) (lf 7969903263730184568880) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409392645) (lf 15033524320) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 8633941003393546321948) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 9150539925943575281722) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856716849) (lf 936825693676011532) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695889) (lf 1008922874092453972) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 810742497637990444) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972369477) (lf 9150621000632472748108) (lf 48933972369477) (lf 48933972369477)) (node (lf 3416479) (lf 7453277321781414592534) (lf 3416479) (lf 3416479))) (node (node (lf 84023517546408279781031942) (lf 102266661453876) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824107) (lf 8043600170231632674868) (lf 12550824107) (lf 12550824107)) (node (lf 990912328639266970) (lf 936839989810561062) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244337) (lf 1044931877552914468) (lf 3244337) (lf 3244337))) (node (node (lf 15235080355) (lf 131955757547606) (lf 15235080355) (lf 15235080355)) (node (lf 118211393151171) (lf 8486367065097252634678) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 7453232278088559411208) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457383) (lf 8560226107782356140102) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 1008892087766876188) (lf 1237127) (lf 1237127)) (node (lf 33538124898341) (lf 7084324435803647606824) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449747535) (lf 9150666026733141884986) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 7674737324360576057356) (lf 1007735) (lf 1007735))) (node (node (lf 5436088337) (lf 1117021359777448042) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 7084387488397454164012) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 9150639019429028773972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 6125039693076896153626) (lf 3211535) (lf 3211535))) (node (node (lf 981870491076804746) (lf 117659958689846) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581243) (lf 7822284277342989189172) (lf 1581243) (lf 1581243)) (node (lf 1843407) (lf 5534653800828964536328) (lf 1843407) (lf 1843407)) (node (lf 3408193) (lf 7674728331454972461094) (lf 3408193) (lf 3408193))) (node (node (lf 88858040197222780681601030) (lf 16643981412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159879) (lf 8634031089679745056822) (lf 7047159879) (lf 7047159879)) (node (lf 7584161893) (lf 7969876220142187741192) (lf 7584161893) (lf 7584161893)) (lf 3359091))) (node (node (node (lf 614411) (lf 954857688331354156) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 819747497869492264) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 8265105220901695832128) (lf 62128917192781) (lf 62128917192781)) (node (lf 958565) (lf 7231844334202947633172) (lf 958565) (lf 958565))) (node (node (lf 1812127763) (lf 131951865233436) (lf 1812127763) (lf 1812127763)) (node (lf 16376045746) (lf 864785693166534700) (lf 16376045746) (lf 16376045746)) (node (lf 1777753) (lf 1080992560946430052) (lf 1777753) (lf 1777753)) (node (lf 3277083) (lf 909811794506760218) (lf 3277083) (lf 3277083))) (node (node (lf 121506840682637) (lf 128655343566906) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 8634031088580233429044) (lf 5033746499) (lf 5033746499)) (node (lf 15101206689) (lf 7453151213295266594824) (lf 15101206689) (lf 15101206689)) (node (lf 3440973) (lf 7453367404769078444074) (lf 3440973) (lf 3440973))) (node (node (lf 26940786663461) (lf 9150359765465805717532) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 8634085132875273601078) (lf 1663051) (lf 1663051)) (node (lf 136355080093864) (lf 666609713080860684) (lf 136355080093864) (lf 136355080093864)) (lf 3391869))))) (node (node (node (node (node (lf 155659) (lf 3539325) (lf 155659) (lf 155659)) (node (lf 57727649128487) (lf 7822230220953321111580) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291233317385788735498) (lf 1116992771199893558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13355992209000575549514) (lf 7305577262904345001996) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 1155085) (lf 837768495797583924) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 8043699242826365239336) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595533) (lf 981890278594658368) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007221) (lf 765693303332306964) (lf 2007221) (lf 2007221))) (node (node (lf 10403111059) (lf 102265856147496) (lf 10403111059) (lf 10403111059)) (node (lf 3691405335) (lf 7822338316140471222316) (lf 3691405335) (lf 3691405335)) (node (lf 66526963769431) (lf 9150666053121420951658) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244321) (lf 7453250305681208459296) (lf 3244321) (lf 3244321))) (node (node (lf 990878240020267148) (lf 117660629778496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 981883681524891700) (lf 13624729795) (lf 13624729795)) (node (lf 1013430876934635680) (lf 6272568599774962565128) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3424597) (lf 7969903260431649685546) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 12885426187) (lf 1335435) (lf 1335435)) (node (lf 128104984289417) (lf 8043618171436002656284) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388921869) (lf 8043699252721969889338) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 7453178237092054122508) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 139275) (lf 1053944576446644282) (lf 139275) (lf 139275)) (node (lf 97318524526761) (lf 9150620980841263448104) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 7896161338824648720460) (lf 14430150867) (lf 14430150867)) (node (lf 1007707) (lf 8560262109091584475156) (lf 1007707) (lf 1007707))) (node (node (lf 117110136283269) (lf 112161729380396) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120606761) (lf 1035922479141126188) (lf 8120606761) (lf 8120606761)) (node (lf 1794139) (lf 909811795379175450) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 936839987327189028) (lf 3162411) (lf 3162411))) (node (node (lf 105563922071696) (lf 123159530176596) (lf 105563922071696) (lf 105563922071696)) (node (lf 954875284410613892) (lf 8043618185729653817398) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678058756990325784612) (lf 747672307484622856) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3473761) (lf 7969885260326791331908) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9463472261) (lf 15704612970) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 8043744272225569259548) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 8634058113476532584506) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057856721) (lf 7231889365801174908940) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1695919) (lf 119856096378970) (lf 1695919) (lf 1695919)) (node (lf 7084346957107568115856) (lf 6863008545114027376684) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12544308436063486509076) (lf 8634040113371674230868) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211529) (lf 7969876227838769135638) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 119858847760436) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 8855256909476329340980) (lf 4094124085) (lf 4094124085)) (node (lf 15101305045) (lf 1103492972534120516) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 936857579513495588) (lf 3522869) (lf 3522869))) (node (node (lf 29140078370853) (lf 128657491050586) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177349128326) (lf 8043699250522946633782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008761233574) (lf 7453250292487068925960) (lf 127008761233574) (lf 127008761233574)) (node (lf 3162479) (lf 1044953868188581976) (lf 3162479) (lf 3162479)))) (node (node (node (lf 92918464454789) (lf 810740301231980584) (lf 92918464454789) (lf 92918464454789)) (node (lf 11068316686594672508940) (lf 8264916056523206393896) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027448519) (lf 8633995066380284166208) (lf 14027448519) (lf 14027448519)) (node (lf 1007699) (lf 7453160227091591118868) (lf 1007699) (lf 1007699))) (node (node (lf 14026940557) (lf 100066027552796) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 8264979109117012951084) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419557713788950) (lf 9150639020528540401750) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3178773) (lf 7969714100451206758426) (lf 3178773) (lf 3178773))) (node (node (lf 18143888236565) (lf 128655075131446) (lf 18143888236565) (lf 18143888236565)) (node (lf 1532079) (lf 8486367063997741006900) (lf 1532079) (lf 1532079)) (node (lf 123159933796558) (lf 6272523563778688778248) (lf 123159933796558) (lf 123159933796558)) (node (lf 3227975) (lf 7969903258232626429990) (lf 3227975) (lf 3227975))) (node (node (lf 127004935774371) (lf 136355146301546) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436383241) (lf 8486466144289054965814) (lf 5436383241) (lf 5436383241)) (node (lf 8121098345) (lf 7969885227341442498568) (lf 8121098345) (lf 8121098345)) (lf 3539315)))) (node (node (node (node (lf 548899) (lf 11275395112) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 6863008536317934354460) (lf 3288670245) (lf 3288670245)) (node (lf 120410282221763) (lf 9150666024534118629430) (lf 120410282221763) (lf 120410282221763)) (node (lf 129758144512202) (lf 8559955859918876213260) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 95117487743109) (lf 954862086109429812) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450159) (lf 8043735271623384268840) (lf 1450159) (lf 1450159)) (node (lf 132505178579089) (lf 1008911876358930496) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798679) (lf 7453232284685629177876) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 117659019165736) (lf 14161240211) (lf 14161240211)) (node (lf 12282388647) (lf 7896161321232462676012) (lf 12282388647) (lf 12282388647)) (node (lf 8120901717) (lf 666609718919331852) (lf 8120901717) (lf 8120901717)) (node (lf 3195173) (lf 7674728328156437577760) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 126456722931776) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 9150593965840568942644) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 7674521149379438624776) (lf 7181492323) (lf 7181492323)) (node (lf 3359063) (lf 7305793455477668479024) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 14228185172) (lf 1597603) (lf 1597603)) (node (lf 127554691580040) (lf 8855274910680699322396) (lf 127554691580040) (lf 127554691580040)) (node (lf 1495239061920104460) (lf 9150503897146556252218) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110620845065368920025317422) (lf 6125039685380314759180) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253963) (lf 981896878281670732) (lf 253963) (lf 253963)) (node (lf 132503030849705) (lf 6862999537914772619308) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698602707) (lf 9150566957436944203852) (lf 14698602707) (lf 14698602707)) (node (lf 2007277) (lf 7453205264187376533526) (lf 2007277) (lf 2007277))) (node (node (lf 954862087049461892) (lf 123156845821996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1405189058732654632) (lf 9150620983040286703660) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1558312547386998810) (lf 1044923082332766240) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3309867) (lf 972870983906312228) (lf 3309867) (lf 3309867))) (node (node (lf 123158188531856) (lf 131955623329876) (lf 123158188531856) (lf 123158188531856)) (node (lf 116561924366468) (lf 8855274924974350483510) (lf 116561924366468) (lf 116561924366468)) (node (lf 61029942616103) (lf 891787497707962376) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391845) (lf 7969930296323065118788) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 16644137080) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695816810634) (lf 1080949679992897564) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707800064226900869260) (lf 1080966172667314234) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506990739664) (lf 8560054939110678544396) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 2214731789) (lf 123154631262304) (lf 2214731789) (lf 2214731789)) (node (lf 8855301943827497287824) (lf 7896026213243641315372) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 121510599237829) (lf 9150566961834990714964) (lf 121510599237829) (lf 121510599237829)) (node (lf 3326217) (lf 7674755344256643710998) (lf 3326217) (lf 3326217))) (node (node (lf 32437673615379) (lf 128654940913716) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362575917) (lf 7822257255745224917044) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 936857582399258694) (lf 14832803997) (lf 14832803997)) (node (lf 3359035) (lf 1044949469739221028) (lf 3359035) (lf 3359035))) (node (node (lf 55528357404677) (lf 126458870415456) (lf 55528357404677) (lf 55528357404677)) (node (lf 5436399685) (lf 8855355989767643299894) (lf 5436399685) (lf 5436399685)) (node (lf 7047274597) (lf 7305703361494888349704) (lf 7047274597) (lf 7047274597)) (lf 3342703))) (node (node (node (lf 92368171745412) (lf 1053934681110429736) (lf 92368171745412) (lf 92368171745412)) (node (lf 130304007577771) (lf 7084360464600666636328) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695943) (lf 8265096213702441074752) (lf 1695943) (lf 1695943)) (node (lf 2007267) (lf 6272586620770541846548) (lf 2007267) (lf 2007267))) (node (node (lf 11879587985) (lf 116558702215196) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 8855274919476792344620) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 9150621008329054142554) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293461) (lf 7453277323980437848090) (lf 3293461) (lf 3293461))) (node (node (lf 33537319477269) (lf 112162668904506) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362477601) (lf 8043699249423435006004) (lf 4362477601) (lf 4362477601)) (node (lf 193520556769312) (lf 7453115184498247565320) (lf 193520556769312) (lf 193520556769312)) (node (lf 3424585) (lf 8560226090190170095654) (lf 3424585) (lf 3424585))) (node (node (lf 127005875298467) (lf 6641602571436743295004) (lf 127005875298467) (lf 127005875298467)) (node (lf 7047159889) (lf 8265123229802647207990) (lf 7047159889) (lf 7047159889)) (node (lf 136905372803303) (lf 909801898902110216) (lf 136905372803303) (lf 136905372803303)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 12080701492) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 8043600157037493141532) (lf 7046766629) (lf 7046766629)) (node (lf 129207314768067) (lf 8043645209526441345082) (lf 129207314768067) (lf 129207314768067)) (node (lf 129207784521898) (lf 7231799293808627335180) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 112710479093893) (lf 98965375451188) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 963862685945610280) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118928) (lf 9150593972437638709312) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147481) (lf 7305793440084505690132) (lf 8121147481) (lf 8121147481))) (node (node (lf 10182836931262867980292) (lf 126455112319016) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362526773) (lf 8043744281021662281772) (lf 4362526773) (lf 4362526773)) (node (lf 136904298930391) (lf 720657312494387220) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326245) (lf 7674755349754201849888) (lf 3326245) (lf 3326245))) (node (node (lf 53330676293661) (lf 116561923440716) (lf 53330676293661) (lf 53330676293661)) (node (lf 5704884293) (lf 9150620987438333214772) (lf 5704884293) (lf 5704884293)) (node (lf 15504007331) (lf 6272586614173472079880) (lf 15504007331) (lf 15504007331)) (node (lf 3391835) (lf 7453376415266868084784) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 14630838362) (lf 1409359877) (lf 1409359877)) (node (lf 32438747504683) (lf 7896071240443822080028) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510062301387) (lf 954865382295502906) (lf 121510062301387) (lf 121510062301387)) (node (lf 1974385) (lf 7674566187574735667212) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 1117004867103031372) (lf 1187979) (lf 1187979)) (node (lf 132503030833321) (lf 7896017206044386557996) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569875) (lf 1080976068271964236) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 82470754353174) (lf 3195139) (lf 3195139))) (node (node (lf 10256777031044682629126) (lf 131952938975276) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104750433446281258) (lf 7527091336166825705524) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14698569931) (lf 134704670638116) (lf 14698569931) (lf 14698569931)) (node (lf 3522861) (lf 909823886718533668) (lf 3522861) (lf 3522861))) (node (node (lf 2886000675) (lf 14362116182) (lf 2886000675) (lf 2886000675)) (node (lf 56630151012419) (lf 8043645207327418089526) (lf 56630151012419) (lf 56630151012419)) (node (lf 108203214755541699262988326) (lf 6494001586253917896712) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539301) (lf 7674755370644922777670) (lf 3539301) (lf 3539301)))) (node (node (node (lf 319495) (lf 918820095219302428) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 9150638988642703196188) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 9150620990736868098106) (lf 1695823) (lf 1695823)) (node (lf 1085497268139327664) (lf 7453367388276404027404) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3288473609) (lf 136348770959460) (lf 3288473609) (lf 3288473609)) (node (lf 3959857203) (lf 8633895976193365557292) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406084) (lf 1117009263874310228) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260685) (lf 8560262110191096102934) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 105565330604086) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094009373) (lf 8486340042399976734772) (lf 4094009373) (lf 4094009373)) (node (lf 15101288655) (lf 1103509466550960216) (lf 15101288655) (lf 15101288655)) (node (lf 3506491) (lf 7969786164642314584102) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414891845003001860) (lf 15435874404) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352519) (lf 8265096208204882935862) (lf 5973352519) (lf 5973352519)) (node (lf 8121032807) (lf 7305793433487435923464) (lf 8121032807) (lf 8121032807)) (lf 3457393))) (node (node (node (lf 106507) (lf 819749699241558060) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 8486313014205142695976) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192783) (lf 8855392024062220468288) (lf 62128917192783) (lf 62128917192783)) (node (lf 1728691) (lf 7674539170375017906196) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 10469802012) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 7896071249239915102252) (lf 3557072917) (lf 3557072917)) (node (lf 14430134471) (lf 9150666047623862812768) (lf 14430134471) (lf 14430134471)) (node (lf 3277079) (lf 7674755346455666966554) (lf 3277079) (lf 3277079))) (node (node (lf 10478020867438799912972) (lf 123157785346106) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1597507) (lf 8043735278220454035508) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 5903624711100845686792) (lf 15101305041) (lf 15101305041)) (node (lf 3293515) (lf 7969786166841337839658) (lf 3293515) (lf 3293515))) (node (node (lf 8486322024707362447494) (lf 774704904525938716) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 12101532535098593296452) (lf 9150566945342316298294) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 136355549880550) (lf 5534689831825006821388) (lf 136355549880550) (lf 136355549880550)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 12483354682) (lf 1204359) (lf 1204359)) (node (lf 89464347790445215167578120) (lf 9150404801462079504412) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 8634058123378647646346) (lf 8633941019886220738618) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175177933) (lf 6125012663782550487052) (lf 16175177933) (lf 16175177933))) (node (node (lf 7526974222789667537028) (lf 963870384875814966) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446953) (lf 8855446054063609479208) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167571) (lf 1116998268758032448) (lf 5839167571) (lf 5839167571)) (node (lf 16712106216) (lf 7674737328758622568468) (lf 16712106216) (lf 16712106216))) (node (node (lf 117110136283283) (lf 98967589650476) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705079) (lf 9150548925446248644652) (lf 8120705079) (lf 8120705079)) (node (lf 1117015867454570708) (lf 936831193717538838) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260711) (lf 8560262115688654241824) (lf 3260711) (lf 3260711))) (node (node (lf 106113677893777) (lf 131955086458956) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681115943859833552900) (lf 7084387493895012302902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 55531981545509) (lf 7231844327605877866504) (lf 55531981545509) (lf 55531981545509)) (node (lf 3318163) (lf 909823889134665776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 1106020) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 8855301932278463594524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 8265105217603160948794) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792662138960) (lf 972854491231846412) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1433739) (lf 1053958870366240852) (lf 1433739) (lf 1433739)) (node (lf 106114751733905) (lf 8486313016404165951532) (lf 106114751733905) (lf 106114751733905)) (node (lf 46734814781461) (lf 9150639015030982262860) (lf 46734814781461) (lf 46734814781461)) (node (lf 3482023) (lf 7674638250666331865110) (lf 3482023) (lf 3482023))) (node (node (lf 100065692762246) (lf 105565196386356) (lf 100065692762246) (lf 100065692762246)) (node (lf 12550824091) (lf 8264961099116549947444) (lf 12550824091) (lf 12550824091)) (node (lf 15101305051) (lf 909820591069544490) (lf 15101305051) (lf 15101305051)) (node (lf 3309873) (lf 891820483057057828) (lf 3309873) (lf 3309873))) (node (node (lf 12013887651) (lf 136353804124246) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 8633941017687197483062) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 7674593206973476683784) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359083) (lf 936857581526843462) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1368199) (lf 85771235917852) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 7527046293573482151976) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 7822338327135587500096) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 7674755338759085572108) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 1117024658312331376) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 7527109346167288709164) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834291348) (lf 9150666041026793046100) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 7231844337501482516506) (lf 3244303) (lf 3244303))) (node (node (lf 981886983818403978) (lf 119858981978166) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12953510063) (lf 7896071253637961613364) (lf 12953510063) (lf 12953510063)) (node (lf 14698602703) (lf 5682227753418909384712) (lf 14698602703) (lf 14698602703)) (node (lf 3522881) (lf 7969876236634862157862) (lf 3522881) (lf 3522881))) (node (node (lf 88859811084653856798556166) (lf 128658296356966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973270537) (lf 9150539923744552026166) (lf 5973270537) (lf 5973270537)) (node (lf 62129454227497) (lf 8560172030501967134728) (lf 62129454227497) (lf 62129454227497)) (lf 3391859))) (node (node (node (lf 1155211) (lf 963864887317676076) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 7084387486198430908456) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418129) (lf 963875880085143616) (lf 62127843418129) (lf 62127843418129)) (node (lf 958549) (lf 7305631310497920057364) (lf 958549) (lf 958549))) (node (node (lf 10134659219) (lf 136349911810076) (lf 10134659219) (lf 10134659219)) (node (lf 134152566751380) (lf 8486367059599694495788) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348821) (lf 1117021358502264932) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375389) (lf 8560226083593100328986) (lf 3375389) (lf 3375389))) (node (node (lf 121506572181645) (lf 131953878499386) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277955) (lf 9150539922645040398388) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 7674512142180183867400) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457357) (lf 7674728333653995716650) (lf 3457357) (lf 3457357))) (node (node (lf 2751782949) (lf 6715425576528734748700) (lf 2751782949) (lf 2751782949)) (node (lf 58829979623499) (lf 9150593966940080570422) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465768) (lf 6124985642184786214924) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p34005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38ea85dd0bb0e5144ae311844aa1ef15ec0d443cd80c20f3237ed0f70df944961019124a253063c893c309026944961048dd08df71fdc37d51238102445a890c02d002e0eaa88fc0eb214544760258ff88dc311bc2e340b58dc202d288dc0f308ce032288cc49f1fd9445e079908f88d20322036c22700d91bd632685fa8ddb011c80740738096089c03946df8f961bb236dc053016a014c36d86df0fee1fa436286f5211e0192858c165034d420685880b48eeb0a1484047658eca1fe43ba511581060a2c064441d810a1072889c2bd0191444607781a8a16702d4859813688430214210510f80be0a34064510da1be1caa372c6e50169442e0298136a2131b6c05a5085a10a077a883d03105491f7e3ff87df0cd9441632682cea207014c100803900c9424e86f873c8e4303541028281026b014c09a879f0e4207740068005212504d602986cd0df204d2858d0b103c144061b68255058d427e00880b5213e1ada87fc79f0e5d43f60638498a1f7017427981408ed71d6c3b546dd8dba02d2870d0e1033143e6251852c847b01ec11e47518ffe1d4287bc7cb0e5943d6397879f0db143ce08a8c74a1e3253c4d6811511f540be14681f08d831b043c547978ffe1e5a3f7c7f10fdd1b8e37180b48f0b1ffc3c247278e4e40bc15050ef8fae0dd2876c04721d7038480647d781c61f5a3a7c3390d871b0c3a750e985ee074a873c04900dd432e07090caa1cb08fc05a909f0e51438e3fb87268e3b1fa438e50e18e0e437e3f486c8a153015c10290a8a1bb015405a90b302791ce639c82a4a1b720243a750d981e216140d750d78e5242ec15146d38ff21b4a83ed07d05453fb633686ad1fda1f7286ac5a5211b19b484687aca1a740742d2480190021ab2862c07b00ae06dc862823f0e3643463fc8728a16342c438e50cf83460dd2866c0572189432e03f8047013943260238049030d431e36f80b48ecf1fa43b350c5836e077a861c04700d7017403550c18196422e02d908aa17f0124807473f80aa1cfa09ac065000604d285ec08b05421b4c85dc7f90e7501a60248068a17301240748072a16f021423280c88e7f1cfc05a50b58fd21bd2859c6f521631fa436f473f8dc2409c09a46bb8d761cfa3ebc07f02f21f5a378c7f70de141ee03280b520f61b12857c7cb0df942b61b68198a11f07ec0f8830302691c668478718a157063c09a50a9806e0192853c36f054142963fb8718a147016c03450a181c60dd284fc7f90db9427603d827f06de036c84c509b80ae080c1b781dd03321c643fb8704a133066484bc0b520f61c120afc08102bd425607f813e8def1bdc3e5871ea12704d403290918de2423e3fb86c48dd31fe4374508d90121f72841c0832105422e023806aa02f021480b508980aa04d2843c6bb0e411f063ff87c0a10b1c8405a86bb0dc5420e149824ea10306dc0ee507f854241f605a873920f71fdc36d47d7809a0272037c05b00dd1afe35f87d69ffb012c7fe507988e2112a0b1c08102c541de28884810bce40f2350c6850a2a1a820dec1bb037a19e2360c6c10fe941d634286b2a0e7024c22a5071812615441c98454a0df1a242eb869a82e305340b8506d8d3619ec835c6bd0fd91d063ff87408ffb1a1c3fe46c38d861fee3fd86aca037419c2b644e58d1e0ed427247fd85b60bfa2b8c6ad0ae2406c3fe50698ade419e3d186bd8d7a1ff4356469d8d061a72832c56f0cfe127c3d287870985418e34184a70a2a049426c50618ada417e3c2901b8ffe1e8a3a1c6ad20361d0a82ec5430d651f863f0866ca0b7123c32947878fe21e1a82cc6830bde1a7a82bc7830f2b20243ca469d8bde1a7282ac1a30b0d414e296866d0f321fc43f0505189ca1e0c3c7c8090f1d413e8248678a09b1fc43a1504b858a0ac40645049805600b42ce50478aa2024c0d08184a08b19bc7fa50438526092a820c291049940fe30d85430826112a81ec69b0ada126e3f787f10f49124e24980bd093540ee33f8501093e130281cc017005a0e9a81bc5470351400e2a481a899770e1c8014cb7810a11ac1c3842085fb1a1c17e4cb5996a32dc2e585db197932de66085cd197532d665c8cb70ba632d281ad0351be20f646f35035a05637cc1ee8de4a0670a8c818c719205f1fdc39c502d817a06a2815c3ef07ae37a2814c4fb0acd409e3e586f6a04b0f1c2dcc5b90cf1408e16e82fca04303040628030a03f19f42d5901d8d5a1ec480dc7f110014066030846b0789405e2368420a02b03a40d35013820a12e2808c54908a1403e074900d80b601aa805c54908a9402631186b28d471a0c35150078d061a82802c4690931400e042846b0831160e2c186b2886b02141c08434a003119c7ffc06106fe0f1a7fec05b01da01b27fdc05b08ce0f1a7fcc05b01da01aa21ac43508ca10627fbc46707893fd62a886b29fe71a9c1ff8ff18a563fbe35687951fdb20243fd4feb8372092a7f4c7ed0f5f1ffc3d74fe78d5a1cd43ec88029fcb188c7f1c5490d653f8635383ff0a613f7e087815c947f19cc2e04a2f947e0d141a88a2e947f28fc1a58c209fbb12ac25680309fb70a743224fd98d520b641a283369faf06e414881f89fab1a9c251852a9fa7141423c8fc89fa314242888c7c9f9f14242888be29f9b0a74132469b8cf61a6a7e5c47b090232ca7e4c3b507ed) (ReplayFast.packedGroup 6 0x9fc1148d351232409487586c91d1a095485486c5214a0774181813f002e44bc0be80a0a183035c13f8257229d1b2606b81b704fe453c11f86c91d1900463688011218203440db827f225a38ec11f872b0e3a07741819177218a425470450c180221b44860916aa2df18c46f7516b836e09fc6d88257047e1cac38e81dd060645ac6be909522dd45b622380a0a1d7458475990c51ccd1b66065900c80231b440db827f21d6004471a825b047e1cac87f871d0db20774181916d22c24254757516d9c6a1cbc8b68e80802306dc02b827f00f645cc6b7825b0fb208fc2d6872b21fe42d438e86d903ba0c0c8bd90951b1a063c07e81370dc613841dc84571bc60f341bb837f002201046ec517b9ade44e48b68d7c8ebf1d7c3565173a17e45ca8bcc71f0e9a0caa8bbd1611c3145ce07481b722e20db48b99175835e152c0c35173836e45c41b69014a2e301ec69d872704b638ea8b6c03d011543ae368916d009a45c48758da2a2e306dc03d80e30fae05e412a872706da069a8b7d1611b1945b68b6916ea1af09fc86b823ea2df3a048628f00a2db1bb46be916ba18a36c28b4d01d0b51458618487750dee42aa368d1610da1459e3c987e2a2cb1e5429551638de242aa8b0c20f1e49457e198915d86da0daa368c6d11e0a036c1b78d3b1e49456e0ce8477054945660c58167006e43828abc44301414556269915386fe0eaa8a8d0ff047d453e0da8039221b08fc8868064a29b187413b513d807e06d487ac08b21ea08fa89dc2552263432c89d80a09a7701ec12b81b50e4d1b4613f8d3b1c8a096c068913d226207ec85c8e8f02d600f404586d121c608fc0da8f24a27b391489e8f24a297022c7e686d4a29303c40d45091a122019289ec0d104b609fc03d803f036a08fc393872b21fe0db486f86d90116059403290151b7944c610c8dbca2370e141c18678a217019484890aa9a7743b46de82191a763c92884c55b035d34ee69d90c5204a3a3a862c27f04ae010c85ec1b505ee08fc0e987110e55426e14081fd01a200fc1318076a10b421c3668064a10303c424a50378f021f9a81ac71d0ee940ae24c9131092d4096026913ca007035c1028d4121520194749803322793f3686f80648db7017c36d480981b6426a393c27f0e4d01de03b90bc900f015c842480580ae4202401c06120491ffe024900c8ff3172481a47f78aa2400a3f8c54f206d01b6030806c8fd3018488d47e1831a442a390c18d0e411f6614290c48f9f0fc4815406580a60192305c6a50c15182635286088c0f1a94303452f8d4e14ba295c6a70a55169e33e85a68b5319f42d4415180f205420eec05703b908fe03d823e82a701e40a9408b80ee022a202c07d08090eee02c83ba83c7015c0f141df80ae077a0f0c05703c104f602a813c826f015409b413980aa04e209dc0550275023603b808c8f9b11f421642fb8d020bea263c67f098d131633f84c4898719fc261424180f60902203c07d080d0cde35483368a631a9c298452d8d4e14b219dc6a906750ce63548338898319fc26047cb869e3f322d5c67d0b55168e33e85a28b4b19f42d2406980ba01a23e3c7f10fc11e463f887908edf1fc43b747b18fe21ec23bdc7ff0ef51cce3ff87328e971fa43a547118fd21c42375c7e90dd51eae3fb91088d6b1fdc35a47618fee1f1a3afc7610ebd1d663b087588e8f1d843a347378ec21cda392c7610e491c0e3b087028f531eac3d4479d8f561e723c9c7ab0f251e2e3d5878a8f031eac3c047738f561dca380c7ab0e011f163ec87c48f7b1f643de477f8fb21dfa3b8c7d90ee11ece3ec87b28d73202435c47bf90121efa3dcc8090f711d6e3ad87ce8ec71d6c3b1479f8f3e1f3238ac79f0e291d363e5874c8e131f2c38446b78ff21ada387c7f90e1d1ab640386ac8fcf201435647e590061ab2336c7e70cd91f8e3f2866c8fbb1f8c33646b98fba19b2008c6b900211ade35b80108d6b1ad400850e181aa014c870514780a6062c06b8205006e059c870477580ae1dd2855c0fd00aa42aa89bc18b226d45160709143808e428a817c05f205d43e635390f8a0c7153c831504181064102821c08320853fde0308ff68833021420c40a580fe0292050c07f014107c602f81f08837021420d441f810a107a0fcc05f03f107d602f81f483e7017c0f941f780be07da129c08304a5092e041824a849b020c126424f8106093a7f5c0831fd50946041825089b31a1426c43c780c20f1a0a2c05d028901c602d8070813f01fc04f409d80fe0272051c07f0145050e02e8142828301740a044df8d0a137a26dc68509b5135e34284d689bb1a1426e42ff8d0e0bfa180c68706011a7e341869e9fbf02047ef415d810205720adc08102b505860408160879301841e443cb80c20f2a1e2c0610789408e3439022a0330e1c80c51418096403a7ebc05f1fad44fe023913d82f244ba393c727047d44ee2a88182a187038c86150e1a1c20192730ce6109ea396a364c72b0fd21b2485451399afa05ac6b7509580ba425289bc07901f6059c0a851358b3200c20bec17d2267186c35947358fb21cd2854c0d7215144c62238582a25f038c03f809f013a3f940d4413f80ba04fa858c62304e91cbe397816902ce3822397ce3502d63a02394c23f0e521cbc3fc879f0e761b64150808b06da42c2896c25b04ae)) (q (ReplayFast.packedGroup 6 0x1ffc7474f6b888e00427adc043227642f27aac28f222d3c260da80fb00860bdc38586e70dde1bec38a9137046e074a777c61f1fe93af6095813302060bf274ac5930c293946075900c83ab00447a9844703aa3912393c03d1f6d1c4601e825f0e4d07561b980eb034e3c940b281b5007e097c6e880ab01a642f411f8f651d1e1cac88e90b90e223d6c11381d50b423da26e8d13d1a6b0a1c7b544738c3e1aca223c0eb2115066e31c90cd0c5e1d6c391401180223bbc03c8f751eaa0a1402b8f871ba244948b08ebd088e3c240c580d51a6a394401a816900ca438436286c70d960db43d586d30e1245ec22b808d033602ec211856908e612547cd4d3581aa062c03c828500ae34d47cb8fb90f561b14032918b07b63e6a69ac0d5031601e414280571a6a3e6c8c580650d8a3eb43d54d3581aa062c03c828500ae461469a8e950dc603fc843877506060fc40a184f51f39351607f8142888f3dd48b08ebd050a111c05680d9019a3e6c7288f9f1a8a3e5c79bc5b1219a1c8c3ad86349a8b3e7c7ba82851a8a119c79b85ad219a1c8c3ad862f0c6e40aa79bc46720020f2c7c884f507d63e72223c1b7050a111c728803500ca1b14871823f04be3cda223cfcd0b5a111c7cf85b11f2d3f3614287d9219a095484387d70d9a3a5401b80649f5b0a14059918b00ca111c36285ad214a43327c3c0111f0e3c247ba8fad0196033c8458e509f73118c7cf4fad9eaa3bbc784828521da39440b4913d1e6d3e1e0088f551f0e07fc79b4f8780223dd47aa82851f5a3e1c72880d31f3644747c88041217e3a5479b8fb784be42f27d6c0111eea3d5477780e9050a3e1c728900d00923a5479b816b22793e1e0088f751eaa3bbc8b090c31d791c2e02186d185ee045a23ad11b075501ae09f801720190046368801104063bb40358f0703160dbc23a8dc70e163924768c03502d24382385c2810406036c0c5836f22523aec8a38e931da23e141ca870a9da303fc761c3f121f63e1a385c0db01ce3b0c0b2819921c21c2c01d86bb1efa0a840bec44302f93b0e073809d013e095422182a11efa1cf401d8fcc88eb3c1c1b78eed08ea05a484d8f2a90131b0c19b4475a1da3922035c6d10022080c776828108ea032c06880d71c9201ac6e344758da2004477684751d8620247244d4786fe0f12404c2031b8e00d403286c5214a0a048948ebb1012371c01a80650d8e1ba4181813f212a03dc749816b1a8d3b0e00886d11dda11d47614ecf88de43aa765c2810b5e18ec3174ec38406371c1ca8d412006409489786c71d26059437480fb006e351e08b82f71e55111e2378446872b01e402b8033009a013c0328e931e563df436380fb03660bdc374870f0d6e04641ca81d688eb004477684751c92403c01980491d263cac07d816b04c61c9e17b808b022e1bac36a447581d21b4400882031dda0a04035c04708ea1c9c0c7806a8e4f350489f8e9301f6011c393880983ba06cc795472781d21c7c813908900d511d602380e9061201ae0358eba80231b440db828108ea096c11f872b0e3a437c068808700f6004410187270eea0db41b7830306123b8c75590951cea42a401e8d9921ea059480a44758da20044101847501b60dbc69d8ee88ddb1cac184903488eb00447138ee30da2080c3768d9921823ba2223c4f9079500463688011088e080c0db80db06de45c2223c0110da243b48cb82050316036c0db807b233201348ce836f0e4e095422380bb017a039c23a83f122b6019401d83db101203fc87d8fad1f720dfc8c648099d863b2c8aa8ed088eb0dbc10281b705023b3c07f813f232a0c0c0b28808888f0dbc026820501b60a0402b809d014205940bf909d0332438422b87070e1600ec38e86bb219a0a941d985ad08ea3edc22184471a8e1aca7dbcfab1ffe3eda8cec20522c1456e06d807b0502015c8ad519b88de0f128ccc20521820dbc8a38e8ca32f036c101836f1a7636c28cac0ff027e04a418182ef22f345e43ba51938e9a1c7a8c8d0b5231f0c24855513d84be44f2862c2d7066d0ee60db805700ca1b1437890a50f561ad43f090cd08ae0ddc27083b9218943d612d90f48da33bac3688f52a31b13e41e2518b81ce0a140db8057006600ec7c884430142095411f87d921a216b436e900107663e5a8c2c037031601e48c2518988ce1252815c0e32055461e32386b2a30b0364142805700ca1b1469a87aaa307039c0bf8445013d454612a9150a2b71b1436586cd0f5645ec38486bb06da456a8c0c36d22f61b128bfc37f09e20f128bec02f0751443634186b2a0670a042d7863b2066077a69ac45d1f3d1ca63ac866c80231b44101801082fb095405040118da206dc13f801101ae05f4394910d1c691ca60be80110da21ca405d80f101ae06dc13f8d3522fa1b1485290e303ba08fc181825b212a45da8bec065006a45dc72f8e6181fe0fc41ed8e61028134d613f90a90d8a34d48bdc1b7214a438c8b9c1dd048245ae181833106d542a606b90a900ca00d4704472982fa004439486d0a21b096c01a910c8e5306dc39490c11c7544b626983aa876f16b41bb8457076e396c875c4f9079943162d683cd1cb51ca606b827f00f6096c01a87289a6b035c0db836d22e105f60be801121823c0237ec1510dfa0902364cf1708ba3c6a0bec0110da243040718063036e) (ReplayFast.packedGroup 6 0x3c0402e80c91f3e115c0b286e322a20272318c28f050a0dcc36886c522f6080431846d186e6039403f828f220618c47b3845701920174759463181ca0a140db807b00ae07ec10682c7059e3d2c12a864d047e3d2436a8f4c87670a1403d80570e56434486f871d0dba01948668457007600d41d985ad1cae3ffc72d411781f6456401b816700ca1b1436390a50dd21dd418b81168337186c30a403d83aa004401e8d990dda1b4475580eb051e0a140db8f190166066c37982c7059e095431b823f0e621d6c31846f38da23aac78c819b016603ac14281b7044e3bec38290cd0b5e3bf20cdc0b301d6016c147828506e6066c0348851019211bc77e8ef30b621f6486682550e461bcc165419b80b60a1411382b31dd23bec7468f551dfa3bdc2d7819a9e3303ac02d828f050a06dc78c8f6722f6115c38680c9002a009403f8e271dd21c9c12f803f227a39d40e9816505de04a278cc0eb00b60a3c14281b700ae0dcc7718f1900d239d44288f9f02ca05b47b28e2690a339d4771807f1c4e06040b688509e330dcc77180eb00b60a3c14281b700f6015c1598ee91d1a03247cf845702ca1b747b290d11c4e097c11f4e8d80fe389c12f88148da31b44376c1ff1dd11b460758285036e1bb4059818d1dc60dcc3688705851e1c6c39190d10eb608fc12a82cd0c6e18c63188efc8ddb1bb438280eb00b60a3c1428f6708ae032403f8e27227a3ba2382c36d06e63b8c0cc8309206a1c1a376c70502ca1bb471380eb00b60a3c7b38457019200541848f248e0b05943768e2701d60dcc771816d06123d4c73a46ed850a06dc86582550dda08fa368c3090ee900f61478285036e01ec02b803d01d6039407780f31ade368c6f5816903163a340fd87050da21b7437190d10f3e08fc12a82c91dd718dc8b7470581d603cc6f580ef1b460a1403d805706da1c12746c18b1d1a0db43688f669d1b062c142807b00ae1c160cc87050f561b4622e8dee807b00f43688d3583fe36c236ad0d108ba1b72368c03d1a6a368c0c586d51b1a017414786d11ade05a480146d183160a140db807b00ae01fc7cf80c91ec21b4269ac03d050a1b546c6805d1ba234d46b7913d1b6134d61b9828f050a01fc0648db108ae07fc2378def1bc616c43ec90cd04aa1c8c16686f38eb618dc31746d5851e0a140db807b00ae063c8c7916104161bcc81381fb1bda434405a823f04aa0b2c3268def08ba37aa01ec28f050a34d47cb8eeb1e3244f47ce81fb00d200f40c58f00807b0a1489e81fb050a01ec02b8f011d1a082c07d803d1e961b54045825505960b1c326836d1e9a3d240cc845d212d3e76780818b00b60a3c8018f009e33021c1478285036e05940b4872f009203fc03481fb232a04a4780836d05de00fc12f917b0e1a074a775cf97050a3bac89e8eb303f6016c78c801521453c667cd828f050a06dc03d80570192115c3d586dd0e0a434411f82551f6e0b1c8568eae9d6745847594eeb810e05a43978eaf00923baa733d18f1ccd34d67cb8f9d1e323eb47cb8f191c6a062c02d828f1a6a400e7cf8025051e0a140db813f108e0c0c3ba871b0e3e4344384823f033209541b682cd1f9b18643094f1980b60a3c14281b700f6015c03f80c908ae3c640fd8fb903163d9437180b502ca43fc3848199220208fa78cc05b051e01fc0648457050a3f340c58f5508de3c6c78b8f130b621f6486682550e461d6c31786370c720b2c1138f189f9b016c147807f0192115c0238285036e01ec02b8f65218e1b8c38e90ff0eea08fc18182550142154484a81829f3b3e748bb8fad83fe38ea7cecf9b1f3a3eb403f805b051e3eda7dcc1ff1e013ede142807b00ae032422b9191218d3eb60ff8eb29f3b01fc7cd805b051e3e748b08eaf1f3f0a1403d80570192115c7b3836d21313e767cd828f050a06dc02b81651ec93e6e0c5818f1d5d3e5e02d828f06e606bc7ba8f91802a40327c3c373035e016c147807f1eeb15740644f6986d604fc08483429ecf0a140db807b00ae431c371871d21fe45ca7b2c05b00f601fc86580c91ec3095422b90e49ea70124792cee9050a06dc12f823f0e561c7475c87749e0b07ec8a24eeba2c23ae60fd90a29c8b01740644d358ffe1cba368c165219602746d1804d02ce35f20eac0111ea607543688d351c8936f632586b29a6b34d47758dbd1d72033489e8f248afb15f40d74eb982ca05a47828e8f81de1c42368c1d51b7a1b4410a8f248da30044072807f03aa36f47758f530da23c14747828f1d7200e47924eb981aa062c029807921c201941b686c521be1bc437d8f611d7203f4855916b02a13d8602e80c908ae34d48634f098a9a1aca747c0d501ca05940b38e8f1e4a013404e82551a6a453a368c01101ca01fc0ea8dbd1ea63bac784828f06e63c9401c86d1015603647b287e91ec23d9c0bc8e8f217a095416382cd0c9a08ba7b3c1ad0b0a0f7c7b346d180ca1b1c37481a702f23a3c07d86d09e1300440728dd182ca1c461b981a683ab00447a981d51e12391477587111e0a05a46e88f248dab1b5436b86eb0e12045c19181989ba3033c6e847119c8a07ec0758f5321723a3c07d816b051e0dcc1678f25042e1c447b480d30c9a3d927b5c62104f13c260ea81fb002203ac8a141d59ea607547b580111e0a39140678eeb02d203ac792913d1e12))) (q (q (ReplayFast.packedGroup 6 0x1ad438a913702a612940ff81b303ba077c2c881d305b20d241858729066d034e85f81d5007a01a40698e49076e3bb405480ab00223a4c0b5828f06e63cac098c0fb0366045c37386fb214a05448b581dc81a742fc00881d5007a01a47828eed01563a4c14783731e5606cc80a8165022e1b9c37890a5231e077475d83031ed101a601e801100d2035406c80cd01a63b8c77b81311c4d052e0268332826301fc14787e91de60f841ea83df1df63bc477c864d0886161424940d3807a01a406680d901aa032c00880d31c6a397c1b9857c823308243ba40d3807a01a406c80d501960044069804d026234a41998f1681a700f403481d500220824147807f01b203540db80a70156032c02b80d31d023c5c07d80370fd23c6c78985b1219a1f6438d82550d6e0de4786804f22ad034e147807f01b206dc05580cb06e645ec373870d01a600dc08c814b1d6601747aa414b851e02ac1b9917b01f61b9c0a581650e15052e1b980cb034d046607d8f49022e0bdc85e81650232075c12a839b013a013c7d540d3851e01fc75087e91d3a3a8c1ea85b11d321f64027817c8117119c1e34069807a02ac0ea801100d23664147814b1c4e034c0678ef71dc60dcc120808b217e39d2120c1fb04160ecc77d414b9a4a032c023814b02623b8c06e83331ded052e02380ab019639d40a584471dd239d402180ab019642f412a839482973ba4021804700fe0a3c02d8373019207fc85e825501420b1c16682270c3e121c327408b8e4e3ba2034c03d03aa00441478069011618c46b780d3019e37ac6d18373029601a404586311ade033c6d18373051e06dc8b08d8d212a0c0c3ba871d04811b1e097854f030918c602486d88c5f129c26b408b80d2022c684804d019604c46d180dd1bd60cce8c183330d65111e0658eb8866709c48b6413182f21c42034c28f036e02a4055813100d235f489c8d6f01f6034c06786fd1bd6368c198837306d60c0c120871d0eea052e0fd820b076637b2034c1b7014e02a4055805702961cbc03480fb0dfa1aa419a8333088e18bc0678d151c76010c08b86e70df6429435a81530eea433425286910b223fb2317ce350e4e3c02223cfb9019e3eb20a5c0cb06e645d480a4131851e02b405580cb00fe04c46be814b1b4603746f58d350fd237bc79b8de2848302b405580cb0e561f2411f82551dd60b320a5c28f06e636c40ff917b0dce374408b41318196011c75c80cb01563e1c03f828f036e04c406e82410fd20e5412a823f0fb21cac396871d215e1dd4181844706d60cc489b814a888f011c15990a2872b011c8984241808e02ac0658ea11eb63d220a5cea30b623a72098c0471d023d6c780408b8196013480640699d02033c704403d807a00440ea806902963a4c77682090262392401a80650d8a1bc48c78ebb01fe090436386d30116095403184471e0e062c768836d072a03cc7618f84872b1b143b0828f072a0b341638029018218dc11785f10c9a0f1c7c58f851f020a2422e85b10c5d111e07f80ef06e644240a0413182963a4c1478eed00fe039409881791e0e0e548818f2a872b062c03c80570d8a437c378918f1d76391422b844684833bb40b281311c9205a47478f068263052c74982091dda35040728395013a027c795825504e206cc01c91030d8a1b1c378870f231e074c75d82ef01fe3c24098414b9dda082401b80650d8e1ba40a58240888f431c1448f8a8297082401b80650d8e1c3c0b2816b1c9203941ca809d1e5609540d990e8811b06cc881871903b901a601e81d500220edc1478dc701d63bb40a58e49011a01a41638f6b059d01a67768e49011a03ac1b683731e0e062c0b481990e0e1bac85a918f1d7601a47498241822e3caa046c0eb044e3cac7c48241007e06cc03c805701f60bdc0b581170dce1bbc36f86b50e2a1b5c1bb81d7011a16842118f7d00960ea21dcc2db05f90ede0ff8f2a84831ffc749414b888e371a08bc0fb0e1500f60ea8011007a045c0a58e27041209021d9c0f32209090601a8d271a460a140db80650d8a42948718775048208fc1a4814f85b21d3a0a5c209022e052c36291031dd1052e072807f051e0a148528775219a0c247558e4508de3bf42d88ef2822f082408b818b050a06dc03d805702960ecc7cd8e35006a019436290a521c6433412085ad029e1ad41bb8f1b0b623b3c78943b38da2052e08b828f00fe03940a58eb300ba39147aa846f1e920f6c7a2414b81ca01fc0c5828f050a06dc88186c50d8e4294871917b0dd21dd41208373060605240a78f9b0e1639142b28d451d01045e1048117051e1b741dc80f30c62052c01a80371cbe3984704414b836e0a141d9824100f6015c03286c50d9642943d5917b0e1243341b686c91da206640a583b70d6918c614291770daa00d4768918100c90ee60db8285076608fc147807b00ae18c436290a50f561dd422b830307723914376c025027d0ee61dc8eb28dbb045c368c28f050a0dcc8bd86c50c610ee6142807b0072097c70c8e3501fa0ee2318d10300ca00d471d41178c620824147807f01ca0a1402b807b0da21b143d584571c8a06dc871823f04aa090419886cb0e124294378877506061b5436e81171ccd1b7614780e5009a02740b2915d03311b568948eae8da3082488180e5051e0194019807f050a06dc03d80571d66) (ReplayFast.packedGroup 6 0x114c3238498875b0eac22642378a3a401a0a7c517200d0046008881c80eb15247864011902a211c7b08011101a3be433d883906921aa40a6814e802320543a78815108e3d84008885500ea234418d88930d0e08dc89988b0846f1aa445e83490cf6234446787e70f0202241ce8ec30866186423d88d280eb20544238f61002221541a4867b0d5201d43568759029205342ac88ba80eb20544238f61069219ec35480750d5a1d640a48559119101d640a88471ec2004442a868d069219ec354885b1d86186435e87ed00ea22d445985db0a1e1a6a03ac67b06921aa435687590052005442d83ad029205342ac807482930b6419c407581120d2433d86a90d7a1fb43f38781010a020c376807f00ea020446588c7073a3d247238e170866395c7118503046e03f422c847f029238d242dc08500fe00a400a885e90ab021403f8029002a217442c885510ae216c430885f8c363c9242dc2d90d1a0d2433d86a90ab2216c2508fed0b1a217a42ac2d90cf621543b2886090ab0d2433d86a910021ec43f3878b10be0e7418d88550d0e1acc30c88630bb6168c70fc6690602044c262401185b2205433d876500211d3e16c8f128023205442386ed1ec23d9c2a4853f0d620b6434683490cf61aa470f80111e6e1d3a70fc0850106216442d886109423da2008c2d9069219ec35480110e9f23243a740118d1a19ec05f808500fe020c01380810c2a16242c981f90022387c04488011fda384c3d885291176232c46385db1efb0e742d14e1f91563fb425088ae9c27384c1848e1e9ed318542c48fec9ecf0b6433d831b11263d9c3b288d09ecf1ac404280830c2a3d9633a82fc9ec33c1441e4f5b873a1f8e3f18f538f1613027a6c55108a1195e1608656908f207440a88470cf60d2435488410d7a1fb42888f498d1a3d2434d4f4b829a20e27a4c5db0b9a3d22423c67b1e56211a7a4cf37010a020c46c8f458b26185a79bc6191d853cae16c87649e1b187c7864f258756114a3a2c7b30e893c6e03f808305763baa782c07f01023c1278cc5470a261c1278bce7b02d237f2789c67b0ec93aa6356870302e9225e0b68ea890cf219c0e381cd10d5219e43381c9112d1b0e11c86c29e1b021403f848b08a13c1e2c685a49cdf08e473748c991922182782c54b03460612780c5df0b493bf61ff852a9df712842614ef9810a02042a08eec9def203440c811510613bce2c6823907fe182a778c7470f191b1e03f8025002a020436381809ddb12a429e4edd806a0192736c07f01023b74736816d1c3d34863f286bf0c7d1b0e354808301020cec69086c29dd7188413b4ee98fca3b8e3d985a29da307246a047658d520d243b24ecf8fca1afc32148c9829a2322761c0850106184a75dc6a90ec93ae624c84509d67021404084af895e14f2360c6c1098538a60b681671c513abe25086ef8dde2002755c73109813a8e33d869b0fda3a863d786bd0cca169271cc16b1c712a16548839915091d9611c880888bf06fc0e08678880f19e40e0834286fb117c1be83bb0eca101a74ec46106fa16c41dd4e998682056a21ec549087a1aca749c0ef01913a3e3268467092d3a362c685a89d031afc3f94e758c2e186c20c4e6781e2038c7054e6187e20f9c7634e5f851e0daa72dc08305260322724c61b0c21391607c80fd1bf138ee08681629c6b01548594e27812a09da70cc27f054242ec11e4def84fe06d412b823e9bdb031c05e81f30032428a6f1c63d054937462788dc788de0f2a684c46b1a1136c61a08da385260daa6ccc34120850b4613880e501410b2616880bb059136362a8809b031135f61ba8f550b0d350e27f90649a83162c2d24d3f893e13fc2614d358f721eb2694c58b21a9349e2a386b29a4b151c26b41338202056a096c133002e04b2691c4a909ad345630c86b29a130e1c1e3485188f63eba3ecc7b10f850ebe02883a8874b0e9400d83ae8f931f9435f86448ecf039c05047318f161f9a397c54109521362396c2dd06851cae3c287af0b4619a4260472989521372393c2dd05fd1c663bd87a28e2b0b043284711894e136a385c7e50f8a182a382c4a709b11bf634386b28df71e8c2b646f38f321bbe3c384c28dd70b041ba46e98e061ab2373c12309b91b7e15591128343068406446dd824a0bfa36cc2bb06e91b5e86d86fe8dab091c30846d38eae1e7429746d18ff60b5c86d833a8d930aec32946b785ae0cea35ac125060118c623e842e8b6b065c0b9459188d2124406444a58b1a182a223c61d0d65110e25085308013015c3b48767210e431c00481de876f01fc07180c88767150c29e43958b6a0e2e3de87dc87131074210838120150cce078908e8617164c30742418a9606220eac047013d05f6311845282a714e47ef407381d601ca0a8c257036a435a0a5c2cb018e125a098c0512259045e2cd913481f7153483a40d38a9e1aca053c4f9028101a614782cc80870e2c1c48678807b03ac3ff40118022075401e80cb015602a40348d410086371c06a80d9019a3c1c7c28e4902963bb47958e9300fe3504100828f06e61fa47c083e11f12193416682710262160c0b281ac808701a401e80a7015202ac0ea801101a63c1c02180dd1f0a033c7248d410196011c19940439e0e3bb469f8d4300ae3a4c07d81671e5606cc021811705ee1b9c37786fb214a)) (q (ReplayFast.packedGroup 6 0x12e433c4e2b82da059c7154da59b4a0f9c1f68fbc9b4b3e941f98fa88e0b153c3824da18a4a148c2a684a709b9367e6cf8da5079e3682801c3cf1b1d3e061ec8f809fff08e47ec4fdf832e15ca7dfc0d7040a0a043d58e350d8a000c0324fb99f723e9c1fa8fa89f730fac1f68fc09f6f0f541f083df1f653eb61ef83db07c23f1239dc28521990236100808c8e1f1c3c39d4ed98c421aca6f5c1fd1db110a66f584291ae13c2e78583db1e1d3e6e7cd83f107e63f027cdcfbb07ea3ef27c4c6b90fd53e061e98dda9dc31a1c7fa4e259c4a3b840b58e329c4b05b40b38e249aef104c3074d758c46026c22a4d619ac235dc6ad81691ae935867c08d6102d636527c0c16d02ce357a791c1cd0b55378676083091eb120ae18e880e8fef401c3fb806100be016c6f08515107611e47c08f891056153434f8f9b0bde203c450883f0dfa205c0e58f231f3f08246d74de19bc21a7a7cec58b0b453e5e24f84e49bc337843fb8f9b101e08247cb4f9b8bea3e027cbc7f700c2017c011801307b60f9c1d58f589bc31fdc030805f00b6008c009882f1f0217bc42183ab107e0e6c6eb8db90b6237827c5c5430df93e2641d8f8108f2187c4154d7b80c235ec74bc3db07ce3a5a6bdc06100b635e66bd83cf1af13e1e011801307553e0641d848110913dce24f84c08fef1fdc8034f698c3e12527b0c06100be17127a5c5450d651fde34f8683018a02e43fb8f4b1ec2126424a86471e113d8644e8f670d42018402f880f10363d847b285c69ec3018402f88431142076c7b14f4b8d421a7c06280b900c2017c02e805b03f617cc2fa849911423d8c7668de50612206c1b081af1f7e3c54144818d01aa04d2450c843076a20ca3fbc4fd0fed22767b083611ee51fde450869f0d06031405c8f4b113a125432686471ed20d843fb8f739036203c18c88168fef1bf43fb83749ed3030c00f80131ec23d9c1b582dd230e0bfc2a8812a9ecf017c02e82db0629227602f805d113a0d8418a82db1ec3205c40783231049227601180130756017c44e880f107e20bc104839b1eb9227601180130756017c02e805b1139228634f85f51e9522766c78dbf1bb60c2444e839b11413d2e424883b107e20bc7a4c86d0df53c96347916709c93c4e24f84e50ada1e3c3d04f0d844e01c276cc281100d3b0e339867703853a560d98e6d8512077a731c04b00dd395e81083c69c8723fc475832511c9388605e81ae9c37164c2e045398a72058a709c35d1a7b15840b14d1f837a07c209ec18f01fa04f2467c4b111930e3c33c48c78206006416f8128918b02e405b838100a200c245ec687201122e60c282410202058a459c79d0a591e6e3e2879a91630e2480848af929623dc08a89a8915b202c4178115102d22ae02f81f3004e0322451c9210112239a44bc9650b9a258a441c7ed0f5e168a440c6a705b20534829487d8d121a6a43dc4a70cf121ce1cd88718b1a168a437c3990bc2168a436c50b0bba21ae1cd872a897f19a425f85a890ab0d5c42a48698d6221960c28183009a0282431c41308a521862e7858b10bf168c21688598f021ed242ac08910a71f943bf8432908f0b8408f82fe906b40dc3e646ed8c46026c13b45f9810a020c74a45df8022177c78d85e98bf61a7a2efc0111e3617e40088f1b0bd2177c05f802703e2004437680850106213c41a8869108e1874309484790da21bc3138ed906123dca41ac32110391b0e3d887d48bbf17240088f1b0d3e177c2f4c8df11460c8443845df8bbe176c2f4886a8bbf172434f88730bbe235a23fc07f01060acc13940119042207423f8011102a3c1440688471e0a1bb4361814d200e020403f8e130112009400a85190256225c2c08585105a0eb6042807f005200541d646c38ab220e2008c47f1e0a2074008888310ca214c41a888306923c1443282d9029a215436188dc90ab152430d907510b5214e37680bf010a01fc0418027010222dc0448853047223742ac88cd029a384c7a281f890a701fc04180811c42053441ac559119911fe008884f103a1bb406080b700fe00a400a884710c211fc41a8855200e158434f84fd10be12541d38853117a231445884a1072e130446387830f2a14ac21388b306123d72429c6ed103a211c430847f106a00a400a869f10be0e9c06080b7092a214c1a4887d10c621ea429c8550dda2074423886108fe20d40148015200e1a7c42f83a7018202dc24a84fd0ac21aa442c8863115e1284429486388f20e5c42ecf5d06123b1242cc8ab08f215b43d186bd1a3e0c2469e4857839216aa429c67f00fe020483487e703221e2c0c08113098511fe23f8ef90d42220223fc6a9018202dc23f885310ba0d24803869f035213f442b84990c9a0dd242bc8590cfe406c042807f00520054240847910c6215c30f83ab089d11fe4308847103a1bb405b8025002a11fc0d4812b1e96225a440c0c10acd11fe42386ed00fe00a400a8561110222e434f847f115a02241cb83a7118d11fe2a1847e918f385c1848e42912f020403f8e131cda0c2444b8e62906b1a8441a48bb8d2222d62c5867d1fd922ce4598e1b084a385a459c42708523b12449c3091b7521862708855818221542b3485f8aa211fa42ad0071df21472423c69f017e009c0f885f303f11d3e23e901a88ff030405b808500fe00a400a83ab089a) (q (ReplayFast.packedGroup 6 0x936126834293ef0d541a989f6a4c30c9418d8956a4bf11e42b6525d9fd21a6a532c1cd14c907be0f785c6a4b71a14784c61f1e114966400904da09a1ec417d92510b51494e2a084a924a5495e18d8bc88b6b02242da5255862e2b6a929c4d70e5e0e041d752518726044c26e524f8a8241d2549c3191525493634182e30cf1492e2518b0e8d9318843645249856e09ea183c507060d2fce18b8bf2a48f0b547ad5245839a2b5a921c39b248321cc7a9cf530f6947f6250849f19c1280e8fe89ef069e280a839c34d06aa0d4c4fa4b958aa241ca183cfd50f321e443e3830709cd2e361ce905696e72e445c68b7323d22e528d4d1a9129d48fe1ce8eaaa47b142c1cd84c0a477051c11a8342a47312847555237873a1caa918c353246148d61a787e6a46714345fc5231839a4762917c31f15e948b61929226a45708d425252299bd637fa8f9d1f30f69489e18d8ac8a417482c64d522585aa1a4435c4b438d122d0a755c67f1d55488e16180c8a363024c8d852218636259a90fc08702ed48761608652a437412c1ba52198b9e21ca90bc48b0c9d485616182af0191484e2f08872a423065c4a4520f97ba0c5c63a520d886221642d4520b862e300a904c31f16c9481e556831f156148163d88ed10b49480e1ce867f0fce200489387810f6210c412f8e3891930e3446452018bea1a7a8ffc31f155947f61ab8351156147ee1a6835315e947e63d88e38a2ab45545bc51bfa37e2ce28fbc74505f547d6073809ea3e71e2c26351f1862e2f428f7c31b176147b65ad831f166d47ae11981d504f547a623c8860a3cf17bc2e047318e62131a8f2c49f0ddd478e1ce8f72a3c30e1c235841aa3bf1a9435e51dd862e2fda8edc1470a5d4766352858d21a5475e2328498954317b42eb8aa0a3ab065c4e651d38ca60adc2fe51d1863e2fca8e7c511139947360cb88fa8937126c34d516da2da324a373c54d07461b9a8e5c09508a947260d188b8a38f1e5c37d51c58f8a12928e1c02b02c547061928984a37f0c948dec31b176546ee18d8bb6a373127c3e351b7856609ea59ccb5d063e2ce28dad19d16c546ce18f8b3ca36304bc0c351af805a46b600d812ea357197c34d514b871e108287ac6df0ca528368a58a0c8e17131432dc78b0f69196638586590cb6182c3cd85308e171fec385879521e946a61928990a34f174c43e51a58bce1a6a8d1c31b1781468618b8c0ea33f03c424c519d863e2cfa5a3c31f168d46662ed8640a32f1ba40bb51958b16172c7745191890240928c5c1a906e9461618b8966a027404c33c47f9896619e23e7c7f90f9d415e250844320ae13028c1c39b0e561fb28c0c11511d545fe18b8bd8a2f7065c8345177862e2fb26a5c39b1a951b4634086d08d6f0d1c35b475f8ebe0dc2882d105111545d61da85b2a2e70e6c81d5171878a171a8b7c4fd200d45b618b8bfca2d71a0408a86eea2cf0c94889515d9946456e18b8c0ca2b30c7c5ee5157864a320a8aaccd5064a31ba514c34706aa28a28a8c50113691c2e352870aa29f065c812514b868e0d5451647d98fb216928a3c321127545163f6869aa20344045a5834b1405450e18d8327120944fe89f8355069a28d289fca0706a22d7289ec67d224d44ee2ee8872998b141466251398a0a331a89bc1b90522094a89ac31f168944c64d88507134544be1a38355144944b64a99129927e0c7c49d46d1868e1b42893c6a50b1a1c2a368c6a90da144961a38355069a2882889c31b177d2d6635486a516b1442628684ff1709441618f8884a2030d441a28a00941b2d641a58a0c9173152c45c40d1841244a203bc0d100ed429e104912690c30e644304de381be378a819c0db214d081e1039032a12f03b43ff4f9b88e23e6a0b8c34b02e13ee630e90969f030f847c04fb79f6e3ee21d6c5490759218e2a1886290f71a1443d4e8f81e63a3a749c28f1d2535d62a88d7490b7152442d508f8b963502036c0eb00d93fae2dd908e9f070a447f54f7f9f063dfc1ea8dc8a1ff17c41e350fb820204a287ac6690a610936149824ca1d711bc8bf50e988fa15b27f3c6810d520d1c3f24269839a09a2133cfe704cd3c060e58f00a1cb191486fc191052e0dd286ac519200d42162f9869e9da3172434f4e758ba23b4237cc28d03ed078618490c081f339d430840a98612082407c80370df2422405880a9210a078237cc03704121be481390870d9607840558064a19b19dc18a50c381ce028a860c1b303fe077285ec347068a24fa51bc345069628da625c5db0ba6312a773c325127938e61ce8e8c9c5738ac71c8ee6a177151c26c4fad8bba17542f38cfa9f370f6c6d247f99f361fe23e7cf9b1be61f3c6fa4f9b9f5a3e6a85cc4f9062942d62f585e71549427e01a909e8a73043c29c41d581c20752859c679223642be2cb8030a15b0dfc7fb50a98a1a3a8a820c1b92081427e066914aa13b03a4038509b81aa0192163c61b0b32104430741a781de069c0d782c7059e42662a58ed8a12f091c13a508f8cde19cc11181bd051a07ca845c04f013903f603c80fd031e427a833c04b201941960758f0c80df01c403780bd00360f12829c34d05aa3fb2736c5b11cd940de2a88188a06b153426e502b894213026f5c1b31bd540968338572a043149c2b350158a7605722bfc57f0d6536c61818db09f53) (ReplayFast.packedGroup 6 0x21ca8bfcac1157212849848abc9e930d3c14e84810f913bb62408f489a872da45b08b6516ba2dac2858ccb87361774250924098ff10b42a8868302b2332c2548ef907661b9c20787f7250a4a4c0928c7e9997158411b4cc5862e2572644c31712bd2e2617786810aa205649718b8907660bac21f9305030e06440898c8920d20d341a98d4315ed32264c2831712b5321e87c879d246931fe2a88563257a09341a18019004200ac149845f019212a48d84b918aa22e241759305032219dc1d9843f030e044c4a1867f20d2350c9584b89a5860932221c4430f36181a5bec02f097110b61ae842c96e70d4c0e6920510011c6697592d2885b0d948118719085a482c5c8442d8e3246b481183650d4a252c3408b73069a4c9423c842d16fa153c4e181590952406c29e84fd24a52df66658561198a406a216c681069a1a9423c87e70f3a1e041ff842d1faa0e4c8bf854f24f226da5b9c6810d4a319457e8c7124760d4c2a787e70f021e745b98c870ac2406c2828c7e96e70ffc2168fd5072649e463f47798b9e350238cd1ad20460d9438c8eed0ef22dcc1b2918496e71a0c5c48b7d02b2151425486b30a7a158c31283fd23c2106c5b9838f23cd1de61b28eed18ea4ca46448c6716022efc3bc854f24da15842548479039a0b543328c83209a14143d2856c9ddb1a9c3bc9185129d1de65b48c67160249b41cc81cd1da2407a38cc67d235a408c1b286a50ef23bb498c847907321c641a693168e330e6423c86a50cfa1c6498bc8010f6221c42e486a323f713f480d471988f20d3c9598ab502b215142b084a90e324ac2776c6a50cfa4ca48fd87e710021e043d8931708f20e642168e8d07fa073457a8af90a9e056477651fba3f60d4c2a78af915e605642b084a908f20e6457b87198e3214f2994cb5d16c22d6c2a784a902b2158423c83990a7a2d7c38cc3fd0a0a1c625b3c5c924611de6352867d06ca2d9c98c847907320ffc216877d0ef21dfc3c087b10f2a1f9491a88711faa0d3455b85c9156a14543514b6796ce1a9433e93270fce1e044c1847907320ffc216532786a624925b3c68316ba2d6c2a7847907320ffc3598861085a18945b3877f0d3a1e9c98051ada0460d948d65325862e2f2a98bced1262d4c8e7689230a35b12ec8d693231386267496b89d8a6474c6c4c489c70cfe1a944cc8947125a0d340e691f9a3f2200298dc6a709424c8c98c839d25ae142c755834d26354c8e9918b690a160e6c9369238a6474b5c4c1523b88f23192915c51d1f5d449e285925e8a5f19f41ff86a70ff6449c91d852ea0af0ffc1ce902b20ae1e240a387c524560d0a990d11b07514c26285924296df2e1c5c08b6f256609261ce8248a35b05642a292e3261214f4126856305d6106c8d69284a63f1a4c7f6531d8cfa48c298dcb91254a0e7491c531992820c5c4ac531798ca2bcc9188b5aa62b09341a1802b005e12e422f53138cfa4762297c7950a5d4c461ce930fa0564c3632d85aaa6170e749205309803200ac976530788f610b2982c183030a013409752358d4a48d283cc39320f14c0e1da8fc0a60313f42b652ff8642255a740ce810c894bee1a792fa9d9f0a741a78ecea5fb12c433c52fb90024be63c392f7a5de130a97ac1130ff93fbe7f792d2a5e71e5429652f18a0a268a977c11305fd4bb609792d0a0c30e5c23c850b20c240aa975c7990f0e40aa974cbe106322a52547cbd506322a3a3edc7a90fb54b8e0ac854525c54b9e96892e5809e061a297c3ff0a5d4b0e00c802b25854b8e33b84b7049a006496152e18f721f4296fc34f16d945de27f9176a5bb11b420d52db8226060a96cc39720752d1e5a38b6aa5af12841ff850b072e11e4260842d25ab1dfc3c452d3894214b2968c183030e038c05052cf8cc23aaa966c34f10014b2e9348b6d069e2b12666c6a70d4a3332964c68d0d122f6a963c50b17fd4b162888c6ea58704bc9424b7996f22e3c2858b7e96f314442878b78a583143c5eb52bf864a0c9c48452bb93aa142c4d8513186462472896d28922593ae603f8085016e030475c4249893e3aaa0e1c021038609240644cc39986142c8984cc39986143c95d4cc39986142466a52bd8102009c12652bb8a02339295cc31b1241471e8e390f8a56f11b420e52b595660d3c5ad52b395720d3c5b052b1956e0d3c5af52af8d4e1a945c452ad8d1a1a2c59d52ab8d1a41b2954c2dd0db94a9e2828944a54b2b041a78b68a54729bc1a78a5aa54325242838944a53f0394165529d8a46135a94dc0b7035e1b1a94cd293006205560aa824ca52f14244da5295817a159a949c2e905d600c2948c08100fe061a947c95706322422946c68d0d162ed2945c1af03094a26944836d24c20c5c4b55289a4c22652943c4811fb54a160c1818701c606ba678c6a70d4a33c27f9cbf717a23fcc60652838d4e1a94644528192c20c5c4c5527f818e159a93ec7fb0f2a3f8293dc31b12c11c6621687190ad949e6253851509ad49de3408eab0b3e414a93ac5f30d4549ce0c88182a4e307341a9901ea4731a9c91c442f88fa02242174cfd8bce178467e4bf397e63222937c6a71fde3f52936c34d06a62c02935c61f221949661a981cd24b1034e34280d28cd719ac17d5269869a0d4c58252678b2e19e2932c04d24c7039404e51dda3ba32320f7c67303dd))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0418f8a7a880749a496f40fd81fa27341ae840301fa18ac1b28afd063e2b52315c40301fa226c3158b3b06ca0c7c1928b4096772d9418d8365177518ae3158c9b063e0d94601462b8a1a26341b2867b0d4a0d3c400831f05ba2cec3158bf096770b74746849d25f1226e183836517b1100e07e8267885a277207ec35d01fa099c811840306ca0c948da440396c60c6c1b28bb884cf4ca407ed02304ce03f4201488981be3862201c35d06ca48b490340fd8806099c07e90230ac20d741b2856b11121434446c34f17312226133835d06ca222418d8261177d222620180fd0ac2408c133835d06ca15ac2508889168e4c6c1ae888d16d2222c30f93090b921d72444c6371a8515ae1b8832523650dc68dd8b6084cf10b4811835d06ca099c58292551589099e1b2835d085a03f42b0840320462ce42b5826722b62e6a133c3650ac20d74133856b0cfa0d3c678880111121ec4250858d23ce2cf47778671257a4c2444d81cd06e1226e2e4861f11361d72444d1a1173915ae1ae856119e22db46518353039a15aa3aec6511eaa193a2b5c58d0cfa20043d88371873616a2133ccf11672099c8ae8b9a84cf128433e8b3b069e0a7491a86bd23ce1e2c3ce875d06e2064459e855104ce130c08988890305099e0c892350f3a12842b592d30a563b3c0a3860504ce061259ed1f116e92cee33e8b6d0bba48c259cd1dd17152b6e32f85a49113051c9694885863e2b5a38cc31f15a118ae25092f889cf2fd47778bc689070e7497784c684bb2edc645868d1dde1a6c63092370fd9096633e82590d7a1fec8ec87d30f7e190412b860884b309643e987af0f823c1c12e860888070d7498c4401863e2b32183c31f13090ba61b28bde839f2f7c98b8c7883871f1c3cc40fd86ba408c07e842d22aa070c0e7832506ca10b481180fd22aa070c8ce81cf885a33d46728b8f039e0d945ff41cf893e1634352867d038b1a4c82941c3992e2d8c1b2830681fb03f40e1832520464c6407e81c306ca44d48ff92ad039e4abc286867d069e48d418f906d0f3a221459e8b3b0bb6479c87c8fd5168e47b40a383fd0389073e19283650a1a44d41b286a523fe0d94956834f063e41b459d85db093e2d1c7558b39073a47b20e1c0fd2632408c21681c3039e0ba427f831706ca2fb2174c42d039e0d9433e8cf124d21f9c3c591dd0942130c089831719e2321c7f981470aa249cc83441cf99e219f45628b85171644245cd834f246a479c3c5879d20d24b4c5ba8d3f0322051c2a892da838703f498c9023085a0d940e1915b085a408c98c80fd03860d948bb842d20464c6407e81c324d20d9433e86a50b1a20043d881cf039a2c7c8dc8ada839f1a94216836501fa4c648118e39062e0ba45e841c386ca19f45628b49170a44245cd834f0d26127c352858d1d563fb41ce82d303862dd207ecb9126322e2481180fd06ca073c183d113244e098633e85e12461073e941850d0cfa222c5b48b35255a2d7c5b0858d093e0c1c1fe83ff16b6154430f81cf028e07120e7d1c720f21c620e2ceef0ce2055430f85510686093400c802f2362396c24383ab089503f61b280fd2152489a07ed2830a1a19f4558888916d22dac59a92ad16be2d842c685db093e0c1c7f4869b20da1004201825d039e071413087ed0fe61fac3cb87c10d7e1e3c29686090c8a139c315848301f92e461b2931917121434811867d17222ce48de91ef15ee2c045648af30d16127c352858d248d47be0e6835323de459c8fcc67d0d4a47e28decb6916be2d6c24f85e126152e461b2850d0cfa2e448548af716022b24581868b093e1a942c682d50bb63e267c4869aa15319f40e683532346176c85492310d1a2efa5c8c3650cfa2da45b592ad16be1a942c685db093e41b434d930b0fda4ad43ef82d303852e2698c90230cfa10b46428ca3160a2db424f86a50b1a0d4c40087c706ca2f0a59cceef0ce2070a462c36516710ba60ac8545038619dc29e82eb05d20d949719305250a024c07888c508aa2e245c84b39864a2ce20e1c1590a8a158c95e8155068609348208019038246c40e14b5d96ba0d948de4fe98d363fa478352f78f0a4bda994c42d13a94c9618f8bd4990f2f0c6068adb17da321c5fb531986ca10b44c2895b262f0c7c4d84e8d82b20b7434384068e8b1d1474647dd85aa163424f86930fba1ecc7688f06a2cb45943d651e78d4a479a0aac02b02a94bae35c87ad1e0d4b8e0d79304885b0d7421652c38f62423a216d2c306ca10b494052c3885a4ac6811894894cb072c53247c785aa1a4c3e351b985aa1a4c8dc5293828e060a776c50b1dd94a3e3b987b4a4f313fc8f1523b8aa249aa905cb65069e2af2901c39b1d55479e1ff92028fb311f481242598b1a190412c82610fb21822133c08704cd46b633e8b92a30b4a3c18b8323120918262c686089e930d341a98afc880f101c1264b938d4a40744384267869e0a74133442d86ba10b25b3c1c9120510b61b2842d17262d9c18b896296cf1a0418b869f12ce2d9c4904c7f8d4e1a945904b93885a2634492868126462642216c42d0d063fd430f8c7f172625444a5893f255e19f434f85c91e92247a5c9d2a9172545fe3618644972731fc21686831fea187c8118d431726250a5ccc39b24712e4e33f92af0d3e17248bf834f1e921f945cc8b930f66) (ReplayFast.packedGroup 6 0x98412e858d0d4a055417182dd0ce20b4c01083711dde0e3c20083250d4a1634200867d23da0e742738ab9155a128434687e289cf0d3c8f3856a880310048f79226880319f45b08b3516b612843468f5a871f19c4777855686e3055417182dd00420dc419291ff04ce21e45a3437184ba055417182dd05a600841338559080219f41b884a1071e48c42ed91a2871f1634352867d16d62cd42ed868d1f110976010815505ba0b8c8df41558a5a008412e8365071e0554130c261063e0c945a24261a2ce2da20aac36504ba2ffc95e82610ad6415c446922d02aa099a130c36504c210069138ab084c30d945ff92bd06e2415c133826102ab47b48828154871f0d941c741558c3e0d9c0aa438f804214b48df825d97fe0d9412e8401071e474444284a10d4e19f497d438f8d0e3bbc33e86a5071e128482b92fb063e2b2a1c7c6370e321a1c33e831f246a0e3c273440186ca2ffc66691590d0e3bbc992887f080121de2f8887706ce164243fc67d069e0c7c91a87e5178a1e743e283ff094a08d48ed834284bb26144c8868706ca2ffc12e86871dde415c4c1425d8c6e178412e48778aba19541b392228a5b0bf4010852d10ee0c941b28b4690ef2dac18d8365178114b65ff82fd004221dc462852d063e0c945c4452d84ce0c9443c8ab9094214b243cc6a50bb619f41a7923120da0d942ad92ac90ef00845ff82fd16ba4a0c2ed867d10ee2da45808353039a200483687b115b521de2ed887715620d9491348778cfa48c46658b6090eb1a2c83647dd8942127c63d42eb92b61a5498b402180420bac133855b06ba0b8c16e82d304ce1564965928919e219f45c58b9b170a2d2464d87d58b1a4c7a175c2670a960b74175842d067e4c122abc2dd05d619dc133854b02b214f42ab841b00364bb23e1c015025e4a42297c5dd0c8914b61248ac28907128c35c44438c4e45d2216c57b200d0086010855b04cd100e9748b80872b2a3c5bb438f8f16120a174d2f30ff509362c6867d039a0b5497542498736177492041c5a62e2f7a0e1d08d211d06c62c681c282ab122c2ae80c9012622c2010c35d004205540e281b1162a2cc482b8b0c8363055401081c519361a9c33e82490b1a06c417792691002093482b8c6906ca2cf2126cc9b0d4e33243e382e8849333746518cbf069e48fa0d8c1550042071464d8bff0cfa092482b8b7518d21a1c91a93150f3a06c2124cc9b16fe31e46548687069e10b498a41c58d4e0d94124824d0f860714589926d240507163e186a70cfa16340e2905716122bcc565834d0d2649dc3ee41c5959a2bd40e28b0e849b0d943538353049a483c25092028493092449a892920ae408c559424984920e3c25084a3198d0e3e35389ad07363aac81192a48493092425084a318d6329c1a7852e84932ffc3419315028e19f41249057071e22cc91a438fa0462d6a124c52d0f3a48d44c2415580422ffc0aa889b19e2333c6708249195d05565ff867d06ca05541c78b2118fe2b445888b171616163416a8693093e3d6a1c7c36517e6093633e932282ab2ffc0aa86a5138d05565ff902316de2dda010c35d0806110c0aa86a70cfa49a43fd8795193600840d8c1470a590086133824d0686411c010855d1cb505563538bff04ce055495e867d0d060d9464386790b1221d43e181b110f221fc0e28876836319f435382670a9649ac3418365257a05545ff9315190e19e42c4836710ea1f0c4448331071e33942ce87d5003206c41ca488996062c740e28ad88fab2cb45808ad716361a3c82947c38942492a1cac1470d4e19f41ca834d0ff61e5429883fd075631821cac67d15922bfc57b82d50d261f1c2e58627072a1f0c3ea863f0c1219040ed888890eb1a9c33e8b728887100c5ff89cb17fe099c0aa92bd0cfa152c341926b06ca321c33c858917e61a942218af915a22c4458b834d05aa1a4c88c44438cfa48c42ee89c888070d7464582fd08862dfc56284031731110e5ff826702aa4af42a5868324d64c540a38c870cf20d9c2c4888b15822ad443a8ac309420e3c6728abf0b96189c9208e190885222e1338683257a05545ff8c8706ce19e44458d429c330e4c1fe8c609117222c446888e9a87099c3418bff257a0e3c672859d00320eac630855d0841339613385972532025c2ae81a1229640dc0288c60993712842518cc8871f446c1c78c6099172ffc6458b81255e2ddc24f835d2566480a645cbff106e322a12cc5cb0c4e0962645c267257a05545ff8687190e1a1c33c8bff257a099c1b382ff0d0e04842ae914b08ea3182643c4b90046446c1c6836718c3152c242844d01263dd2242c48d090a03225ffc55904cd2c8e2a784d88f371e6c7f0426781fa2c8c13382e305ba2fb25fac507136d2fb64b1831b12952e1e18d8b86885b051c5f0426784ce03f659180fd17da10b41719220885b03f421689e697db2c8c07e82dd129d03f61ae80fd16460b8c216928905c60b7449d82dd063e24fa07ec42d127210b433e8b2305a60b74352858d01fa19dc4a9854f24b12f86352927c978f19e45dcc595215d2e761d084dc968317845c94b2396462d041ae8b9186ca49825c7d29321f12c8e1ae8b2297130d945a24b2396822c8c5b6c36522512d061ae8365085a2c8c59dd28912a52c8e36e80fc95031a2c3468be0913732341a78b228c57)) (q (ReplayFast.packedGroup 6 0x20f441d92c70c3e4af448985f10b82170c237829503da03244b082c3063e19544c590810dd54b1e41d883d0eba17c495e8912a58b49ec4a452c1a57a275295fc4d7134d4af61908329256b2584959c36113154a962878bf3094e269a94cc215043245fe8bf85aaa52f11b418544438baa110a949c18f0316360a387c0d704fe06d401c825704220a8438781d2a5171ac40c25093a40e08448494a4d8bb6293281ec68b207903863588276808f011c070528984de0b228b2c4a10b1a0e742d183ff22c94a16909850f24b949f678c85470a2649de02884d6a0a33dcc24f90509dfb128c77e52738cfe1a044a1526d8b2641ca934c54f09b9498647588ff063e239a92cc29503e1495623383ca8cb31a9432c524b8732168a923c67f0d793b7e28c86a29d0b176c5c94e3186be0512711ce2302d6059c7184e239c4605b476f4e739ce6381a73cce0d1cf205a474252419ce205a473e4e739cfe05a47394aab9c0a0f4470345eb8bd62a942ee8aaa8bd717ac2f28d00a40f00e49035235840a427a916c02b0251489e01483a8a447117c125520f88be410a849d0930541481e1088064a0eb151c83a51ff811224e28f8c15b23cf005c8f351ef805a005c30d83a8a3db0c6c4a851e7805a0ea28eec02f005a0bb488d51db80f609fc12b907ea3b31874585429183720a440f851d181d60a3416751c7820e0502403c049025d003e23583870799002e005800f100d470e4c3819711e146fe1c092dca37b11742b651bba1da08a28dcc62104e946d620983b2a36707ac0644ea38cfa3a8c32f865d21a546c609287fca347151488651a188da10628cec1250e5d464e30d910c8d8711ec1cc863f0d86168a8bbd193065945d616085f50dd608cc2d9c0e903510e2e1c585b2a2cf164c2e147cd9fae08aa304c7c50c1113fe27f87cd25aa3dca08cc30902314576041829101910706127824b0382183a80ac1072029456e07685791701456607384650876027c00d8418a2ab1aa41a5906ca2971e143b65135902e452c87c9134a2970d844128325226b1fdc42646d58b261b52898c31f103544a61fe860e914f1aa435288a6a2330b5c1a38338a2270f547d851098ea20cda882c115098d43e618d881aa18b017c02e8675062934d669a85b6a15f0b4c35c46c18d821a6a304c609046a09d2854c6210576194236ac61d0da9378e1418de2a0e718643084f778be23dda57cc09b15f1139e2a284e6940741cc50148638c36218a691c5411a45113e33e9068889b113c358844ca13f1c7c3658065000a077a83cc67d0d793a8633e8ea085530ae415480c890af1e243d98856a0af014481c812aa0a7145c3514ff38af2401a7f6c0f306e93f8617082fe9f9306947cc4fbf8d520d2c35e4fb78ba641b27ccc363019115be0cb856e9f2709ec13c82a904a53e263088f830b8d38fe040807f1c7d31fe7db8ddd18fe37d256cc07f016e2b627bbc2af0ca93dd619288189eb707b42e140e181c202827a6c1a30dd531ee2a28c7a8483068c1204f3b8942131224ac4650929326e0cf837496b7326c5ad4f2f895212b40b14eb380a204ba63dceb318f600c264bc4b1072108067a88df504023dc2598c27904f60aac1294b1b9662325c95f8b1a9ddf4bfc4844e8d8312061408d8e8c9d9f08e41324ec1868a2aba746c0810061394e0408083068539368e1824a9c7f02dc9454d05810a341271cce391eee394c12f8f3a9c7338e412b82631c9938e671f825b1e5d3866108909e9ba70a2c1254d43820e04fa682c381006133c6288850f18693396063824a99c30aec13d4ccd868e4312665c2bb04ea33261498252847f181411f438d871a1062663c4dd195f19dc17f4ca782820c5264dc51125811d9e2458766992f4afc49f4c8b88de0f1a643cdd31f260f547cc4c7f87a6379a63dc545096e055c630d2dd0a792ffe5c2867897ef0dfc5c54bf38a224a5a5cdc315021619e25c8c11b00612e2e16f82e100612e161728b849713222495d4b8585ce00c25c0c46909292dfe02b8fbe96e722cc4ca4b6f8a9e3f74018811d09b12db65bc832516912dae04d8f4c96d314244ae4b5d8a1225125add2c717bd2d265a38c790a16325a5a3c50f25892d166248fd917ed2cf623d8fc89677142c9784b3192a644c44ca4b1b8652240a58bc995162725ac18e891c96230c7c1948904961f46144814b0b8a964432584c103020a19e257cc55102f92b6e16b82d517512b660d7818095af04040c24ac588f22b12568c09103092b2e0d080c9012222e2562c3970a163eba1adc35b01912b0e30e8400916722cc281898680430d741b280209117222c4d64389a0220e2420490169583256c18b89429113143c494402191120084560852c8f8700943e14ac185ba1b74133855b11892a3e2878509161d23162878509134522ce2848c6a916312743ef489b87362e4a446c5011289222681188891675222e28089ba910b22144d84889a2de0082442c501137d00861ae802090ff3b146c4887987b63b0238cc96b0c170c6448e4261827e13ea010c021172200841308b6c8aaf1634437452da4c244a21c7c235071d139e0ac853c8803152c359438f87fa182a010c02104c20d948038b3a8043099c01082610a320d9459d437186fe0f22130d2a9004109762e78d0482ab127c54a402186ba00840aa82dd05c6) (q (ReplayFast.packedGroup 6 0x129c28984fa9b53436c88c472d810602043964d679ace36a41318dc4a5d73b4442752e9805e00b417643b3805a12d40ad83b2a4bb497443852e38bc24a1296fc0e5013d1b0e2ee86c2a5bb171c80c860ea5b7178464e52cb8446171a963c561128d4b06344894ca38f13cc8e352bf931a0c944a552bd9276256c08a88e6a56b103430752b39e360042958c5e112294a9618d895ca463171c2fb522b8b8e17f28aac3271229442607e89ce887710ec0738465092d423684685a2a167162c7744fe993ba17744f44fab92a607344ee4f4f928a23c408a89a29e030b5c11c833a90a318744284ecf8a9a464a742c6190eb91be637c865090a3164c3084609856a09ea0f7c2970c1103f607e89d50d3e17cc48981ef256a2522404c5c70a520c3e187867883df3d9407e89d5200e07bc40485c709e211bc28e924f0acd202607e89d50d3e17cc803868303760b6c33c84eb0a3a13343fe41bb852a07c40dd82fc8f970724783453389e24062294c2951a3d0b0e29986b281fb4b1c4a480fd058512f6584803081fb4b1c4a481ef01fa274418585930c2208d44e6867d107a20ec18f898b0dfa4a5c299835d1f3227044bb86a705b20c8448982bf06ea067c47a834b101103f6965902301fa252493d885101fb03f4161c3b912c103f607e892f0d0e25dc16189cd0d4a180c0f7867d05fa0c0416f8113063e262c3598f93010e05fc02686ad11ea3af43818175029a15044e042c3939a163435282c313a6176c0f7867d097a25dc1a58347068a23d44a4898b0d0e0d843598ee112c2153c2a2899b0d1a0b644d389c1073a12848468870897b4ac41a6835d131503f630189cd04aa12f41ab834911ea03f44bb44bd939a163435282c313a6176c33e87cb24621fec4a490db204625dc11c913d1d0a41b444084fd21b60e4c35c833b097a14a44d38d2313813a1633183368f97273416189d30cfa3a12314c133076507be16189d3139a19f40f7861b0c46274449787cb0c520e4c767897701fa23d41ab90071d0a2752767c1ef0c4624bc30d89d104720d243e5862907260b0c4e989cd200e27542ed88710f5a436c66683371292220616982fc8f9707bc311892f0c36274416189d3139a13f444089490f9627542ed83b920460bf44b0897705a61a341a482390d3644243f647cb83de188c497861b13a20b0c4e989cd0d3e17242f9891303920a6c78387b70e6e1f2c4b08b9312ee0d7418e898a97270d2476747cb86c2262c3e5823906ca25da440c4fd03de188c497861b13a20b0c4e989cd039a0d4c44089d50d3e17242f98f0712260c8c18c87b70536262c4b0873704ca0d6411c89768c53273416189d3200e27542ed81ef0c4624bc30d89d10d6218a444081cd12920ee417e89610cee1a3426b9285134d22064e682c313a6176c0f7861b13a23fa434689610772214695989488c534a9428792be83df0b0c0f7862922de07bc4e6899b134e0e741618493074a274c23d88510c5217747d885f312261cac3b683fb042a4c442b089c090a3269c8a8922a8f8f0ec482847998e564512314c9d5139a266c4d3839d13a6124c1d2850f0a4a214220fc60307fe107c7d541ef933618a424e8673094e12a4440894903de1e644e8861d0ace11b430b904306ba0d949404799939a16344e086a7136a0b0c4e9867d0ace3bf423787990b8e1ec43e38f0112c207b448941ef9102252431484a913821a9c25389b5133619cc24e89cd0cfa2e4c4e8858d0ace3bf4237879903de1f1c4b048818c5212a4253883d107632bc09381251fba27343398b9313a2163447a89c1136a19dc24e867d02a6159c23781ef0b8e25840dc869311020d0c4bb4b938ace11bc23685c70372185a314cb9313aa4b2c16189d3139a2e4c4ea85db0c52211c1dc8f4f12c21a3435886af107a20ec26c8051024a0ea485988f506fe0b74130897717e645527a7c4d306012e4e314839313360b0c4e989cd0926177423d92bd00a22e4c18089489727273433e8f4f039a072c49789130c3a17cc4e88ea505f22e4a95ec62913360b0c24983a906fe0e148be83010586274c23d89cd12924af416189d3139a17747a7cf4f0be6244c95ac31906464ad295ec1cb122617cc2e0517d89a6401a367c01922f918a635886af0586273426b86290b2e19e416f82e5129249ec4ea86cf2582073449746298d62135c26e82c3139a4af436789d50c52047c965c949258f0c6c4b092b3864a4aca367c61d13a2163427e899b13a6124c1cc85dd08f6492c7d887b50be61dcc48983fb042a4b02314c2c3257a18744e886b109ba266c4e989cd0cfa20f441d89d50c5200c40938123129223d41aa83991d0918a64e682c313a627542ed92bd0c3a27442c686b109ae13f44cd85ad06ee124c291839908f621bc36184e107823ec47d287b50f5e18a430083bb0ee61f4c0fd876b07f6191496086cf01ae00e403252bd8d6213744e6892f257a04944a481cd2583266c4e98493073211ec7a052bd925e266c4e988f50112124c1cc847b1cb219be02680a485874af4161866f139a0e641cd899b1e12269a95ed05913aa0b0c2c989d1139a19f441e883b257a244c2f8875d0c4224bc960836113160d3c5a052c1a57a244c2f8905913aa2584960831f13154b0641e883b06c60b0432a83330dd54af682c92c085870b0c82c89d48587) (ReplayFast.packedGroup 6 0x381c0358dfb08d203b40378e0d238e15e424c80730c9a37f4701820f00d637ec3268e0301b6384414184631bfa18dc076805900b604ec6ff915d1c0201ec12b907c827719347018e111bfa03b40ec407380b6383c7b580731eaa380a039c46901da01bc70685790932456c30f82970ca101be0368e0700de0f74707406f80da381c09d8e0300e601ba09dcdfd01da11a40368e0702763ff40fd82251bfe38440ecc06b1bf606cc02d8e6d0e3a1cf413f8e5b1c0104ee0368aaa80df0f44702406d80de006c09d8e0f1ff2006c0368e03070e382403e837f1c0a382c22c81d907c638320ecca6900d637ec06d8dd1238e16f47088dff0c7a015c3d5836f04061ce209dc06f06fe381409d83e51c1504ee03780ed03b101be237805b19160f142788e0d027637fc2de8e0f1ed60fbc70580ed236601ba765c27d05063b2a037ce0f1ed6016c0768ffd22ba443c0374ecba6a6380a09dc46f078a13e4708806b1bf637dc0c6813a81bb036406e8ecaa067117c129503181b6035c765cdfb00d6356a13fc27f04ae40ca65bc283196d37be1e58e069bdb118c708453388c6118470385331c1132de31d82a48b5f1fe41e2420780c23dac0648e5b04fa0a541478e011bfe380c0db85af03be035c391875b1d9618141038e088e37428c6ad46f7a2be38022d0cf6b04fa17243f48e07042e0f846ad421781d608848518e0f009616846fe8221042e2452109c2151bf907f611281dd87b2383a09ec073267901be2d0821280d74504702806b1c1e0fa40378e0c80d704f4074806b1bfe08946f6801b2145076600d900c80d711bc035813d83fa381a035c05b01d2396c7008dfd213a089c7018285036607ec0ec806b03ba1c6c8688def0c0638443028e09228240642708d090b5a49d46fb813d268637e22d7c5af1c2101ae18180e91bfe0c240358df681bf18f406f827d052a0a4c6ff8e01268a37f439d9031268d04f60f186f7027903e670880c70176117423184611c16381c70483c1196e164c93680f90aaa126265bc561196d4d7e8068d5aa6bb0fc46ad535b831a0c4c6fb535981e6382c9abc45d1c214d561ed8e0aa2bf0a1c7085093827e37da11ec27f04ae424c8af823c8b7f16fc33c413b89c20a2409d81e11bf904ee38f9027061204ea006c00d03bd37b62de8ded078d4d4e02d80eb019142ae1818313215637da9a8c16502b50f4e9038dfc80df15ec0378e0707a6383c0fec1fd1c2101be6e884f100de421429150f781ba0f3c1eb8e051c1a01cc70190f7238f06340c58df7238e37e2914c5b11c2143de22c807d1bfa48a487b8e06a45337442d685bd245143de87b934f9cc64cf61e78e04a1ef4cf47084a69850638423b4c36f0339084e7008dfd1c0609cc12b821314d107f63b481fd1c051da6113909c83fb03a48338e0521ee37f40fe8dff044a01c20fec1fd06f216c43b490871d294d368328e02a1ef138487b934f1bed43de87b906508d2380c9a68e0aa69f03a40a080171ff2428c705933d044e380a87bc4e101d2138c70691410af643dc2b3851d0a9e1ca21e9d14107a54d361ec8e0f267a42729a5c3db079e356c8a08e04a67b4cf49a4c3db1ab54d1e12b81fd05450f4e1e98e04a68b07f46fe53438a7632da103c46b00c2396c70081b7040e095c6fe5015832206340c58df71bf240dc80a53419a1a1aca99fc2111bf94cf6141863d03f6037c1128dff1bfa16c474a83cf0e3a381439e9141054a0dbc6fd533b828a04fc27980171c1a0f5c1ef8e0b1ff73fe46ad477583fe37f20ccc1b70332381c1018e6c833306dc1448dfd03fa095c0ef87750b5a0c0c6848e090c0a06647058ffb005a04fa0ccc63d033118e67b586390c76382c701828f0fd149d60748071201a006c27a8e0d0e224cec93a83c6a677381423383e31c1549d693a855b25750de62d8837908c60eea048c09103114ce606484690ca54cde99b8ddd07b63eba99bc3cf07aa37c2623c6a5188d4aee95d93358a1e14444d353338c420adc13a5331991e143463850d7a6560d241a78b4a89db13b433c419981be435a06ac0d503313afe06b80d91d7d4cbe57a8afb0a1a2c12996c92911c6045448f532b869a0d4c1a38adca65331b462f8efd18d5311e35386a9188d42f685e896d069a24f2992c9a112820c944c1532380360f1a98dc903121a0454470514f87020eaa6e1c351229d1bce3798f29043a369a379c215042e370a295c4a10de614aa98cc9131212065c4705317821a056a98ac0eb20cd4c461ed83cf1bbd3a1630c86a31e6e3a1432785790fed4c261608232a60b04942a792909d770d1416c8ebaa5d719ec8344f7588fa15ca261c49f0a06130a73cc07f010609e2715ce2b1cf13dae97585e11081229635386a911493a3603f80831ed520a67ba88288ebf0d143af46e98dd205c200ecef9003a01fc0148025002a009c095812f0a8a3a3297dc25f04b63a2297cc61d0bf14bce3118ff49fb31cb423f80109e2f02140418f449dd719d42e04edb83da08c273dd0db1fb139ce03f80831dd536962e483e11b4939ae78b8e6a9c4b38b476d816b1cf535a60608ef90a3214542b34d679c4a39ca6b1cd6725e6358c12b8d68a5e7096c12f8daaa5e302dc80652ef86ba0acc00852ed817e00441b54f91816e3e422d0cdfd0b42381229fc53f0a79394e1718e529b8b)))) (q (q (ReplayFast.packedGroup 6 0x37dc2718e0d09c202d46fc801f004a036c0c68dfb01ee03e6199827e81ef15ec05d80c70ace0d8c0ab81ac81b7015c6fb800b1bfe0c24708800b1bfe02b470380571bee015405885b101b6431c38e81e3036637f206dc0ad1c0e002c6ff85b1016a37e4016807b00fa21147008e0908da14ec210860d0b8d002e14a800b01b6356c05a8df9021e02b4703802d002e007c012802b1a1a07f40f881f317fe16ec0ee40db815a381c1ed800b816602d46fc80ad1c0e015c6fb80b101ee007c012802b1c160ccc2348dfb019206340768d5b001613842718e0d0af2159c29d8e0900fa076436d400b816a37e40568e0700ae37dc05880f71c6a01f41ea8e091c0a14ec21a40098012002c1dd40b59c2202d46ff80571bee063c03c80ad1c0e118c06d810b1c05036e14780b300ae37dc05a8dff061202b4703846301b502d600f8025016a03748188e0b1c060a3488b40b5852a01e402b8df7031e02c40a380b501f202b470380f7005607e40f9830305ce092c86e81111c16138427184b71c1a11a4083c5790acd03e60568ded1c0d02d60568e0700560a5405980b503e20c0c6f680db80ae37dc0c78079016203dc39f40b5816a380c14a80b300ae37dc0c78079015a381c02a80b11c22036c2318d5b0f5637f43629206816b02b4703802b036e382c05a824b205d02d603c80571bee063c0588295016601540568e07036e382c22d80b5204e42aa059c01f004a032c06e813b019102b602b8df700aa02b4686813d016637fc0838df9031e02c403c85bd1c1e384407c81eb0b5a007c0128639021904de2338e0a821b18cc237875b0192032c3724107821a043c2df40f981f2015c6fb813901f20c0c01592588167015c6fb830901f102b6056806d1ab502b60568457027a03e41818025005602cc05d81071c1e086c1068e03221e37fa083c5bd041237fa059c1fb03e237fc10281991c0502b605680b308ae04f42d680571bee02c407b802d078a138409b9027213e37fc2de8e111c1e14cc08341b7803e00947aa413d805a0f1c07c830300ae37dc01580c703f204e61848dfe81f311bc00b81b71c163fec01683c509e203e47019031005a0f1c2d683c50162383409c9027246a37fc2de83f51c1d03e60db8e0b005a0f1c1e2801f004a04f407987e9222a03e20dbc02d078a13c4706806d26b9066631e8e108273015c6fb80f709c204e209ec28f00ae37dc05880f7005a007c0128d0d01921fa49a980cb01de382c6ad8dfb031a1cfc03c8df9021a043c1f988031c1d015e708813d00ae0a3c7014057827a015c14a8dfe80af04f405d801700ae07ec102871a821740c42d88deb1bf9041e1fa8e0c80af00b402b845d08c6382c1d88e0680af015c818827d027a041c6fc807902160424058802d0dc6421c06380bb052638040db81991cda356c1038e0684fb04f406380bb020e37e40858109005a007c01280b3031637ec0358e93052a38446ad8e031bfe08141038e0707b60f7c7058e0d09e638c486c42079a1a081c27c8e0f0b720f3209ec02d04fa04f48c68e06876313e47fb413d9c220ec4012801f04fa0324065813d1bfe041c6fc80b10b62118c2358dfb03160f72235d34b1ccd0f7603c880506064cea1d8c02504fa04f46ff93451c064d4c1048d5a84ff4d2c705427d817a005c23784691c0e382c1ed935e827b0c4c09e424b83fa4d2209ec10b021200ac68681f9027a16fc703413d805607e40f881071bf202c409e80db1ab611a49aa413b88d2382a06dce1108c601641d881fb00f201ac09d82251bf6380c707818b06de036c37186bb196d04f601581f1003e0094064813d1ab607f40768e0a827b009400f80c9019600ac708846300b207c40fd81071bf201e4058813d042f41ec0ecc0391bf904f6012801f0192062c6fd83db1ccd02c670880b11c0e1684555827d00560a1c1418e011c0604f410b824b03e608840ec424b861607b430c861d25120d6412542179c0e07e40f8813b03b3088c6ad83e11c1d04f61418e0301621684555827d005604f40fc81f10446386a09ec5a1050e380430682831c0602c47038aab015609f40158d0d06060b9c18986791bee12dc0878df9042e170413f8d5b03b204f4705427f87aa381421a9354842f07cc0fd82211bfa356c01c910a81633844012827d003e02c4704846b01922aac015828705063804701821703f207c42de82b5057e0f7412542178162382423585a1050e3804306802d1a1a0b9c2d740b18b422aac05880ab04fa03dc01583fd1e1a0c0c189827f1bee384414382831c02380c821861d1bfa183c1858feb03e6085c0fd8d5b00724244844427f84fe356c23780251d96384213fcf0d15560c4c173802d04fe382c8af84671c020d0408884b3078909fe78682e71c222aac141827f1c053c36555827d004a00ac0fc81f10b7a384470782831c061fa41108e0b07e6356a2d0caab04fa00ac70882831c063c340f882230442383c6ad85a107e6382a7fcc46f1c0d3c365558e11050e38041b29136955737fc39cc2891c2118f622e846308c2382c7038e09010a1fa2276c18d01ee000c722935121c111666fd818d21120c0c1b583dd8e4e1a7c896427f9a1a0f9c702911b07b60fcc1f88e071c1e38347f585bd09da0f2211fc3f11c1907660798f0c8277089c11085c480e70a1c11f406f80da) (ReplayFast.packedGroup 6 0x194207cc67505fd03de1d1903481eb16541e085c081bf188c13d40dd86a20d1451340d5805a006c09440b5810a11b40644005800a395472082571c9d02ce99b83e71bcd02c62c985f6815f166497e40ad9a22344c8cb40a787264972046c2d706aa0734780823904d205ac17d408b8c4e175431f407d828e1ada03dc2b306e901e61a7907880df1874123861480b3049c17f40578c36188c133405381ce0272006c6a70cfe3fba004c62316d5001e17e8301020601340bf809f0a9a04aa002c0051ef2097c79e400584c6096c79840038c360c2a000c0790606014c6ff800d00b237dc0038d5b000a000402b80cb017600240018dfd0072457c0328e010d8a06e414886f100de088c15f8e4508b1000e001800080f3000437b80531bfe003402c8df7000e356c0028057019600240dc806f1bf20764885406f86823a646cc81630a8a0242029c7390001003600382131ab50016000805701de000e5348e028003015c000807b00064d5c73340038002001c0298e091bf637b470380591bee356c0028dff00061b1437890a52032342427085ad001a1f82029c4611c21000e6fd80051bfe01646fb80071ab6014c02b80f51c0600046f68e070196019403780031c0a400485685ad09c248d481387e0800b37f40038d5b00a6380c03c8057019602ec90386c521c601f40028e0080fb1b3435d86c50ec2014c7018079000237b4703805701963f5c2d685bd1c22383c31d82a304aa4104301862c80f7014c7018007267e356a029c053000101e6000830300f237fc9ab80591bee015c0038d5b1c16399c0798dfb0e42380a03cc057000e356c6fe93571c16399c0798dfb1c0608440594053a6b2015a000c0071ab6084c0538000800b06d411e4001800237fc00280570196001c6ad8053042d00160048d0d00f601f403c8e011c1237e40dc83411b3244dc0b1861d0a6a1aca000c77500b237dc02b80cb000e356c0298d0b1a1e022c701808d06da000436286cb0d9a02b438486bb1bf60a840c680d50f560d5c03c8ea880031dd402b80cb000e356c03280a700020012056d0a50de201646fb8057000e356c004819f0232463c058408d8eea023400280a780ae01646fb818d1bf6399c0038d5b07ce38149a583f11c0e43ac70640058116380c3ba80591bee015c06580bd000e356c02990c720f62dfc38e800509c2077c1da85ad1bdd023602c8df700ae032c0038d5b00f601e40578e011bf236c409a408b80b237dc02b80cb000e356c0778dfb031a429a037c0071ab600ec02b80cb000e01946ad4059814e01640038d5b014e13cc1ef8e0c80db141c2868c6a80b313e470340578012015c181909300ae016409c405780b237fc0038d5b00ae0a04818808d1bf901ae35d8de280b30a5402f8057000e356c02c8e0b216e38240368e07043201aa036c0591c16017c23380c900523dac70785bd011501ae02c8e0b00be015c234915d1c023844302806b08d2037a035ce01206218dc0a88dfc80b3017c02c8e0f1ed6032423783d91c0d01660358007015a356a02bc0071ab6380c02b8e0f00da01bc70580591bfe02b62de80b480b3001c6ad82091bfa01bc7058e0300b202b436290a51d2a3842056c0071ab60374881406f9c06015c707864d00da119c7088061222a380414380ad1d1e108c02c9341087211047048e0508c218141bd84050eee1e7c31a406d80ae383c703806d00de193406fc497015a001c6ad934108820f5470240db892e02b4804406f80d6382a036ce07018e031406080071ab60f6c88b8e0a80b301646ff806d2452381a036c46f0b5a0a3c03080c900520f1a02cc5ad00ae383c11180590dea382a02cc5ad00ae383c111828d11560164035ce07000e4d2202cc0071ab602d409b405780b2001c6ad806100ad01667b58059051e032202cc0071ab60f847fc4007800e03e202ac28f26a5001e0368e0703ba01ac6fd80591bee01540c6806f1c16037406d81fb044e08947018dff1bfa29a41b7830921821c7c38e9087204e1c2439e908901ee0a9400384770dc5036e708810b1c0601b4703806f1c16037c6ff934501b5042e075807080b3016407cc06f1c1503de818876880b3029c0358dfb0012343402c818b1bf213e470390f71c1211b480a853b0832058c19f88ce80b301649a640a78012050202cc0591c0e0024053405980d637ec87b8e0900120f3c702805b0096341422d805901ba34341b783d71c1a398c0a08dfd03f613bc8ed845f1c01036e703806b1bf6037c6ff85b11bfa3a5438e873d01b5037e0fe934e81b70dbc6f140b59ba208fa059ce0326b640c41898df706de0f4c18186c50de242241b284ec8163380474c8df8815b125c2a4849880af0f84703400b8c3a09ea004c0ad1c0e37b470880df016a37e40568e07002e007c07b8e032246382c00481fb07b6447c6ad400981be007c05a8df901ee380c8918e0b015a381c0058dff0b6202cc06d80571bee02c4004818d269637ea07bc0ad1c0e002c6ff85b101be02cc06d80571bee02c400f8025268a00240c680f91bf5037e06d800b1bfe02b470380f71c2216c414782931c0638049a280df0e76382c391876b1d3a0de470484351c0903de70880b51bf214ec704852701b6002c6ff80ad1c0e16c41be86050526380206dc0db01ba40c470581b71c05036e0568e0700ae)) (q (ReplayFast.packedGroup 6 0x33e624f824888c30e6c2c584609997008c05c8013048242646654ce186c2008a665c10d014132de2a986b29143049493447298a821ca244ec1250f3d22561c98d229123026c06f488f8f12172c4154887868a0522415c58b1dc520960928caf24d11bfe33f91e4804720ac7b38023104a44c4426417182e205346d486fe9057205c4128023064a2132011c0231ece017402f90cd0d3e4314926831505a6401c2e49135029e146444e85f31086221c340881f107e20cc41786a90b16127c347882a910f224444a8887111e127c347867d0b161aa4415c39b2119008e40d883f200e1a7c41585f300c2017c02e802300261fdc0a7851911420eac417839b1bc120ae412882b103532b61018daa9937188437e463f8c4e18fa614c5930b8d30962c585cb0b452b460cf8ad0954f01449724aa58cfa46524fbc9f7157a0d5c504408d8f5a1edc86d87370e8e023244fc68b0d1a227a2eccaa50bb2179467d4aa5954a173c55343d987b237cc8898fbc97ff0a4c3384bf78d52407a1eccf9b07b237a229bc3550a6d1e7e2a784de8c0f189c303863e89f71e7c27d4b8d86ce193c88b865082d72e34735416782ce05ac0b48e8282cf00040b38e36973b44dc13a4b9b99fa33fc2ee8d06972702040644b8d9c4a05b40b38e1c96ff1a146618d5696d703a41ba4aa38e6e2e4a37dc34715c117ae2f585e1216a17b45514537a20a045437d438d8a6e11b41c64b4187fe2e3259fc67d0cfe335a59dcfdd09b92ce61ce88529663128c6364b1389fa43a2555c6a721652a861cc93069517264c1928950950b12443294a839fae08a2534c52324a506369498d95031a3602123c24722990cfe19f931684b73cb471e825b1e71169e2c581cb0b4d181e2128606897b016c02484bc93e70d1c4f94a398636250a51ac8fd022a2542513c95b12d6140c4ae4a21a5f600024fac0f30931233e7e48374918b19dc36e48ab873a47cc7be48858cea170a228c4512116112a441c5012076452c1fb47a18f4215b242fc5cf0b16492a422c0430b8d169e2e885a6905314142518f24900b2524285894290071a9c3548b508fc719f47df47e1872646523d5c7570f3a4b4a3cfc37f0aca0f1a3ccc47d0c891dde2f8862c8eeb19ec5a045af8bc216ba3b5c015244d1da62408dc28ec328e42868a348ebf01fc139475d804a04a23adcee713011d062f08a82819b033476e473f934a04544a347218e4224f239ec4a71a491cee4d888ff022a254a39cd2470f4619fc1cb84790a1608142b9816d10a51cc6612850d18511bde37b898c8e47264c48d832312a11c86474811512e11c7e111913704e51c768f384dc8e3716e44e8470993a6264c0cb88fc8df73bc417d46f7922a0c8c4a546f5a57e2772379c0ed045119c6338867720651bbe2888b3e821304240a146e98cea44dc2e1415b82b614f2372c3470d791b8e94783f68db7120423d8cac8763164c1d844ef850e13ba207c31904d10f661ec93108767103c1d946c58c463e2a35dc25521ad1ade2a68b9c844308848e8466d857646e2335c62119c1063e0bc818e8cb7129c93e463d8d123eda31dc621199518e633f87e28c6b0b9c5cd46338c422cc22dac34f0b69096635282588c5b3d843ae46299052213a30ac8c5110918365888b128c170c6c305456b85ca499a1efc5e115410f5e2b58b3887a304a409680511a4502461a080bb02c639340808090816702cc99b83df07ae0f446ed40b3816618341f583e31bc918367d283f11bad02ce0598fa68bc7048c08e8bb88b770a540fb45b9a39a26422d8c39d0a1a1e622d7c67b100241b43d8865f10dd1696288925f0f461e943d787ef235621ba2d0c29708e2191229dd28f1fa514d62c592790b9614ce32d8f7c89f3386432244f38c42034a277d2f304cd13b62f28693076a162c0ed85b689c71af424086fa896f0afc64d44b399363e6223bc6890b9a41b2235d06d0d36199444144658cfe1bba231c67f1d5d11861ee917288bb16242d1445b8a9635f222cc14d05d1115e31180d2886b152c82a442781aa0ea2202c35110010f8633e85cf0b16407492543dd8cb6168a1e9c357100102ce0598fba879b07346a043bb8ac603221d8c30b0c2e18747c143a3882618a425b812b00a20134431437d967645444d3437b8a9a135a1bcc4fb01fe0982189c05109a640e4097430384520a9614a81f8854705340a442a18d521d7a143c61b1fe909fe35482d90fbd09f60e687af0e8219ac2d2417f84721ada0a8c17f02a109a618e893e84bb178c190896284970634870423f89e6051211ec2b70ca1086e2c5868f0cd9085e282901a842712a4209862909b9083610689f5068a27ca106c34f06922882105c06117ed081633f87308083376c2138dd8807f07f41028a8a806b00d401f80411b59010e02183c4840f0064015812a840b0e5c54241fd87362a120f8c8f9135604544a641e3852a0daa0efc4650831077640086650b45076630e910c8373188492741b786961ba20d6c10102b9066602691f4831f038c026809e831717841cc858d10bd05fe10586f282af3eb40ab85e10bae33e20abcfad027634020a8c6f3041207fc6da413d8c3635da09dcfad04b904e601782c704a104de2098fcc826b17bc3ae41198a1a41b2088c445230d043e30e824704f1043630f8fe2821718849244103855e) (q (ReplayFast.packedGroup 6 0x13727b0c36901912b9e1a78ae69ebb0c5416d814101fe0bfa7adc509121d3ba60938ee89eab153c33985e309b13cf61a8820c89ef19cc27b85c09e73187c90b4f25a4ee13623a0c5ed0e813c0677885c903da3c04160822a9e033c9478081ed0b920b6c85c85c498e3178463846518d621942798c5e113193cb64a1850312893c960f685c91e1b170c2e2859523353c062f092be9de31784778416182020582741c6a91d053bce4e9850713793bc62f389da9dd3047c0184ee38a0626a276ec35106aa2d92626c6a5189918d631a8ca696f32de418d8b5a9d9712c45e34eaf834a3aa615f83749d3b36c402f4e9985821c5432a861f21013a4e08983009d1f144c39e4e83869241e2740c4170c1d39b609288c5217535be30f8ee0954f2a9c04d8d6e96930c7c5a4445b83463c1422d4e6b8c363b82733c5491179398e30c80fa815b065c04480ac906f19f477445918c3220da10dc69d1ad204d203ac0750c423cdc10d82930b21396e162905a8f370534251879a9a0313cc342854f1a01395630f862c80eb157403a45b5829a16d2728c5230e5d1e6e3cd8ef29c9f1a142a781251aee326c35982670c3e2a9c7058523094e13748f38e4d82c64b9a41bc8370435391615f82ad019139061db82729c7b1ac413d44a58472129271ad27f06d538c615382b50191389602782d09c3b15940644d6f8a9e1cbc26c84ad1c1d10a6226846d1bc1109608b8616803f007c2148425085635ba70dc3470fb138665dc85c69c270d849768de09c2315640b14e0f82c6061a706c19f1bd52a9e2a7872f09b2137c25684ab02c62a9a705d19d1c13158429147f78aba1fda703c55d06c62b2a702c55d1bc1380e16782729c03153c6864d75881227d22d0c5a11ae937fe8ee83a8954f2a9c1d44dfd8826000a6fdc22f1ca208aa6fcc22f262a08aa6fbd2e9008537be3398f5a908b19cc33b88449bdb081c17f4deb8aca378259dc0e50145004e0098b3a9727004c5c94b8d80262e32467c013119d178e00985e288b7004c22d4de98026485205ac01301692ee60098bb8978f004c5e34135802604d26f3c013216d378e00993388553004c1544de180263e626ecc0131f9131ee0098c7a9a0b004c682435b80260d6a5b7c01316dd21de00988769717004c5c54485802612125c2c01317092b2e0098aca9b8b004c90d4dc38026396a36fc0130dbd0ede00983b68343004c0d0433380260cca6dac0132095032600980c88063004c0184db180263f726d5c6210c5920fe4388393107d36a61a8917a9b03026413c43bb832e0d443ec4287a0120a1c01041378026187c79b81371b02366412186df20b60eea6ccc61f082604dc14981c09b03004c06380bd077535de3438d148387162c34781c29ab708e489e4d5784720cda5a0c5db073a2d045514d13a04a34461b787c89a17150c9354ce18c464432665c39d0e562e463d190e896fb0e742d88b418cbe19847a985a2954748dc8a24075802601d4245861f21e922b633a82df208641ca453c0131e360aec30f8653091e121c7cc410d8d0e043244fc5931f1121362a89192909319d4308483b90763c1a421c2d30ec91906311809b04f107be35f81ef0c8120fe6ba8af9112203cc8eb483b95461eda2c8c0130aba164487a4837852607041c6920e84373f3410d90729067172485443358b1a0ffc250839d1682478c31c8789066a4712417c0130c32193c0d38f371ea9207e0098f548967004c259481b9da24592259c2a90965205e1598301046642fc1ba481380562df2407ce1b22ce32ec1d8480b833e154a3fbc0131f320afc46747db868a2a9239bc67709cd0d0639b834123691cde30d84130c251556089872685e7158466141178026045a174d05f0add086e2cc91a0834f186432840c38ae61f6c7ed40b986a20ba2030c6a71fe1017e1d0837a80b70d040af404186e6069a011c01302422e4200fc0411ad5004e02f806100260bf433a85c71086016c3fb90070a321a7c2e4814f106620bc230883e80271fdc02d814f0fee008c02d8683018602e400f80130aaa14642ba8579025e205c4198f8724e620bc688849f115a0bdc17a82f31616433c6658241052e021c13880a10596204c8c9908504d620fc01088a710861cdc10d47f78fee016a2aad00700b5110e1ea8f5c818b163c221405d8072092a02dc05d00b61ad440f405b8aaa14946ad80c50046203c16089f500c2016c6894555909a008c417880b1a16017401181a30a96007c2aa81131c26060a405c84d105e143c6ad8023101e0b0442485e700ba068c2a582970a4220cc2c3868b08e23a048d245558a1e356c011880f058221247b3881b0d1a46943f687851df6155441b405d909a203c011881f10163d9c40d868d1ab60b04424806100ba007c00983010256371483b883a903f355c426480b99c2008c426880b1b0235dc44f87ef1b321aa41ae881e9b33356c011880f0566204c33d83d29b03356c011880f058221242ed883e9a17205c1b090f8901f342c4074d7d8c3635ee2a486fc9ab7342c6ad880e9aef14244194d5b80be016c1144d579aae008c1b0881a9aaf0c6c40b4d139f0e02ca688c06100b635ec74f8e9b07aa35fa685c84d19c2342a687c49f04fd343609286dd0cee136244fc89f0d35342e190881a9a0334541334cfd8c3e1bf267dc3d51e29) (ReplayFast.packedGroup 6 0x3bcc836484390862fa60308c7097a72ee47cc4ad38782171a567c68704162f1a50ecfd904160bf22dcc1ed05b63d72030c3b90b723f643fb835d06da01847f88a1d1c9e097433d906d0cc61a2c5d28acf0eca2fa250ec5b91fb21fdc7f8835d04ba1a347c0906c8b73018456985b904ba28742ac8fb717a60c7c94145b997e6099c12e86950a463edc0d585b89a7b19dc35b8ffc97fb4c145f7cac707422092569c06104ba28745298fb6943b14244ae831f130d284e12e86a90cba1a94626869b230630e2030c06110873f642b2835d1c260afc1ba81910fee3fc417e8561188e097433d906d0d1a4bac5d48ad310862ff23bacee90601018681180608b731a9469685b901f90186030855b04ba1a5495d852514263e043ba82fd158e285e1e08b549427097433d8f81100241b43d8868d1e62256c9098a1c80c31a1c25380610e5a0b7443d92670b2a27b2030c061094e04942a79305158e00b400d86b71a7a4b42030c55b1fe2097433d8f8100c24aac50e406184ba156c7f88f8100c21dd6836868d1039018612e8f810ab63fc4253867b20da19843468ff50eea16bc1c98ffb0cea284c7fe83c1192e0ecc1fe8061142e2fbc3b48bb69427284c5d8876917913ff616f8ee901ee2e2a50ecbfd143a1da45df4ffb894e1a1c43d926705fe16547744ff597f228643b48bba9fe3144407e4fef9f1a45e47b84feb863e26427dbcee320d92cc65988c6a9f031aa4352897c975b2dcc18f8a2694a71aa43528c7d063e2eb2036c06d063e294a7a4c67b10021ec435e87ed0d36197c3468f3112b63df44ac4f318d1a258a698c67705f91c6e0d586a50e3634c2771c68b0d1a257252ed2a306a60d3452e4ec3856608ca56bc1a30a962b5c12046fb8df62ad41a48b4e8df70d4c37d4c55894218e2547c695151e0d3c5b94c4f98aa17346274ec19e92482a5facbf514560d4460d4b659f6e306c1a38b649c4324c41a48978949b188c5264bf5868a0d2c51d4bd38d4a259a5cec6a90d4a2eb25c9cbf51399061e0c38e2117252abe2a590cf0566293e31286fc949b0acc81182fd0dd209d2500ca4f0ba629324f7caaf13de0d245004a5394a62e745eb4a538a1a141c5e94a4f94a617345274e4f8d521a945d6835d177d37667808c050b9a30225f5c68b0d1a2faa5d7c2d5175d2f8e33b8d1f11092e762818be295ff4494880422d973a08b257ec56515f92bae57f834f068a2baa5fdd32918e92bf66f5819f1b891d063a08afc979b1984346868925922fec5e64b438d1a2d0a648c55d1bb237125fdd23f1801282e3448a0a912f2fec44b85cd15d12fee78089630b9a225a5edcf0117f617345fc48979e02175c44b49ed9dd21c9a4f5c9ed06aa0d4c4f54a5b97f614345ed49ed93da0d5c52d433f99220c7c5fd4133867e04cc17f4ded869230626f2c1e71d85375e1ce863896ab19dc1708260958f0bf4180812117152af67f58b5506922af2558cab1069e0d145634ab1973e0d2456446bba6561aec7608ab09147228c4ac42a1832e0a82629c2df1bd92abe1ab834b155d1f3699982b70f992f9e35486a518a5282e345868d17cd10c696a84308baf0c7c4c7425d8bae178412e89d693f327e45054da59f361cba668c62301f531c64b4831f132531668f6896884bb09747784b5b9b4a3e046eb83e51bc92d26484831f12092c0e482831b12052bbe5c584f79dd20bfa12ec25d0bc23cc212ecaef09ee3d3412e44f795de13dc7fe86951c9d2bbe7b585c915de097416086eb034a3fbc06484890ca92bbe2e4825d0dd640b474c4a97952e0d141a78aee952f2c0c1a48c2095231a5451fcb4916b51f1e35486a518b117b633384c08bcf0d5c1a98a0089ef3bc427b85e11e023dac2e4862d0bce187c78682950bda28fc0f1887704ce408c63885e11e021f1c2f08ff48f8f2b546018bbb17962fe450c86a5069e1ce22f6c5c91ed618b430f86af19a217842f68f011fe22a4434687c6947f3dac2e482c10caa0ccc37547c79e1a0a5454b803f1a3e1f1c51f4cd18bc23b8a638cc7117b12ba618f898c8e830d141a78ae889ef178427b850f0a22156c66845e79ed617246d544f78bce17844ed8ffd0d0e178478086951ed617242b2862d0ab6187c2b084f7074a3fec29290010e8237a432a8b8101da02ec63f836b05ba16fc11850019ed617246da865521021bac12e4741863e1d027fec5e11e022fb27fdcbd918062fe45e592d717e13fe687682329feb0c6c9044ff19e0217b453e4f319e02258c18f8f309fdf07ac1154c71863e31c27f5c34706a62ba212ecf0104ba4ac27eec3c30b893f4e584812a94ff0d1c53f4c7d8d521a9460f4b578566433a505cabf06920d5c5ab8267141527e61a9834706aa2bac13389f8986b47044a14c319862141c61a406d80da31f42818c6e9f9323e40cb89ce891f123c24380c89f7b41245844ee39dc626da7ddc8f7133a02244984fb7868a0d345aa4afd95fa0d2460d4aff95fe0d2460e4fad86aa45aa7d3c50713713cf6192894c97070c945c1420d841a3cf41a5835715b9028600b80a09e033c042f085d713ad31363548c4c9f4b11b47cd41c18382184a7cdc4a90a823e1e0ad81010a793c0678083b91f0d3e666d886789f1749b48b390a91f053e265328a749f0f17848aa894a9ef31a14254867897c305345f04f678092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62c17584fd044a0114811859708b62fca21dc36103150bae21d82250b8a011412e86b7107e0bac710483f92520d244b846b7926a0d244be45c58b8a08940c58695024a4c142a786b71a62136441f8523171a1894069483f824a4c1435b8f4d155d1e5e0288ebc8e1b28741bc47059a8a3f840a145c5808a089421d85968a27144c1ab83491459165e2cb8357069223a22cbc8e30696248a289caed069627ea21dc35d031508960c582b304f222448118695044a205a13cd02305660c0413c843b04423af213cd02305660bf452685c484430c0409390230566144c1108279226e18b2175d2850cc2490a0c5c0450d2a01640c5870d05d613f42cb820d0e0a2e240d6834f0692143460c4705824a1c122cbd33505ba1cb443d85950b2e27b2175c3b9008a062c38682eb04ce2ac4346804503161c34175826704ba1e5c41f81ad250a1d0241fd1b1024a231455892690d1a0e4c92e87408dd30d3c1a28922835b06b457a8349182506b61a7834515c1062e34a870d10864aec374898d0dd2210c175870d20460ee4022825d035a062c3f6869b0d1a255a0c5c25d0f5e21ac0c58557107e317a421c6b505d51c362ad80588dd3011481183b9068a1b7618f895485d70114811822c80b3011412e82eb00b208343cb8a23142613f47008a8e80b301641758267008a1c3437486ab91d60d5c49244c394220d5c56442eb80b22fcc175898d05d6016402283b9204628cc12e86dd0d361fb43f586ab0cf6130c4c888431309130e12e804507721b7434d87ed10d631aa175c04500b20ee48118a3304ba1b7434d87ed0f0a0d141758c3718823a4c26142eb84ba1b7434d87eb0fda1aac33d8a3714a60bac421c58d1085294e1a2897c946f0d144b94a338d2a08b40928523154d28be5cf834b142111fe6498c751a7e320a02cc04504ba0164811820d0f2e288c23f8a1294470b6c0f687fd062a046c0a04a138e821b7434d87eb0fda2ac410686ab0cf649742c68393104a284c51183491826210c60a4a238cf648bc57b8d0f15b9284e10686dd24ba0e4c412858d0d361fac3f68ab10d5619ec1a78345245e2b8c421c49f215e4bda3cbc79716020d2460f4797869e0d14576470d85ba07b47ae46e9869e0d4418f89f080b30114343902308fe3f9402c447f8d2a13f41168e6d16e60d144b8850312e508b6116896d069623aa116c351068a23a202cc0450772408c12e8059045a11fc2ac86e912de0d1463246e98dba1a6c3f687970dd20d144c646e998823bf44ba447f8dba163423f46dd8d161a349468345174911fe12e867b0d361fb43cb855908fe2a8c4b7834517621f7413f447f8ab225c41a28bfa845b09744b3868d031608b45518ae8845b319c1a28c2a831730e41a28c7480b3011481181ad07720974423855902c611fc02c818b17e901662a3855d024a1b74982882500b219d46a381eb0b8d062e517822d08f60e640c5925d07fe2a02116c22d18220d2c519447f8a8e11fc0928e6d0af6060a23fc47f132106b62f881ac8c1328dc4b9447f86a20d14516422d86a20d14511409583d60a9c1144045a0460112030c623012a1822022c0610d2a01141168301056610ec289822586020acc21d847f04f20e9475e90cf0a4a089221dc04d00921c7c114427985660c0435a812704421c7c850809e845b018421d822d0131094e33a8ad317150266311830105fa0b7c3748ebd013209ec12982788dd319044488253854e094a289d0b1226e088221dc3b904ba08b421d855b266a3e047a4443b845a0ee434a825d0c2a284c7db422585fa19d433b8301158e048411085f10e3e16f41128391087602ca116c0610602049c1dc822d0442106e153836a845b0ee40f5836a84430bf411490ed201a09cc05d867083a73e6c7d2841a808b0184022830105fa0acc52686e904e6063c1ba40f5854e08aa02cc1a10305011602c8061008a188c73c830105fa1ba407a8641036b006c75e40f58c461ba46c08b8a808b01841dc805904aa0bbc0fd825d074a0bf452986e90c5a0ad4153884301ea2d541e191e1008a143c41880c880e70e6c1cc8996808b3ecc7a88f8d1f8601140da81d30e1a438c0398fc681eb1a542ad852480b3018440b8061035a1a54343825d00b2188c73c830105fa049c33b86e9171637ec85883a104420dec11680f50a4508b62a685130afe112c80c83d8835b188415b822d21da09ea02cc0610d2a09740d68059104a0c0417e81270cee1ba46fd862d056a088404f82790d62135c5d684930a4613c41ec4bad8ab6157424b83d9078a00a4887405980b21b3c3b5877506fe3baa316cff904e5016634380592641171611986e903aa09ca0d6c6211d1a18b2030c1ad00c20b6c0f685f10b8a42e478646b7918a1adc56341ad80c217c40d68fd905820cce3758363066619525c6c6eb0be2156c2b28e9890ef0e6c5e248439f6e1c6e34a8bac835b01840d6871b0e5a21da38ec509130d1c6e0d680610ab6101a0d6c061035a210c39686950be2210c95d826704ba1c6c316861f1e9113de2cb84f6835b06b403085f104ba2fcc20382670e363eda203c5f103c63c320d6c061094e17c4343856110861cb416e8267080e2e3492d81ad02ba1ac438e48438be2078c976836b0b8a18b405d8f770c3e4622030c3b917d23f641ae80610f8e1fdc12e884317d6) (ReplayFast.packedGroup 6 0x1c1e23788088887160435943d981b208c6104819d833a07861f383db1eb106762218f62831b35ac6b883cf1ad904266e683cf1b9d04161528230815702ac34f40cf96b60f62055d007046e0db4811856903f60bbc082858506ea04cc113822305fa0c0475e810900660134067832f0e921d3485286cb2136019406680ab1c5a38540f08e2e819f1d2c38380ce820b08dc75783010ffe0db40fd82ef0e96041206cc32f0e9a1b2c03280cd01b239741ea8e58820b0db484282370602081c08283b90606088c00d870507920134019902303f60bbc0998373033a0632580c3e70de30f54766419d865e1d34365909b019a2c520c6c7070ad20db4067c18d065e1d243788b011662033c0ce41058d0e04ac1708105209d1d2e3a5832e966b01441804b319aba35948c78d5e962b38dc1ed8e329603360c6ce918f1b292bee3e7846f1a8d052e079814a95f31894931844c95ef4034093830095eb1f5c754809c8c1b134c1d0860c95e7275428289be95c70d745714aed9a620dec1d0870d05f92b9e873830095c740642378da50acd231e81782fd118e0c02570c675072113de33a859509ed2b7e4df8cf913b917562ea89d690e70e6c8f9887295ab08e458a4ad388d22ac2564c47919812ac64fa919f06e90e2e1da838a955f11bc553c3c50052378244dc67d11352a06540850b0a02338a540d13919a529fe1cd930d22e504c60288131005a04aa537d02d233d294e6e883908f2f1e5c1804a4d8cfe1f943d9839b0b4619a47554a37a3e63092441c47b110528d62e5858b1155220e1cb83b5110506de25481b7070214f2145c8910c820a2c8194a338d121a2c6404a2f83da17c47864a2d98c60e7463749f18d16141c836463394fe29ba0ccc6a90f91027e0cc809f0c650e3e4f8838f1669288e5e6906c926b24d45174a1d97462ea45d585d91741284e9198bd8942311f47ed49fb8fda1fbc4c8c7af03b923163d787850b4619a426247df8fbe0d14573443b894610ea166c0b7017e0b323eec7dd16611fae352858d21191f7e6f68afa8c1b1c3417f41b78952318202cc0590c1a259a0cbd0170899016602c860d032e143c4ad41978c1a255c02c84fd04ba258c3f587df11ce0d442968197118a3a3a0cbc8e706a219ec4b08197235a0e4c69187112046257c08981b712a923161c991ac8fd718345b480588fbf380429647c1869a0d3c48f460d863e18342ad87c08c1b183402c47cd84162d523e0c71d00b11836288898a8c0f0d441a688e4814f34f417f405980b2029c5888956814f016405345a18782130e2928260857b14945aa41efa3022612053c6950c1a029a0ccc62101760af43388274814f0c844844059814e01644b3418b8b42224202cc0a703320164352825d0a5a062c2614199814e0664296818b00b2097435287cd17762ef45e0858d0d12469c313925d0fda1fcc0f787c10d7e188c3038bb0898719ec26187df118a41aa261cbbb098611dc5de47cd93f60d4442141998a5a062c053805904ba1f343ef81990fda1ebc352867b0d7a0d4450a921314311f7e43e89648333029c02c852d0f9a09743f686a50cf61af41a8819914311f3631082b704f6062c34386a504ba2ef45dd868910fa1fb483687af145e1f343ef88731321016602c855b0a5a062c053825d0fd6099c55886a513f741b434489648fd71fac053852d04ba408c4ad809912c625842ec895893e30d341a78aac814f029c7f5483f9f7a04aa355ca35135d18fe240863e814f2ba412e868d0d361fb405387af242518b61a2834f15bd0c1e08c8c6284ff2bcc1a48c10814f0c1c296831f04fe1a94346825d15d2029c355906c814f029c412427f83161a5417e830105be049c13f8dfb1fae07e4153862c83331fb43d788710726209411681990e4d1f7e393825d0fda1ebc4388393104a066615b862104f6496c0cc865284ff27b42fb4225890232c202cc05912ce3fac02cc27f04ba14b402c8a0b0d361fcc3de87ed0f5e1fbc3ef82250d4a19ec41f89ed12b6484c9668ad4907f282c41f92e312b527b631082b7060926463108bd90aae2f14088865291030a340fc47df863e09fe946822504ba1a6c3f6928d0d4a19ec296805904fe2ecc5da8bbd093e163c44087de84ff19ec2eb858f130a261c24f827f204625b249ac351068a283a462c351069e27c2444d21111c9089611287eb8d6a14b2182c27504f63f5c8dd4225844a282c12e869b0fda0c14421852d0cf60bf416e87eb177e28bc8ef47eb8cf60d448ef8966860b14b4505825d0d361fac3f987bd0fda19ec18f85d71322261c2c786a5018a0ed463885b7060a1ae425189890a82326c35591de90871a54930483f980a300460180c517c91cf647b91d513191c3633b8ffc8d6f187c72d465b86ba384a2ecc50d16f90a1e2a8828687bf0f7c2ec427d86a609f22d2c5e10b49179e283903c8b8b0d242f3457d8d4a253a078c0f10af90cf633d8b3e86230cf45ff4109862204222cbc17b09a204b222cc6a908b1077633e81dc836f1aa40db42178d4e085a20fc527083d087610e9298849b1a9412642138a86084a21dc6812449031634780c4871f0d4c56442eb8c820e3c57c42258a5a011621d82eb09fa08940c580452046165c444933506ae0d2422d850f1449165e17584fd0316165c7f88d311e32196c386873c8b2f)) (q (ReplayFast.packedGroup 6 0xe041bf84d51f361bf405287cf1b7a1e5a052c64906ea40b4814403585fa02ac0c680070772408c00882df04a219dc3438035200e135c06c86b1014a31fc32784670b063712052d023000e0bf416f8251031a00d405586870c8e075a01ac0ab0602049c17e925b014a0b7c1dc902300222bbc1bb86750cee1c1425d836d0d0e0bbc29184d10d2a45d434f9059221a461c0fa86491b8e0e441fe8203006a00ec6b18a5f14ce47a4535418d81560bf416f8301024e001c1dc902300222bbc0c684d50742293a0c6c18d01560bf433b837b0926075e57180b2836718042f583f31bea0f9c7e2418d81560bf416f8301024e001c1dc902300222bbc33a86770d0e148c26886b30872063457a88770c4a113415f84091bc106360558301000e1a1c26886b30ffe189201ac19d00762cfc0c681ff036600d40eb87130e2e1d343b1832d061221fc6c7842b073d1ffe17e86770cea02ac16f8301024e001c1dc902300222bbc34384d10d6610e43ff9019089a236e57c90ee8fff148c34f86cb8bf61b2c17e47f1a006362a21cc493156210e423383908c8f191c326858306e91e5e1ba902d210108c63f8837480770674118803a84df1cb42ef4203833a080c1188dcf190e0f3c6e6400781560db434382ef04420ee417e83010ffe1c1416f800703ea17a46938e670bf61a7c0a883df08a6236c1378adf09a615e46e880ce8bd30bf416f8301024e0ee481185df15de17a480385ff065e0dc41d084930f9d17a62f48522800f02ac18082fd000e188c3cb88db86ea063c1888272910b19dc80384d70c021dac1058eea8f2f1a1c15c82fd0cea02ac11086770e0e2a9c365c6750cee1a1c404400785fa0b7c8118f93000e0c4413a400785fa0b7c18081270ffe0ee411082b9205e4b7c003888519c21802229cf5b12390cbe35183df01f908262a683a11d722bba07ec0d901f9080634f852283bf11e4240899e81b32fcc57940cd8a9a114a055c68714de080405588db019a21d437540cd91b608040ef83b918a608cc43b85f680770cbc3a686cb04120364066803a83bf236c10080ab0b264214290879720460c0411982291d7a16f400d804d01662a047c1889f0c2e186c0ef855909252a0630e91b693770c2445148db840202ac16082bf05660ab41dc8c530f2e0bf481183010cea374c75e801b1092236c0fc822f0bee401c28e855d0cb5236e84285210c2a31fc0598223166123560f580c9082a0ec243bd0850605212680c8616884b125c6f380c10849080657382008b033f2c6608cdf158a33da100c2010b021a7c30a852101561e5c81183011d7a3e2c63f801b0791160605582011092160443ac6190d0e21da2c0c84918a602ac10086190576160481190071ba621d2424cc53040202ac30c86d906ea0bf48118dd3109121de2c1865290eb49b42fe420191b6314c1dc88d50c2a14842f582010f2e3ecc486839b12290f660ce83d9167e007c0ff890a8faf21dc5e5403b80760c2470b464b8c22184c0428116815702ac32587d70dd642fc18047d795ce192e62983b90156192c3a5c2c1046617c4181464ba04602ac325869f0c2a14843a543f39f663ebc1f98ddc8e97314c31d82510772496434f836d05de2df40a88adf04ba2472325d0230c96401c30a887518a609443a583b906021f5c1b98e3924b20844480464b8c961d2a445c0511fa51d2e1dc80ab0d0e0dd417e83010c92231c33b86751d7a1bf400d888b200e1d2c2fe488b8aea147243ac0ab0fff19b418882fc8b07160c8a4464b8af614722c0c5210a3a1604886457f8aba371224ac64b0afd10de21b84948e930bf4360c2df0605144e0fd836d243a187c1d2832b0a2608241848e611da50cae1958dc08a273644184874886573d7c1f38f6c841308248bc832b0e9a1b2c0668e4707ce392a142c2850512372a108c211040608246ea42119b8208647ab40ab81561b04108888b102e408c28987ff0a422e6c6ac89bb10ea279a3ffc69f04231b041dc82111fb21fda0cec19d0ffd084605590230a3a0842468ca0b20d908468038a81171233fc52b8ce719ba316c1cd849f0d520d2c75542019bea3d441008211205e3e8a360c0ab1116234446d86a317361a8c4f389bb135a246424f868b06421b0497a896691b7180446ad00711a3148434f85fb06023af400d82fd0cea19dc1dc8b150a3922fe46888d5117e3bb446d40ab8d0e02ac537c2fd060219d40248fd281fb3ecc6fa8c7f07ce49547e240ab973e02ac34a852101fa29bc05586950c2a09742908b9f1bea1a1c7d98c7f07ce3f1492a8ff70b2a006c7e9830094df0e946bd844115f503f6055825d173e1e5c34a86150a4237d43438fb318fe0f9c7e2849314de49547fb84670b2a006c24c80431fa6039c16e83b301f9179e75e830081fb11c40af80fd1c56179c4784ba1817606a25cfcb8901551d2619591790e92361c8b18d9697131a542fb80450c012b7e76b8f7106123fba055c0ab15bd2df61dc870495bf185456f4b5b88ce27d2598cff70b8d2b7e4f48adf136102ae34f80ab166217ea2c2c219042a0824790414b829616141ba4b3f9b5e36cc1e78dac8fff1ffc6df4b3186023af400d83b9200e147417e86750cee02ac58ac6870a5215748b8484187b63c9a41cc57b06e920b64208831105a459441c47ff9b720f3c6dd474ba2e2) (q (ReplayFast.packedGroup 6 0x2414079830906550dee4dd8e5c865f0cbc1bbc5250155077e30081de865f129c450432d93b60e6c4d7428d851a347a135c357011209aa055c0ab01fa0fd41f483ef1bb50a2601d8d92850b164c14241df89260a220b4cd671ac20f54711800103be05a47384289874a03f2142c7f91d9600c212dce971d360f5474f420987ce0f6c7c742019af235fa0efce7d07aa39fa0ebc5fd0926033a0d9c59310f505ee6b1817b07ce0f6c7c78f7b0e1e3cfa0bdcd63190e3dfc387825a815703f405583eb07c637ca055cddf07e23ec201fc03f08f21204546403f953e11ec5444007860200fc0038121217e439c754900c807f001c01f80ab02f606cc0ec851d219e0a3c78281a30aa2464c563902305fa00bc66486770cea190458581d7208e06141658449087e421452941d9a60a183441241b38602001c090817b0366433c0d1902305fa2c2c168928b03af156471d41b3800e02ac35a851c82f702ac00386870a46068c782854b219e1484092882503122cd4200860d05a102ae80380aa81e73b4c7308d90815702ac59a80071c0205ec07983ab06fe1f3c2208ee082f703cc003845b007e18042fb85b91fb22bb456382c7171227a44ee89b11dda27520a5c48113a903ce00380ab016234341d240ab800e116c003889d0c2a02ac07e803f000e227430a80ab18fe119c55840ab800e02ac7708551117a00fc30085f70b72063456380f3016640641df844d01263782079c5f70b2a34c421c40ab800e00fc05581a3086a11a47f684968157001c44e8615007e124c07e803f09261a1c07986b30c0217dc2dc803f0bee18040038fd9158e16540179023016640642de82290566374c05540fd87e603f41f283e71be903f66f883ed1f8903ce01f80070a96124c44e8615016606cc180817b06ea0afc557403f807e001c07980fd0d6a48ec1d240fd800e148429181250482013c0a583a906fe03f20a5d3050c1903f62a781250482013c1d483850ffa3d3436792590d0e3454393863b20ea1d9c168922b0ca903ce00380f31c0200fc67e83a481e700fc00380b18a9e15441d2403f807e001c412851d03463c142bf403f8162001c07986a3104a185437e861f0d0e116c1dc82fd05be31fc07e83f3261200fc0a8902f0ca903f66de82330c3e49548c480bb17c503ce34380b1000e18dc1b688250772401c30a86fd230e192430f80f305fa17c436040f3816617f42d685bd04220cac01f8f431bba3ed47ca8e950512035c88340b1800e153c2a5851d000e153c2a5837d077203cc81192b3016231fa079d0070772001c34382fd20460c0433b8675256605ec1ba86eb058a17f43838de081631ac4328864f05621fa2055c6170c4900ee76a83e71d9100d653e839914f1001e055800715ee2b9c15f8b6a800f001c01a803b0dd60b0443a403b806a001c055803b1d8602c459a884707720bf4811830104663f6416f820b1716374c26982ad057e0e8421287ce816300d401d8ec3000e02ac1dc82fd060208cc1178fd90cee0b7c09382ad057e2bbc0fc80f3203202c2079c5930d0e0e442df82dd2446185a058c4150822125c067403b806a001c055803b166a02c442382fd20460b7c68285f701e603f41d8822881fb17dc6e98f4481e7187418540b1807602ac8be8300814b077c4e9847b133500ee01a8007015600ec05883b905fa3f6433b85f7014a2bb469284d709261ac405990190615029617e82df0602049c1dc8fd915de408c29184d10dfa187405282291ba621242e340a59d5e235201dc03503f6001c055836d05de1a5476783b905fa408c18090070e0a19d416f812709a21464249887703b2443411182d11ba621240eb819d00760c2459f828522ee430201ac00701561a1c1dc82fd060219dc33a80350c32345483a837709a2135480380a50bfa0cba052c61925b900d6055830105fa0b7c33b83b90e0a408c003836d05de00d434f85eb014a134c079837702a2114c8218ade81e70c0426984d5024e0bf416f86870c3a349c2f48209110902968118007006a1a7c2f582fd0cee02ac0528d231a4a0dec40780fc814b0ee40529023000e00d434f82fd05be19d433b85231afa052c1bb80cf2032459c1e58ce50c2d02968118007006a0bf433b80ab0d0e187469382010bd2348c1bd880e806b1804055830105fa19d433b902307721a1c803837709a207642fd80352032483c30b40358cea171a003c0ab000e00d42a383b905fa0c040c682df024e1bf457780a5074218943a5902307720c040558007031a0bf405284d3200e049c16f8aef06fe094433a86770e0a0db4177837724560544775845307be2b7a052c03501560bf4052832d045203cc80c85470dfa08bc32486771a4a146433a923081e703cc052832d045200d405585470dfa08bc32480070602049c57c40f3806a02ac17e86770af23492052c0ab006a0bf433b8d25107202ac01a82fd0cee34942a386fd000e0ee434380f3014a0ac43248be31b8e033a052c687000e00d405582fd0cee3494079854706c60b2c07280a5006a02ac17e86771a4a146430040f3892a03cc1b182ca86ef1a1c294432d806a0bf400382df077206343fb925884070c240ebc87f16021fc20c6c72d0021029637e8625089a40640674035800e02ac34383b905fa408c18087050cee0b7c008812715de063492d803509a6) (ReplayFast.packedGroup 6 0x19dc57042dd8fca081475587b3097d04e656380d78b3204e406b427f8c3a0c12101c62d04fd0676101819c858b335466f847d19510a062ee8ce884f309e41408cd6857b0754541428d910e333c0a68a44851308cc440822e850b186c3074281872e0e6c65c427987320e6c654418d9df206343ba40dd81ba3232137cef11fd1098652689b084a701640bd4251817607e2110c687007643b407580bb00690846900852484170b745c58139020907d62ee81eb8b9e27820efc67d21a5075e8e789dc833727745748962831b00b42a0841702b505ee4f388ff137e272c4c089dd13421e6c49c4161a3fa11920a8c625196d04fe35386a91891041633a80d7171503f635386a91889036e1ce8aaa81af10440cd40d18b32185a01ec47d0f9100ee8068049060100d6139827b0c3a40ca003c007060242fc1ba8007007a0c02003c361000e156c01a80070076034478d8afc81a300ec06b8fd90e5a177c97c8027000e00a401a868701a24bcc00a8c7b20c61a7c2e4882d117d035e01a800701a200ec343869f158e035c016801b096217ec5dc83c11011034601d8035000e1a1c0688015005202dc0608fd9260a036c30083ab065d034601d80d7006a1a1c97986b501a1035e01a8007158e0acc40b802f005a12c435a80d681c300b42d0403b8076063401a80071c1a0dd206bc8770452130c2de85f68077063401a800715fa00ea055c39907362c1a01dc03505fa19dc18081210236063456386b5000e1a1c01d869f01560a3412985fa8157001c0c680d6807719dc95d852509862d6c09f83c10bee03f201ac0350ab6001a01ac3b9007600d405580072402416413780f28157001c01d869f015617ec1b187491fb20afc70e40ab8076001c84290070d0e0bf433b867509e22022022c5f9050900fe2a6900880770d840038035015600ec079872d1ce6004201dc30101c200fc022803a81c302ac15d818d007e001c1e18db4815700fc02280ab00760c02055c03501560544041807f0e5a0044070810482a300fc055804502c22b4c0a84161846616f411440ab860200d4022803f16b60584055803a82c3005403f808522a61132055c03f008a001c1e189f50156054617e813f0c020dda055c03f0156001a079c6b71bd500fe01f8045806a001c2a68cfd008a04140798d090a9a0414003830105fa049c09f870d077a2ac4225844d0c46186c46d40f3878203ca082c72d020a0042079c4f70e1a21ea054c3c10151011601a854d19fa011407985ff000e129c811830105fa211c2ef81270cea0b7c5aa80310c1a033c1c88409156103ce2a68cfd01e504163118eb881e7084417e4045806a153467e80451fb22bb43068007094e0bf433a82df0e1a17dc1c881051aea033a022c0351fb22bb43068da1023e049c27e854d19fa001c253868705de408c5e380a909ee0b7c1d983910822102413c804504a2311c079815113ea088c067415195a60db457a837502f6064459589fd164a2bc41a5844e81e73f64129403586c200d4079800709e2401a079c035000e1a7c07986cb0d420c0475e801518a621dc06bc2bf1bd5032e39c8cf680773af400d8c8a806b00d406582ad007603cc2fb82fd045e0b7c0fc403b806a032c01d80071fb202ae15682bf07860322054c4f710f60b7c3ba403b807600fe00382bd05f900ee01a8fd9000e13dc43d82e105be1dd400d8b55019603cc249830109a6033c1118e18806b058418080f3015217fc06588c70926001c2f582fd05ba0b7c2ef8ee902a2075c1bf803f01563dbc6f98fb109ea00ec18480348153032c46380f3000e16b406b82ff0c023bac17f84930bd602a459a876b041502a638884f5051202947528f6f015237ca06bc0cb01e6231c00382fd05be180406b815110223ba2065c0f30196077c24983a50bee0dda0efc1df01960c0400382fd046608a433b85bd0a4a0de20efc0cb02c303cc068c5252576077a065c30101a23f6400384a70d0e049c08f82fd05be2e2c11482a50782098426881610196111c11041618cea049c7ec8b8b0782047c253826109a6325c16e80bd11aa3e9495b40cb81e6034417e82dd0452049c7ec8b8b0cea047c0fd8007094e124c1e081eb04c2134c64b836d1f06047c253826109a603242b080cb083a180c0528c871efe34ec7a08b3f02670f547a340d181a20c0206bc3c11dd5034609982fd05be0b740798493000e3ba416285ff03ea05440eb8d0906fe3e6c0b085eb007e02ac7d08f6f1be63bfc27a828101ae034414441d7823e129c13084d303ad0b161e082118c023baa099c0b7231503ce1dc800701e60aec162813281e70c040799059000e48041ba8ba103ee40b41db869f0d0e191c350869505fa19d410893231fa508461d2800706da1a1c17786751fa621d42b092b700660f62079c3b901e504fe59a820a81e703cc1628007057604ce0c68dea81e70d8400380f30a4a129c3438133037606f45c682a4826708a400380f30a4a0dd40d480b7205a42042788655245613dc2fe40f386c20dd40d480b7000e04fc0798b3502661f3417f4133a0ae129c08f8379159e13ea079c00706ea2e841ae813f0ac204cc8169081076e1a1c17782112576154c64d8d15210603f405980f30be243fc01782a50a2503ce0dd80f28423129c26b86b10ca503ce10880f2827f42547f0813e81e7)))) (q (q (ReplayFast.packedGroup 6 0x32846348a3518f1008e027800707720164011885104861b541b54023809e0bf416f8675060200ec00383b900b2187473c86870046061c0888289009212f40828ebd08220e8413680cc822300ec0888256830f013c00383b904fe0162088c04f000e0ee402c861d0d0e0adc4178653022209ea011c687009e001c1dc80590c3a3f8c0308e790136224432082a7048a061c1638022830f15440c390368077013c1dc89ed077200ec17e830102420b7c12b82508077013c0eb82b700750a162f38049077d00ee02783b903ae0ad417e82df04ae00ec14442578d2a17da0ebc04f000e0ee402c861d04f60af41f541b3882a183a0d6c61d0c21066e5108e8682eb446c7d44169824e3a74774413982d2203208ccca7209218d208bc59d202503e63258083022e3a04018404f8772013c0038059204622b417e40db988e407205cc7b90ff5013e1dc804e814f1a2434589b880a71624142404fa046014c00380590d0e01b4053854b086a1acc2ac804f023202e2027c125104a4c1417f91ef009d02e634381ad01b610bc51140a7800e0164029806d0cf6083407c86970ab210bc2ad8843014e262424a87fb12ae2ba405c89870b16120a05cc2d912d9029e33d831f0dba029c4ae814d094602e208cc55b0e3503e6003805900a601b406d820d0ab6156421788d0814f0c7c4af406d8b26078c2ad85c706d640641498f4480a7001c02c9023014e014c03683ef01a22a4406d81751445034600385931e2e078c56385c7005e0e1c82180d080db001c2a88e3f0271014e053800700b21a54811820d00a6164c0f185c30b9201b451f867b0ff61e5402c859320da198434680f9000604f41fe8119149a2eec50c8bf90ed2301208ccbd5174628540a6853081f341b434680f9179628645fc873917b103e6836868d0cbe19ec40087b10b5e1f5c2d1406d80a6001c02c85932046078c2e185c9014e1994354865d19e21a6c3f687af085e04f450e831f1836492c6084053800e408c053806d00a603e40038a9081f3083406d867b0d7a41b43d186890d1a286c19f856f1779036e0eb80db063e30142e98c0081b7075c2ed85cd063e3022029c20d00b21aa432e842f0336158406d84530d36104c4fd8393207e218c029804d01f20a1206dcc310a06143461f406d800e1a54811820d014e19ec036856106f2200435687b10e0606cc34c869702321d84998932f01b60c1c1dd850d04ae0b645d943bb992a0cfc5168aa484af19ec356875910021ec42868c6d18e631dc0a68d4108fa0cec12b87c8860f0c1c62f40db8cf6305c3988c1d01b6304a08cc6970d320c7c5098a5b143a162c08c8f7d17aa2f5c50a85b5159904665e28119179106ce34a81b314450de635386a90cba03f4619819b184e16c462141758d5219740cd8a1d063e304c6088aa3183501b61068a0b0d2a19ec0ba86a90d7a1fb4036869b036732d450081b303af4b6c2ed85d3193106ce33d831f17b60eec6ec41758336287418f8c1d1842304c60a8c11183614d460c40a78d6a001c02c902302ea029c78b820303660b1c38640a782ea001c81180a7085e153410686950cf631c435e87ed06f212548d383df0fc2075a1bcc31f12ca258428891a68337312c6274175800e016481180a702ea0de440785c91fe208346388843033626344b686a920da16bc346895883371a5436e844f03361f8c3e94379887213f4253820d00b219ec6388843112e119c3548fbf0fca1f4c3d9844f131a125461283930e22135c1bc8cbb08d512562eb8bbc88d71ac47b2860e889f0c7c4b089211422256221cc20d18e2225c21c86a920da1a24346896488731b7460b8439183905d600380590d2a408c10680a702ea203c2e4849317e6148c6388fb70d4e113a0bac00720460834053867b092a13f47798b9308ca210c233846b0d5a0e4c38184b11312260c0ba8113195e136a0bac14d02ea022449244b1863e3f3a24ac20d112e3edc217c6a70d521b7460b40a7800e01648118ef9085e104c053845b895215040928f86885f1a547058561000e0164811820d08b610bc27e8ef31726348c1c9846b88ce1aa45528fa7067d119e36e896c88b712a42c98f7905be0632217c0072046083425485410cf6282c6388843112e1a6c3f687f50fde1ebc3bd87a908b63efc0ee8393198e3e1c1fe8467183230442178adc88cf0c7c2b78ba888cb1a9c354897488b719ec3f686bd0d52114a101c61b0006406444f41ad80b22a5c3a081ad086a080c5a0855b151d0fbe1f787df0e8206b42ec820288a7306c18f8baa889f1b6c6a944398d4e18f221ac61b1fc503ee30d80fa8857494c6d24417932a173c7e443f59b3e3c2c1f38cfa8317062c1c98c2487e70e743858f7c87e3328c1a28c5a87df2a5c2ed874087db350c0c143eb8c3a09d2105c9dd073626c2027c20b009e383a1f4c54d22650e7e2c082791f5d0e061cf838087cb173c7ce43e3a29e40421bbc7e510560dda1efc4fd0c5e0362098c51902610f6632e846a8787314411c8b2a84c3177495d8260877f17dc144437d86fa30ba1dec98d130a264c4c18a35131d0ea616f85f704a1082e170820b02c64b42128c2891bf6094401d439f86920d3c6114385932a0d144c0438195e20d14582437d98d22f445868fff197d0dde57591ad1a050cbe2f889ec8657337456a8c3c85df) (ReplayFast.packedGroup 6 0x8b44df86ff1361054600586231cf2148c0b4414b827e2d1418f814d143d04ae5ef828d18f1041652c8c5d181e0a8c67940f1a3fa1312058c3b51de9003e1dc800e808f4b0c400400f808e003c0118007041a156c05840ef840e001c15285e706d60a3c02482288163055c2fb852525763564034c9dd04c227a2023c00f094e17dc3438301024e37ec0de8250801f008c003820d00d227a44ee8187001e147c6618046801f001c011806913d2061c18080ef08b6003c0d585f70a46036405882931f8103be03480070046277449c820d027e41e43e989e9030e26540a58fda80d3008c003820d00d2055c2fb86150a4235644ee8995149a0712034c069024e032e16382fc816317dc29180d91e3d011e2fb8d5904c1002e811800700160ee417e867705be0884152841b0451002e1dc804701e2002c34380ef2402189435980b11e964adc803800706020bf4090811b0cee19d416f80db25e2032a078c04700161a1c07792010c4a1acc2a78401046d011e1dc804701de002c011800706021ad4089838125760412023c3b90016152c003868706020bf435a812102360b7c1528e11008e15ec078855b074a42fc6e380b28233189420040ef801603bc1dc82fd0c3a19d473c8ac7036638c418240ef8772046400583010236001c2b081630256048434382fd0cee0b7c15280ef02a2011e3598047030903be0d780ef201e08a20a8c6b1241e192a08cc00b0d0e046430c8f4b0b220ee417e832f034d046609581190046050e11b801c82570ee4005854b0ab21a1c200861d0602046c0908d1505fa0b7c0b182a5008e06142bd9007058d011e02382d10451046635a800a822311ec112400ba046002a083c67d06ed027e33e91688017027c17e810700160c44999400b820e027c17e82df0cee0c041dc800b0d0e02b4152883f044208a400a82a7056a3872056c301015a0bf2083c09f05fa19d41dc8007035a03f6121836a815b1a84083409f800e008c180866f013e4804005855b041a044c056409f813e002c35080fd02321a1c2b08150819700c42788390813f027c08c8007041a008c06540db854a397c114409f804603f40058561019a0464003820d02220b6c43d8589013e055c33e80db0d7a492c3e98cc1196632f431f8cbe8223002c2b0802301fa0334003820d04fe027a07ec00b0ac204440058007041a046409586a10d3e401c27e856501fa1ff2095c00b0d0e0b6c0578023019621ec2cd87fd109e3ba2065c3a50926055c2fb82791a9a3ec47e582c514b2032c6604111801604ac08c8023000e044434f900709fa1594180856101fb06d41e381130b92001c07e8143077903f633280fc828717241d281190926001c10681430092179a0a1c1ab07ea1cf47e483e1149a265a088c561022104ae08c800b0046001c2b086a1022308340ab85f70222277409f87fb21b6045c1f089a08233156c005410584f20cf408580cd020a08142e78cd8822f315c52a8cef0546302a04fc20d197233fc6288a5119d6027c0a683ff0cb1042e64f8cff18a2301c75d8b2a813f0f0c67f403b8d4e1aa460b401d874a330c28d8493073d002e1dc803b0016001c343810b013e480480385590356147400e84a903a615047cd802f08da0a943598625044238c4114409f8216008c003809f022e04ac4f681188257330c011811304890466089820d0cde02b208bc10b0076027c00584a903a6047c09385411f3600bc682929c821700ec005810b200e156428e85410e5247c40db410b8076002c01180cd013e3944085409f8ab200ee1dc803b0016027c11b8c470046042e661825713b9027e1808007007606ac0058c47024e027c34f9201200e371c2e4849309a64a5480683f5045a029439e87090cfa34444c58987042e262204fc127004605ec17e82df013e0b1a01dc00b0d0e04ac01d82db0232079408582fe807700ec80384fd02560e94005869f0b92371c62380070d0e08fc2bc8301040e20fc1528049033a08b44ad8a4d12c5042e0da81168077008c095800b000e0c04089817b0bce0134085803a8257002c011854721aa04ac64d817a8257435417e8301020f049c16340698a8e0bfc66382df054a17dc6fc400b85fa0b6c18082e100d204ac026810700160a9c003836a820f0bf40348023115a063417e8301000e0b6c16f82e100d204ac02488ad0512172434386751116044c0a180230076401c6e3851d054a1574083819d12b625744b2846112c506362ac823703ad01a617e82df0cee063417e82db05be001c34383072402401c28c82a50602049c26886b30c3a4a54806806904510c1e17e82db0602049c18389ed058d0c7e0278e7b0ff50c1e18082fd024e22b4163c2db0751075e2fb81d6815b06ac0564293937e26541da8fc881fb1a9c354866701fa309c1f98c32807704fc4f489dd007626844f189b113020e743ed427f82ae0412136ce232482000212bc96b13020b6412b41a7856e188499981a7020619c212bc96b1342278c4df89b10d22162c24f8dd6848b27a44d089e3136228d44ee41d78a42055c1d2861504f23eca056c0ad132900ee01d8ca4815b24e44d088ff015a27520c3c9dd0b96278a088c1ab0cfa1cf469741058cfa1ab43f287590f660df4925885f0b1a340a066c6a90d4a316a02cc65322b2183a027c351068a28c201dcc9f16e6)) (q (ReplayFast.packedGroup 6 0x23220ecc3251291075e8949306830f061c83681d386ca2bfa0e7cf3d131d0716284871d064a25120dbcb59064a31f20dacfd1064a4a820d9d157129d041e33d81070fda1a6c32e92ce820f1e1408341ad8d521a9461c41a7898e40ac39f88f2832f41b434d86a50fda253c3c28325147a43cc23f418d8d161a245c18a32830f4abc192928282f71a545b641698a9e005c0918e0e814302848e441618346152c432415593de17141aa89f282a346fc691414b8a2225220a1c6a70d522e9a098cab306922d32095ca071f7e2d3a093c355068e283a092c0eb04f5048633d8a051f7e047e1ae8b4c8237046c1aa835311c5046e48f835711c90466910894e822f00443fb410d91660c94796410ba056441453a41078bda1af2082c6950195040e287902a8153001c05440ef8b26392407740fd902606f2022c61d008903be2c980ef0cf103e6041807f016e02fc70140cb8772032a078c02700521672077c38d1e8903864e583ff134103762c992dc81b72c5c068cb111ddd032e00380ca819b258c19089148197002c58b80a981520ca497f40a980162d2204ac6190ca501b634881db0ba234d473a406988be3322027c61d05860c2a017c1c903bd008e2508154803b0e74859400f8d4e1aa4572400ba046002c84283b9003a1584005801d00460bf433b802f0196003c42780e1158d003e17e80cb005e001c0058675001e008c09f804f00d100be003800b005e0bf433a800f05be19dc1808023027e00740928221009e213c4f489dd012a1dd4054867d142e1f9c2698781192e0ff455089a100c21024064402f819600bc01180cc805f001c005801d019600bc0118381060204fc093806d109e24e44f48675171602a450b89dd09a619f464b89810ff61f9c1fe87bf0f022a844d080d7094a279a066c00700160074017813f070201a2065c55b003901b600e800b00461a1c253811f024e499c4278bd2809b1774526402f8be215941b580bb02063da47bb401d80164214065800b01ba01b401180070d0e036c00e85451c7e2b1c017802d0036165425a800f009a03c41458142809b008c003800b003a01b406e85451c7e2b1c2ca800f01a203341c080db039e03bc4ee401d81b6002c0368023000e1a1c00e82fd060219dc02640f18c3a03e2026c33d1d7a01340248095006a23fc4ca898113aa0a5c150401d8016001c203802301b60074066800700da013c19e810b020e03be19e88010f0e330c1cd903b0502293206dc06d01b6037477c806d05fa0c0416f845b0eea0ecc534401d80da002c0118203003903761dc806d000e38d206dc5231c0101b603680cb8b72002a036c559001601b40658bfd067a008c7338203019a001c1c080db193e2f0c6428c2319461f7416c87d481b7002c03680cb17fa0cf40118e67040603340038381021607144f391fd0b1a036c4b586ad0eb23ffc16c931f163d036e0118980819701b40058e670406008c00380cb067a15644ca893901ba260416c896a8197002c0368e670406001c2ac8023019a420c1c084070a92277433e86ad0eb204142ee80db0726331c08f8127109e24e406582d3132a03761c080cd0d5a1d644f389810472052c19d40cb80162ee43438bd31bca19e2036c0070016008c03682fd06020b4c08980ef01ba156435a833d13ba032c1c280cd0ff61f9c3c589e70b1a07148fe816101e21ae4513839d0d2632aa06ec0070602044c011855901ba03f4027c04f14820d2c61140fd867a04fc356875901fa04ac61e40fd867a1f9c3c5827901e103be07e885081bb008c03682fd0ab2001c005840705a61a1c69389dd13d218742ee89a10732036c33e8609126a03741f8869309461faa06dd1ad13cd01b6003800b080e1a1c03685590232001c005806d04a5032e0668bc318d232146118c8d19462dcc63c86930669003e2f881e30b85002e81183b9001e03bc003800b0aa2032c0a78e3f158e006c017836b0176403406d410982120432077d02301dd04360ce895681df0ee4077410982120dbc1fa40ef801e032c35080ef0601032e811800b0196154400790071b8e0764770810d023614742bd85791c220eb40c28ac7089210fc17782fc821b003c00580cb0aa2401c0ec82ff05c214742bd8e110305032e1dc800f200e043428e800f01960434803800b0d0e15642bc8301026220fc0da804d032d04360078007200e35a400590d505fa1c341d98e348213321c10481088197003c803800b0d0e10d41f4851c815b13944b94099890a4042007d0230016003c6b783010242032a02cc2d91175003e005800f0c3e026417e9333056e1b1433a82df1992016413d40998772003c04c8687000e002c30f905d022e043401180ac822f001c6d1800b0ab6187c343836b1f9a02ec1578653086e3452056c33d0216041c106839b0159041e19e80cd187a2f7c63c832b063d026600581170766003c6cc8099021a330c28f8007004627740e7839b0046001c1068151019a06ac1068107082e3c420a8c023019a001c1c983ab020e006402585c90511045e04c810d0046001c09f8cc313ba08344ca81c523fa480a086c00f24b6002a056c13f0cfa1f9435687b30eb20f9408b4099801e0434005400f801e1a1c00586231fc6026405682fd05be0c041dc82848133001c180811305fa0b7c005802302a2026466183a3027e) (q (ReplayFast.packedGroup 6 0x14c06984b70c4a01440c880b30a0e02d418d92a1103237aa05ac81d1bd62572059d2c5001e02cc4a08f750f461e943f7869b0d1a0d7409540b386360ab4490835305b5014602982a1096e003c02e80d3258a1b1c1ae837510d20d8c6f08297028e38740288a0b01661a6c09092a081671fb43f987510d7e1e641568b4d0262052459b405da58a017415685d9054d017696282a70bb22502028c3750b260172007c05300a2496c0aa800e812f1a6c3f687af24ba16ac4a7831b2489003e02980510d0a0a1c15084b700220d8c70e812700a601443428287054212dc0088de106c6003c07d81190166025c1c98ee324b9025e2378469016a0cfc1bc80970ce636c40f385c681670464505925d0726014c2a88695067e05e429184de801f014c0288685050e0a8425b80fb0022034c1ba828f1bc20a5c1bb844906ae158c0598e1d001e049e0a5812124f502ce25b8de106ea178c02ec46f25961702007c11918b2282c34d87ed0fe61afc8cc862713f2003a028c05100a6154402e87c3033e049c05942c7833e049e30d9045024e3782059c05300ba046416385510f86067c6f080b3072649743468565067902ce029805d033e15443e183631c3a0174029819f0aa21f0c1b18de10d2a147c234833f08de43b4059433f88d202d4226405d80a605840298267002201741c983630542046416384b724ba1a3470e833c82c3186c822816080bb0b1c02983750aa20db40b2869505420d0429281fb05460cfc87682a7073637747638f1100ba3d0a1abc55106ae060a1bcc44d02f240d21bbc551206e061408e856302c50d5e797903486970404759433f86ba154481b818502023acc19f8162868342541f6433f881611a4226416186ba058404981270cb505862a89037030a0404759886302c5014602981611e0a186c2ae865b0176024c2468b9504820264028833388220eaa0b0c0210ab215748e480930cb505562ac855d0cb60d7404991c882873c142ac835d1c0d04ae5568e831665028635486e481230584050816280a717840298695019614b2029c00701220c6c029814b0636156c5ae405386ba024418d868d000a04ac342854d2012055434d87ed0f5e084c0298b5920d904ae048831b0d1a19f434d812b0fd902461ae8090824f186c95a411f8f560ce2048c33f12c2144419f89610542049c002867d01221a142a6900900220ccc0a1906d09c6316430f8777023e2d0a199c0050122049c34a8341082615847cd8e508123049c048814306650d065ce906d0ac20cf2048c12d024e1a542b0851f067a41b43548d1b0122283a19fc35d067e156c5b4433f8ab2050c093855b20da0cf6345895c866741b433082a712763eb447342f185e222d2163c69516f104ae435812a84270554007420d8d4e0b1a09ec48b23a63ce209bc137041a04f2029c41304260e4c02985a28653122c04a855d0d6e0ac4064400f8cfa1af47508803039a003a037c41300de08363398340824f049c10641038736040a046c08d1e0d0bfe16b8bae83a73b741a68a08800b0ca400292bf05fe0ee4002833303a60bfa199c329000a1a54199932485e30bc40ef433b836a0b8219acb6313e22d7a199c2ff07720ccc17f8f01066a001417f8f01066602a44c5433581520762199c2ff000a04142ad81c5065f3c04170432b8aba3d82194c3b905fd0c1e0f680dc860b186493682918522037217fc00501a2001434a82d3801644b2163c58b08750af6503834b169d02a628882e0800b0d8400280a9054100161b082ff06c20012106cb33069627fa0eac20d04490016002835d03aa0c6c09341d580160892090c5072549045e163897f009f1ecc7f3400586c20014288804f022e49ea027c0050a220c12002c00505a6013c1b082e10559013e005800503aa0af4159832902421a9c35486a50d0a253c0278fb916a10af61b08117060e0b8492b41d5800a1a540ea800506c20acc33682bd0cd500162f08004863f0d7416083610be24acc1994307822e0c7a002c00506c2047e75181cd257100160058117000a0c7c19486a90cba1a6c3fa87a9060e047a194c00b0b5e250218fc00b16e216bc354835d16a50c1e8748950824325042ec8942800b002c08b82c102420b7c2f8865506ba430c841800515761694559412180164b04005869b0fda27ec1cc8120860b045c005894885ff002c5f642d384ba172416941d58bee0acc1698233045607541398fd706b244da16fc61905bd0bf60e68ea285c316bc1cc83d885bf17c438a42db8cf61f647ba865d09350b4e159861d23d50b462518270858f27841e68936822f0d8408b42c5933a0e5c4d442c39206253473a891e8097012c3944117822e001c1504117822e0acc75783750aba0d8c6e18e40822f0d7408b42af8d0a1cbc69183d10726117458442ad86362562153ca3912b50a8e15f82ad25de0322150d143228e2c0a149cf1b0c421b2454284891bc10a3626c8f25084e135a036c58b00d906ee00581ba8513164c724405f8956017a142c67d2119070e33e81c2850319fc59c427f8d4e20a2138c34b08b10986211841e80830a3c02042578d521f6a129c5dd08c109463418b7e81230594390405b8122016a122d1c904e2100211bc30b1e8a1abc907422591ca0d2c49e422186aa0d1c515420d86aa0d1c47442098d0a18746934207a5d2) (ReplayFast.packedGroup 6 0x43608685a282df07340ef4105820a18fa0b0c58b05e1052e24f868f0c7104f63718c2482630b7433286671ea616a2093c6650cce48f42ee83dc820f142c0838f9d021b199c09887b4820f19f410282f705b9041697080c482073cfc7a083db167d03de7e58ac919ed03d68d6901f2166253c0e68b2c814f02d4053867d0fca1ecc05a8d4101ea0e6458640b58cfa02d48598b2e81eb07342cf924b16e902d633e927121662e5a053c399197900161dc810d000a002c34a83610c51025e0e68b6680f319f4694405f83da0c52002c3610009012620681c0807717dc0674031924a242473a898e800b041400240138f5e09f49288f22800b00142ad8012800b00140e28030800b004c2ad8005064a1f040e289450d163c0483686a90091004e00981270a2200c600289251e02029c49f4013824e004c002803b064a22245018511064a19f42b089470d4e41a2009c00500f2004c61a8b4701523c0402f4013824e144403c809713121a9c2a7803b094e1a1400289250d2a3c0433e80a70152200423b906d065e1ec40e7865f264a168c1b280b50ad61b9c1c98b4b2352004c11c811d227a2f1c01883fd07820bba054c3650d75029e1a982fc80f3001433e83250f82025c4a386a70fce1e2c03c8103186901e60028325123e049c04b89470d4e01e43f687c10d2a3c0433e814b015241bc8369325039e198c1b280b50eb61d948d440978ac200ee0028f01036a00ec5018097124a3a8c0e6893e812f1a540d58a03036a0c9444489450d1641b42918d2c807706d40028f0106ca1aec01d8c3500bf0e6c083403b800a0d9435d81b51e02017c492809700763a8c0e68334812f1a5458d812109520d9405380972649029e00286bb1e020cea02fc325000a247c0da8f01128a1a2c34d805f0fd9025e3738523012d017e741804986ca24f2002c105000901162d98374800b0d84022855b0009011634a8b1b008a3c04093805f03da029c5458481027a08bc1158049052e19143e9886d186a37bc07b80f4827b07b46fd40f580be1a5458d8045024e3c040f680a7151612049928493073237e47d8405f824e144434a8b1b008a073c83787ed0f5e217c992862300be30d4436823d1515017e34a81cf024e144483787ed0f5e217c992805f24b62a2a02fc68920ed001634a8b1b008a3c0407a81ed038a001461a8521073637e47d940058d2a2c6c02f8187000a05e402f40f580be04f407a854b0a92001209ec69516360114310823c81eb07140e7805f0d2a18a458d80451516469c3f687af01ea309442f8393264a188c19584852395017e34a8b1b008a3c0433e8127036a017c0538a8b0a4609442408fc50926188c979813c82631e2c91e40a78d2a18a46d5405f836a049c34a8b1b008a3c040e7858b10fa1fb43d787850a4621bc992805f186a029c15b917302c1017e34a8127039e06d443e87ed0f5e162c43793250a461fcc35f8b1b0a9a017c1e48fc1076a04c454582b702c322440d591c31e3d04c62c584810b463f143228393052e08cc84b84de814f06d434a851f1ab2029c09881ab1c8604b48368f1f02de3a9a07ac1e901e9011634a80cb008a043634a80dd86c22c6a022c0dd0ab60d8406e800b1e020434022817b024e30d41cd81610be20adc0e7887d0fda1e144488561034d05860058eed1515011608686850a9a11cc00580dd021a049c34a8a8b090217dc288862903f60954780867d06ca01147218aff02c21f243b491910d7a34840ca81930f460a0c8de8823104e41fa0b0c6a91dce158401d40458d0a129c2b586230dce0a2c022830b08222e12086c00b0d2a049c9928f010016058405440dd821a03745ab818b01b905e6311907481bb04340bc809b0c4646dc5f9810d02f2188c005812708ae30d406e82b71121037600586951e0217dc54581ed10da1fb406e869b235219841244179821a05e45ab8179031704340c3c00b0d2a18a41b2855d06d21564565417986c21a545f9800b1e024c94170816186ca42f2086c36100161a5433e8629021a17c40908a8b000a188c09e862306ca15741b48307199238c471380c8827b002c093800b038a3c041b2830715fe06dc8c889f12385043634a85f70c42001409e800500161a542fb82b7031a3c0434a81c50d361fb43d785230c520da40aa810d055e061a086c18d021a1a6c3f6878502c24b8c89f819682c3253c0d9832522e631d20aac48f012904c634a818d186a2a2c0e7810d15461a6c99287ed0fe61ebc35f818a8257020c3af412783b2262a090c02b05ca07946534119812a159479b8de881af026c2a88d8d0696061205ac0d70d0a186c1018289094e117c3738b6f09e2227a059c007001f1784007405d8136186c8db40518c36034c1638160801f014c0078051219e0acc150405180a6014402e854f0d0a003c15082b3258a3b641ae86b306ea12dc62c861d06c6064408c80b30a0e02d418d92a110323872059c6a50cfa02cc4a08f750f461ebc2ab40b386360ab470d895480a3003c150805100a5025e02f8b6e80a30acc448400f801e014c1508f05219e1574722400f801e014c33e805d0d0a153c0288d011a2a046405980970dde247c795893c812f003c029805d0a9e1a140288d15023202cc4a08d0100220a8425b8deb255a0e6404b40b386364c74490405198b2003c02e92c50542))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c240867d130e24fc492821705362624098864482530d8435080a9000a1c8c091869f0b9204a4240867d121e240c48082171fb62444098c7d3095215040094129800a2422091c91313160c8c4a4412191d60c8c47240d98772036208cc39b0261045e489890f122e05ec48540f1839a298206cc005002d025e481890d11c2246408a8872810b000451082631d21020e79982191b59017e02f8585195a369a02fc20f03fe08546db4017812e24040e5891e800b001400b884f002e3dac0148025002a009c005920100be394c0429007210a395c27e8519010603647828a0d1dee21cc0c64085802e017c0058e5306c24a6c57f405fa402005c05b808500fe00a40128015004e02040058119029e401c34f90851cae403428c812f0756020c0788e530e3e017c29f857b117204e2078c017023242140059201004e00a401280151cae401c28c808301e202dc806814f06c21a0c16682290ab212e41874083802a00a41d58025025e02dc05f900d0106216c21281171dee476440a881900e607340814119a10a005c1b0800b1ca64a6c0058017004a00540949201018202dc01480271cae403424c811907563bdc0564119a00e13f49008017001619f477c86a1114a052c271883c822f02dc00a900d017e0094041885b084a02b200bc36506c2005c06cc00b217902e60a69118816b187413d8275010e08d40bb86d7199902b612d8200809747dc847401786c2005a016c1230095005e00b9201005a02b40a79085200e1a7c35084fd0b9219f405a80b90736293444d812713a102e64d389ad0d4a138a05ac9af13ca07d444d40b1809a0e6c09340ad805a005c05690d50d3e17cc2e4900709fa0d94900800b1f0202e405a8559016102d64d589df19f226e2058c58b0cfa02d44a189a3135a25c405889a4817319f44a889bd135e27944f0897f065a1a3c24f8196815b005c34f85f3005a0d94900800b015902c625182d70c4e1a3c1c540ada00e1a7c2e484fd0d0619f40568f810172138c4da80b113a102e633e89511326274c3e38da92036045c47e92f3014902b64e789e117ce138a02fc6830ce619dc31a402d802e00b4350814f0d3e17cc80384fd2402158433e80ad017203641cd89a700be269206ccc25154a1ed435386670f16269491e89c0817326bc1969239139102b64d58b991389017e35384e2805b005c34f85f3200e13f4900802d0976147402f80ad0ab202d61cd8c250f6a1e2c8158179136502b61cd92390ab2271202fc39b13c205e44de402d802e1a7c2f985c9001600b402f90d51356268c4a1868f0ab202e44d2405f802e1a7c80385f30b9213f4900800b0cfa017c0568949136a1a3c05a89c10173128c3538160816b26d41da90070a3a1a7c2e484fd01720e4c1cc80b5133502e609e80fb014902b633e84e30d52199c240856d0f4a1e441b280ac816b40fc43180e72009017e80384fd139e138c354836512f500b600b9201135e00b41cc80fb133d00b600b92010d3e17cc4f085c90cfa42cc354836512fd005e06c855b002d007633e801c802f001402f89b101b226fc00b802d13c60da42ae8de90192124404a89e7014f173c0ca402d945e005e00289bf002e278c09d805f01b20cac05e86150a4217dc1e59302802f00144f4805f002e279c00289b1137e127c30a8248802f001400589e900be005c0da86a9014d005e2c981ed000a26c41718635194e005c01686150a420eac6a540a7800a017c4d886150099017e06c855b06ca03642a38685001600140da805f014e11cc99289e30d520f82053c00500be002c4df89e3036a1aa433e89e9014e279c058c0b90189029e002800b137e036402f8559139604ec4f181b50d520cac05d80bd01622b2c053861b090a41c405a40b1817a002c721815f029a17dc1e580b0814f02f405d8acb014d017e00289bf0d0a03642ae81190ab2001400589cb094603641b4855d036a151c090805f1c8619f4138405f86d2157402f80c88243002c4e584a313ce06d433e932502422f84721412193960ffc0da8acb1ab624e202fc1a1012606240c2805f02c504660f683071852187480c8845046d03661b280050232279c09089b101b2278c2e7889a82330714002800b024226c406c89e30b164aec09f85cf07360da408c85611396123c815853326490716002812101b2278c66189bf136206de1cd817882430d94090800501b2278c00581b50d520f8492d9324836b1d6c611417b873214ec42f412186ca001400580d9027627a44ea8995090219f4090875a827f27a495d813e81b303640da81ed0be23f741b48de91c3a1954076817a836b0d9400289e913aa001424085dd0cfa26044ca81218d521f241b7857081b328bc1b2800b000a27a406c8121027f06d463c813f184506d63ad89b1027f1aa40264121801600144f485dd0a46036409081ed0cfa04fc0da8db109ae136402f81b70251017e17380ff00bd06de7aa8b6f06fe171a09fc5410a9a153c09f849301ee06ac3e48f1d06de26520dac0171e4a19dc65341b3873246b20a5c67d1132234c46c88c31152162c35482d704fe232c77c88c10736052a046c1cd0119052e280814a834f162c142419785ae1faa0b7c58b0b9e05ba0cac49f0a02490a0c9c47b22fd063689782bc8317173c52641878d52138a0bdc5f11db505e61da868f20a1) (ReplayFast.packedGroup 6 0x36a0b0c189030a0404403415b8a9e1cbc591879f095a39320aac267049d052e0028052827f0014896413d8cfa46b43f283930f8a0baa09cc2d3162d048e2c688331ef9048680c925506e2112a08ccdf7078904460e682d70b1a0d240a38f2f02fe41343a9410b927208e44c0409d889a44ac0c1809c820b3d1480c8c2881eb358403f83db1acd03767d58938817f40348338f66812f19f407a400587720012041c26d1ace0f3c03fc16700fe3b92040c4811e2501fe0b38e291ced001600280be8047150c670400586c2001401192010de9008e0418023029e0d84040402386c201fc0118081800a1bd2011c083092600144ed89cd133a04443508023074a26a428583971a92138c1b28b6480ff0d8400286f50102020c3508005027627344d4850b00461cf404b807f1dba074c51d4083820a046404140cb8c4e3482041c083000a0d844ed89b70dea435434f9085135217244eb80cb11062672065c361000a020404186f50d063f92041c00501060d8437a40838102032c0028683139a276c803869f0a3a17cc2a784470105032e0658361035600144ed89b70e7a1bd434f85f30926275c6e38111076a3c52065c3610102001437a900719a21472040c105017e02040908361021603740029085136e26a41b280051d82401c27e800513ae25e435480ca8243053c06e4119a4020372085c081000a43544ee4081810204160028361257d03e62a1841302b5020604080dd800a2772065c67f0fce1e4c7cb40bf86c2001437b409783561cf409688af1a2d02061b0800501020d944ed89cd09021a7c2e48ec1131a252c4988979053a1a040cc40838baa26dc4eb810513b1020600292010ded01fe8c889da804719fc3408b7a800b001401180ca808319f43fd403194ae045466e40278322487a002c023000a0372011c3b9004602dc00280152146030405f807f0052009401380810d0600c404b814f200e1a7c28c83c5075604bc41883610736020c2f781f300be01040c08138810702dc00a90a3017e03e4167813f10ce020a04bc031000a008c05b8015214601fc0128081029604bc1b081af15b204840b582151ac100c601180051021008e018855900621a7c2e4900709fa053c341810b0bde0ee4011809702c204641cd92430982048c03a8789129e1ecc19185a7131d048e31084430db104660a790070d3e0ee40b085c909fa0d841cd813f10ae130204bc031200e14641dc813d004700c434f810b0bde1724803851909fa053c34180050246008c1cd84c10f121ecc08c80752132025a08cc1191a8229dc7918a6a8247401c28c80051219042e1dc80310216048c0aa900709fa0d840c3836506d215745654187800a04c41b2839b15fe48e20b0c4a1093e26ca0aac031200e146409ec3610279048e1dc869f0b92401c28c84fd029e00140918161027e04c40e4813d094229fc1cd89451ea63c8a09ec94306462612091c0050d3e17248038519029e04b41b0813f0e460b240e4829b1d12048c4a18a7f1289048e19181ee82170ee401890070a3213f4002813d0216476409187230262243425082491231048e3418359048a433a085c031200e001428c84fd0cfa0d840918131121a1a9c1cd810b0f0e1014484413d8d3e1724803851909fa00140aa81610262243452e813c82c30d6486791c906be4a7a0aac0050d3e1724803851909fa27ac1b08131121a04f63538a4c82771a0c97941319222251c191898882470484470401d8d520072083c1cb262500c61dc836102621a7c2f780310296401c28e80050246041c310813b129a250c2e4836506d2159485e893d0dbe226c354894f07c205544a0413b8d3e17bc80384fd064626144c7839b0b4e1ed43c584c7205646048d18988820f0014481869f0bde1724002890d06ca04ec1cd8107122d04c60a5800506c2048c39181310bca05844028323027905860c381611285061e1918161130904c63918123121204c40c38eed14e1061e1a680b1121905de7558669106d05861cd886d09021db410e83fa82970ee43418005200e1a7c35084fd0b920d84091836502c217bc0bb814b128a048c4a6817b1e1225020a5c69f0bde172435086830646052a0bbc6a10d3e17bc2e486831e12045a0b0c67d0e4605840bb8179927a42f40c34177864642f40c3896c82c304ec27186a9120d04ee3198345069a29b2094c7d321ca15ca08cc119039207345398a71036e29da08cc11903962ad455f81b7156d04665318a6b036e298206ccf8914ca072455c4031877200c2054c91b11c2241c3548768806303641b080050152401c34f84fd0bde04ec28e8129027e04644c2803107361ed43c5902b0ac2262208cc67d06460d3c08c894282771a7c2f785c9000a048c34186a1027604fc6e3814b06460a644a2894d05861a3c2c583b50f5a3cd43dc90651f3e16da0a5c987131e05ec7848982827f2494191891e82771a8434f85ef0b92401c27e8005121e240c48b868f0b1635041da87ad21b61e3c3dc85b706ca241c274911922c23332054c00506c2036405481290e460b2409d829f064634cc3e08943100a013209dc123027a04ec993893e827b142c4c2413b8cfa04644c241298246297409481318a162432094c67d02322432054c00506c21c8c09182c901b219f434f86a10b921204054812902620a7c69987c88263)) (q (ReplayFast.packedGroup 6 0xa4a03ac55900e9062e002928080431a5401040d1800a034209cc005027105fe002918482f300141eb41678efe1ecc92583990b12075a061c5dd032902be97480ae811302242ee847b0732215421986650efa1ec4925406f8c061a044e580e124dd016617d800505aa25aa010c0b301b5003e0a189530d3e252c0a18953001e172401089510bea059a020c695039d00860a189530d06003c02c8041086a008202cc14312a6401c4a48637127e13f40378165018601644a080a521d20e643d187a50f4e1ebc3bd876f0d7e16ac21983fb250e13e2061c06f09fa25240a189530d06250c0ec8ccb050e2502037c67d129223940d5893f111213f431b84810ed205e4353857d018634ac4a3891f00de124a02cc0fb0043050c4a9893f0cfa253c2be8005127601644a4900709fa1da4472813b0042247c49e92871ffe436c3e84059929e050c4a9854900b22534886862304b2247a02cc93f028601644a941438d2a07ca020c041129a24fc02cd0d503cd01062d68941127e173c42f87af0fa6036c0a1868300b2254448f90990ab2010403a894e80b316b4803851900b1050e23d8fdb0c8a247c14f81df1205003e341881903162534842817f12061794007814312821534804891f053606944a484810c8a1f4c3d787cb129e0d744268dfd042506962a683630a32069424285868317173c007818b12820e6442f90070f6a1ebc27e877317222cf44a4814f1289062e2e7800f0b5a1a0c0c5891f042e33444a48eed1285062e2e7800f0316252477689431d9e09644a7418b8ab625140c58214842f085c0ef8142801f2544007920102862502020c6070d4a01043ca8559128e1a0c2ad89451dfa085e7f28940842b43544a1414386ba252c0e78217002e08544a183990286254431090d50cd6086c4a48087129a082623c843310b2217a0a1c94b039e085c00b82151286001449d8399127a0b6433e84230d42251434982191292151c104851902860a344a7849d0fd508661cc893d0d5219f495384e3172208943d780d310e218744a74217839e252c10b82151285085e4a583990b561eb43dc81cf127a240c10b800512760b6410c894d0d422514349821d12a2188410d421d928a0e642d587af0cfa0874069861d129e1fac25189470ab225249538b90843b24f43548225203d086627686a11289085625d821502fe253210bc1fb002e252c1cc893d123e0d245fb42158b163df43d6821506ba24f210ac0050d52162c33e893b0d220b6435c849f09424b1c4a241df83be254c0f9c1f301b5077e4a6868308f620640ef861d12960e6442f87b50f5e1e043e98aa10c8a10cc1fe8297010e184c1238243127a1aa412b83e1127e089480380d3080212dc70e851c83bf253c0ef86270d86252a107c0051552083c4a741f183e20ed47a740e181c2279a107c3191819080606d8007039d071e4d091ff11fd005e00b81c683ff1cdc1a141f7800a25aa0fac47110c106960d28e0483e700140598bec83db1a7c06d800512d602cc4b140538d3e014a0f4c67d0fce20dc3c58e1e80a7014c0f2c0db109e001c3fb81ce838b1a7c48e413f923a414c76f890f25b22432029c69501b6001c09f800500a607120b3c00502cd076e18b8964827f04fc2ae854b219e068c782828f019203940c28ad706ba38420e7c00505421c644a9413f8d3e036e06d813e82c343b40b041b5836a25a2038c50b05d248f2036c48d1729003e4a8800f027e001449d840f2402240a007c0051276187c0079059129a252c038829705620aec16081f7123e005c4818e7500da17440ed87b7039e1c943268841043d01c60079201001e240c35b9059000a16ec038805e801f00144a9800f1295076649f893d217a07620bfc1e51286252c0bf81e9128905fe84289030bca138424f850103da25049858a7f129e005c1b0817e83db240c2f286830a92402400b8a7e83d3156c0f2c9491296250c77689510bde42a40f2891e83cf252c4a1839b03ce25142ad8561129220144a38eed247241844a88607247625020f3c94b24e6250c27091730a021e243c387b303ce15644a386a703d225442f78e851e72253c40d894083d344ec202894f009a23948ec87c083cf250c4a4851d1dda1a744a841e580b20d740f240599286253402c8945031722340db4059928609542ad8561128e1a9c02c893d06ba24fc3e08805031501664a18561128e1284353855b0692076449f836100b224ea0f2c94304aa4214481801703ca156c2b08805128e0e6c2f2930e83cb251449e867d06921aa4400878722e5077e2c6894a83b3252493986a90d7a1e8c40281d924be25020ecc1d303be49cc4a486a910021e1c4a18d0b128e12840ec41df900a25443548943009a252a0ecd23d1295074e1b6813e819b002c0664167a30a059a0e7c6f91e51071e498894b038e24520e4c44d2256432a0dfc68309dd06ee16b81cd1e0e08e43d690db066d03e625480f8820b1f9c834879d03222e3a050c6810141033600280cc80871a0c0dd869f0bf6164c0bf8c29020a1b840219023037e410a0d7c00512ba243c0d7831d000e261a06dc00b01b507160028bec836b254418b8992835f243c18c89448343134c759419b89960eaa042c0850335066600c922c832f186c228418786b60564568417f8c3a0a444284167927609a448140db800a) (q (ReplayFast.packedGroup 6 0x3046f5402b818600ac4bb802f008619fc045402f805625dc061802f029e25ca017c02f12e200ac4bb80c3023e1404068800f03aa0d4c491897923b206544be40d1805625dc2ac8975005e25c4250811f0186001c4b6822d0dd24764733897d12de4c2c4bc408ba1aa25c2021c02b12ee1564232802f12e220043c3802b12ee156c4b9917312f100be015897721aa030a015c02b1f0200bc4bf897d008603443f286bf10021ec408f848109c6022c285897b12e204f449189790b1a492c668896e81a303444b980c30cfe070a068c14b008600bc4bf802b1f02022628284e28087010c083402b8086041c4bc802f12fe19f4061808912de034430d802f12fe010c23285611bfa150c4b9812112f6141412983b512e2354407c80050056255411f82a51a3a0c2469c4089805e25fc33e804311d2047c21183990112248c30e81670f4e1f94232812712e22c4c215402f8086030c017896f020e03cc09f897b12f20f840bd819308c9041e0ea8007045903ce4be802f12de047c0d98978805f030c9008043022e08b441080c30c3e04d44bd80f312fa163c7c0811f009e25e433e802f020e2004491800f0f62326c2a6921912e1045e06180f312fa010c08f80072402003c0ea804f020e25e2079c0c30c3e15a409b8e850bea013c08b80f3114e0d8c0248566822f25b4002831d12a9010e061811712fa21340618979008625ec4b7817b12e61584350897520c225c2021c11712fa030c4bc813f12fe010c7768970827f17bc74240438186045c4be8043001e0014061908512aa0c6402740438a9e002c6bb91b120c6010a08bc117027e25ea0a5c67d12f1045e061811f104225e408b813b124606ac3d787d3027a25fc2f78e54822f25e4061811712e625bc3508971103615844ba411792f2030c08f811712fe052c4b7813b124606ac3d787d3027906ae78387cb009e002c0e6800e827b120408f80c30c8a0a6c09e414b8b1a047c282924b0f6a1ea492f413f827e052c4b9413f835625d40618979027e25bc40d81c38d4225c20d5c14b032715844b9414b92f205ec4b7813f818604ec491811f04b24c744bf8d6f001d04f6842804e823f25e408f85dd12fd047e08b85cf12f5045e82c80c3930200144aa80a986360c84007800b009d02362ee8399032501d603988ae80e3017c027c071039e45bc011c1f30d2a01d4011890b00e2003c0eb82f7038a0d74046804f120d01d603881cf0046245403a81fd121a131c3c487b30f0e030c34a821303b901d6011807100ea073c82c90d50046242c48d847b122a02a4061867d1226124c68c901a80eb01c40078005120a0b540e7890b0186245448b858b10be173c45587b7121a1d1c0ec82fb123601d400b40a980e2073c011890b122a02a448b858b0b9e22ac48686a1022d02a6011890b122a0e6403881cf0186416434f90071236172423d91ad123202a448682050cca22aa054c3130d06134428c84470926005c7a0408d922a17241cc85aa804701c40eb8071001e02a447081df123a02344808361004633444828911121a0b54061835d120e053408f408d83ce01c40078915039a077c48e80a90186204416b808d122604f448d861f026a245c2c59205200e1d4c6ab89191cc603cc28e413d8d522454061867d01a3401c27e84e2811b01c400782d70d520cc448a81cd04aa23842ac855b1222243c25180d1123617740e1808d122e080c48c40d191c21564488814d0662057c12a807110220ca486a891921064c6c0968e6e815301c4054884d039d02a6038800f122a24640548901263a172412e81c48153245448c858d0d4a030c09e825d02762472038c00700e20ee448280a901a204fc48a80c30cfa24240a589190d4a163409e86ad1202099c3ac8fff120d052e0388e6b027d02a6054891b0bba2452068c0d100e204fc4088bee827f052c2ac89110d4e04fa0a5c90b122607cc34a80a9123601c448a81c5200e172427e8ccb0d6a243209fc9150cfa030c48587e70f1607cc34a8071027e1ad42e481e9121902a60f9814b00e235bc0549059122d052e03886a70d4a244448c85451aed02a648a890b01860f82038c1ab00e2416410a4071922a052c48b8007121202a448688e1122a01c4489814f121e06de28081b680e3245428581b7121e158448884a100e106ae054890d0186245448d81ab122602c628580b083d307f40f4414b829624720d5c0a901a3243448a867d0186156448886a70fce1e2c8b9855b121d02a600380d1000a24740038909122a19f40d5900721aa13f44899023015106ae48280070d4241644878917076a43542dd81451b8e06ac98c8ead06123c0a10ac91d02962452109c5c9038907ce48e81df922a008600280208187077c3438915000e24241a8834f068a2384480890704024aa4486839b042607cc3d1813b1216449c489909923b2246c2ad89190186243a109c1df000e24241a2890706a2238410092a9121a0d3c4808687122a173c2ee8917123648ec84c862123461b54485891312224b5c48c41f38aaa23120f3c35d120d077e0078347120e0d341ae890883b318dc0ec891b0b96108c2d684e1022f401c28c811680eb01d40ecc6a1121d01d621185ad09c2173c42f81170f5a156403a879512223bf448c41d7800a2c3a079cf3701e5066e1c1819a82f7173c0bd41a58576) (ReplayFast.packedGroup 6 0x265406d800f0d02272c07080430fca1fec3bf87950c623f544df836300d215940e3841d04ce055408584931f09010e00189e7003a272c07080090d4a036c007868106a60d1c49c80c300d20d944df89dd12d6128c0d88fd48077277400481e50006279c06d800f009600ec06e804300a2148c3978d2302260e4c3a2805880a31584021c04b0006279c00e80db001e03840378043137d00ee025800313ce007400480db001e06e401d404b8012036c007835306aa24e427988fe8087000c4f389dd0b1a00744d0800901c6265406d884f00d237ac06e80511272277400189e7003a00240f280e3132a036c0078087038e34042a7819f005604440c2403b80d201bc4df401d81b600242a686852012277400e800f1272000c4f3826f2639007692d80098006279c00e80db001e002447f83550e761a9434086ad0e8e00ea00ec01d01c6265406d800f001223fc1aa873b03ca26c44ea800313ce1a94340884f13ba1ab440087470f0e016469f81cb137e24740308dea803b000c00e80e113ce036c007800911fe0d5439d81e513621a9413c82f30409002606d800f00060794004826700560b5c02e40098086036c04d8551003a0ff40be80d70322002423881e513aa000c4f386a5001e1a04092802b068e4aec812404383ca012c4f489dd04aa038c4ca801d1362000c4f380db001e268407b80e1073a15140218101003a0ff40f289b113aa000c4f386a501b6003c34083470da220040a38787095e49e44df40438b1a05941fe86a50d0208d4302804300560d1c11d80a1013e214c3e981d1039601dc321404b81c6265415d804b046a46e2025c9dd00961ed43c587ad21b6038c4ca801d07fa26c40f289d50006036c007884f00f2268407092790a8a26fc08384af00fa00aa03cc6c905761bb435b84871b85012e0718995057626c400189e7024622444d0401d81c6265400e82350006279c06d800f13ba04dc89e401d81c6265400e89b103ca275400189e70d4a036c007884f00f219b44f489dd0396247415990b104e6268407b8087073a0a0427f8355068e0be44df88ff0186041c025407981c6265400e80db001e277407d82b300f20d1c09280c280f3000c4f389b10d4a036c00786810d5a47e43a389a100b21bb439d401d81b6037406d800f003a00ac16b800300bb279c49c86810ec9007600189e71272036c007835303ca1a9434082670e760072028c3992419012e4d08003139603842188f3a8077037402c401d8e860162001c9dd01c62654080800512d6007447f813901c6265403c89e901b6003c34086a901f6000c4d0803b127203740e3804b029a272c2ac89d501ee1d3c42984fd112a04d2025c1490eaa1d5c39a870104d6437c0b940038096007447f80db001e0a246fe8003046a272c1fe8ccd029a1b4a025c0db039e278c03c86a9003a27a401d80db01ba423c3d8893911fe003c34083d28077007447f80e3132a1874159807b0322012c017803b137d012e00e88ff0272036c007873b016900ee06d800f0d02493c16889ca803b001406d800f024a00ac16b80e3132a04e403c89e9109e25ac02e80dd00a2268407389e302ae0c64025891d003a044c25b89b102b637ac01d852281cf0494071899501b6213c2c980e7027b3784370846d0761039e25b81ce80bb038c4ca884f0c3a017494b84b280bb038c4ca861d01a626c44b58125005604e403c80db13c6055c00e89a100ba039a09cc0e3132a036c0078137868e04061ae80c280f3036c00780e3132a0d844b5860b0c3201e430783fd0202038c4ca89dd13420b7c90e81f513c501e603c893913ba04044d08593024a00ac35489e301b6003c1a983e080f304dc2c989e301c6265415d81011342277403c89d50c32036c007839910be08243d6808721b6091c13b802b046a333209bc1011342277403c89d50c32038c4ca80fb05be278c89491e88203038c4ca80db020227740718995026e1a142a684471272036c007812500560d1c35480fb05be05bc4f1413781b6003c092802b05ae01e430c89b10a4a4aec105853711fe154469b86b2824b038c1ae89948203229c06e40fb81b6073a073c60b001d01e64ee80e3132a036c007882f06c215642ad85c9034a25ac4e589bf01ba0b5435384a30d2601e44f182df0609038e0e980db800e04e2060c4492516062408081a0815f03440074091802a1d72047c07b056645040028229060600640cd81bc80771564048402f81b61a14060861d0d6604dc6f582b9005e023c13d402f8d0a001406080e3005e0344057402f81821a1430e86b3026e37ac07d924f005e038c3508005094e106418583c70c3a0c2c15c80bb01a237fc01a812501ce025401d40e386ba036e35080da81831a84034c02101b604f40348e0d00d213cc2a7855b01a21a1401480c11df21b1c46688dd2522237c8cf9009075e3f2c46b88b707320982034c0db0ab6129c342835d00d204f488881a901c609ca09ec07b040104ce15483748207040c59f83e7026504de3588e78824b43b4092900c826b13f480392ba8243054c79290fb09b1047e1a981ba822f02ec87e41078a8a157c0c340f98882124a066c3191235008601080cd028503ce064828f0ca5034600280072046397c003800b0602439c038902303c5022e31080bb0556194c2bb8b80808705640ff402f817a)))) (q (q (ReplayFast.packedGroup 6 0x16c04180a8804714640118984813303b40338519074a02ec311809906660e2204dd0070a3202842ad809b0162037c1d240b18ab6401c28c85590af2027a054c8fb11ee23bc40d88ec8143401c2ba900700f214642ad80470ab215e487683a50136027e06780050be600b4114409ba10a371a046c55b01a2157419580c90af608fc1b1836703c6023408440958d4e26e45528b1880971a9c47884a30095023e4388b29164e031458c404b91ce23c447b88f905aa1a4c0d3402f805e012a016c02f005902360178118811700bc5614089805e05d2043c02f226501f60178fe280f300bc8044077805e4772037c02f241d01a601792f280c300bc23a405f805e06f202ec02f0879016601786b280a3072c078403b8032006c2ce40098a86000e4e180090005002e90080468007000c0028051001602cc5f8400b8076002c00280b3170d00ee009803b000e29d2028c013000a000c0bc800b0c55012680384fd022a0812018c013123500be34386830286000a011c0d1000a2b02010c02f0092008480384fd0062004c0114031806202c44e84031a4022792010c39b01a2253c0108cf50062142c77684c71a0e1e243d9820f063e0f944f14049805e008466e900709fa269c068894f06ba06b41b08bdd0092336c9008a92809319f4271402f935a00844f38ed1000a03444a7916d0736142c01781768083186c0244035911e3dca016c0fd054900461ae8047200e15ec341801105660d8c016851d0aca13ac1db8034805b011c00882b3200e0104027857b24021a7c6e884930d060344016808f00a2003a008c041200e15ec023920106c21a0c06880110c4a0dcc02c86b30b2e017428a84cf04621ca494a405d8af6147470e85611015016605d80c71bc1014611481030e3e0bdc0c780ac809f4214023404181a201041b1859306c20d7402780bd009a1a0c803908500a2171c278811880a30ec41c68d1e809f0d7478b85930279010602381910042034400e85c906ba013c0208003001e00ac2fa90070a2a1a04354834709fa4644028884b13c2276c4d78deb0b1622ac0cf86aa8083013c1ae80d1000a0084001800f0056401c216851515b61aa427e89cd139e25844d380730b161584020404f808e0074026842d0bea401c27e835d01a20644027805900ba003c01586810d520d1c3ec89bd02f6276a02ec047003a034402685f5085a013c1ae900700b213f40c8800f0056278434086a91c35016680384fd01a20644028c00f0056267c34086a9068e4642027c9cf133626d41da80a5200e13f42e489cd07321b8c42f404d8042000a016d0ed01d240342d9802d02d1007634f801c809703441038420808f004c02740438a160132020d10913821a4462a403f8aba370a01ec04d12c5004e06881fb0082003c0098319000a258c0fd817f0396401c0fd86830632001401e905912ca00fc28c86a112c225740bd8f0912b100fe002835d12aa0b5c82c89652566401c27e895b073606dc29b81af15fa239a01ec35d0396401c27e83190d0200144aa89690d520d1c01e895b0a32138c4b0403d800a0d744aa82d7103a3bb41cd853712c2239c2ac855d219e47240728de080270c640fb400981a2004c01e80132402010c02880d1007e03641b0805d0cb6031c2b2846d06ba1a7c20180690c92070403087b50f1645cc004925b07290026009803f00be0d8402e865b0d0601a434f86490d6603442b280432402100c06c805106ba031c23681c100c21ed43c5917300b2401c025804701a600245bb404782be2cec2a9804709a205aa034c05906e9017602c8013017a0172030cf0719da2c8473a8a9c80bf0164009803f0aba196c02ec0b71b890166009920100860d842dd909d06e6017c4884043a0b2004a01fc0130086229c01f40518bca173c54d404b952a2a64543817b1535011e5238a4b149205ec5214043808e010c01f404786ba00fa021c0130c421a0c80382bb1db23c6c0458de3017a324425986d90cda154c2c184c9012a40ca01fc01301a200f69008130805f0e6c332810c8027004c02180ae8027004c4e4802f01a200f4007831906c2257a017c0d10026272401e8b61063200ba01ec9a51dda2704027814f210a26cc12989c4805f00145db4013802600bc05789b321aa270401e898906c233444af8999063205ec4889085138900f64e480af002600bc4d98047007a43544e084810bba19f414f8911007e2664249817b011227142f98d54807f1a0c01f4047869a0d1c4c4835d005500f62ee867d21aa2704240852f0fa61ebc6688999007a19949254043800a3222009c0af13921a0c496804313120a7400990d51381010e0e683530cfa1a0c80385191382004c14d8911210a0d744e28465008d004e24081cd06a61774046852f13321f4c2a687af0e66004c0d5877904ca19dc4e389c5046a03ba01dc005064e0c6c53d401d83da02a4001400986322f52001c0db001e000c0f28009003a010c254803b06a60d541a3893911fe030c01784e70a46054201dc1e513aa00ec06d800f0d02000c4f3801d0d4a002402184a90a8203dc0718995109e012c1fe85610a7a158c29185710242064406981330c49012e0f289d5003a268400189e70d4a00ec4f480db001e1a040048043106a0e4c7048d22808707944ea803b13d2007407b89a10006279c00486a501c6) (ReplayFast.packedGroup 6 0x6447b88f911e223d40e683b509023d1a00cc04d200e00ac00a800b000e046c007806d06e2134c86a8041139a26dc4eb8481076a0062020c04d05ae401c00a84d307260734791816b0f5a051c86d8338806f00dc0f589da806f17742ea4025809a00548039141210a132c00590d5005a44441144017809a004400b401f809a17d49844017802e0054005835d23e1006674f8e5d02da3c5200bc04d200e001c007806d002a42141b884d30016435400b8df9052a1b3c0fc4017809a17d4052807f11ee23e447881cd076a3d1a00ac04d003a0054832800b21aa011200ac04d21aa01b400a801700ba013400a801700164354036835d00b64084026801d06ba001c03680251b8e00ac0078005028a011c2fa80150b92002c86a80c7017a40b4236807b003e02942a68041013a093c00c8375054a0a5c03a401f809a0074023800700da00946e390d5001640b403d846d017a031c1ae802b001e00140a28015002e172400f854d00820274127801906ea0a9414b805300f201da00fc0a300fe23b447b839900950056023804d003a0094003800b012206640028303103e01348038007003a015c03d835d00160664012806d012200141818dd324ca0afc6a284cd005a00bc06a83c921aa10a405280371c8a11b400f801480af0134803801d004a13341b9803d800a017c023401f87aa007c766403790ba228c72c401f86f63d8a00ac44d1ae2007c6e48db304be249a005c04d0d3e011c2a784b7001602fc80690c906ba3cba005c04d200e001c007835d00560d1c354806d004a371c340854f000a051425b920103f6172400590d509fa401402b84dd093a14e40c1819106e6004400a8069007a00dc18680652322276c49b824d13c901964e689d1049a24ba01bc06705ee00da01ec54f00da258401e895c806f36141b680371d7e01943668eb11d6a01ac75b4057809a401c25b8d691bc211b486a9201200a002c266805706f2004202bc04d004a001480384cd005a12dc6b48de100060d7408e805721aa48048028007005601b46e3800f0a9e05142e4800b06ea01ec432829700de005403ac07700ea01e603c830900fa0f9c43c407d8de2217203cc1e110ba0f547b1407580a601d41e788931b1501de03b896280a737246df8d8f00a6366a03bc967124201e441d400b809a153c886804d0d3e0134005804d004a401c2a784d30996001c2fd84b7000a419c02f837300ed01e649081cd12c501de0c480c11c49017e02f830280eb36241848db880e71db43b78990807b00f400b4009801201e2038c61f0cad01b6350804c80bf017c11440679cca35cc1ed8e6880c701cc1624061926e1774498405d88d2408202dc52702bd015e29381628007158c0014041818e010202ac0050369014e0099160807f00040df403d8d4e041201dd007009900d6900804c805f002c026402d80be0a92014c5610005008e000804c803712a400140178e52000a00ac551010d003631189f700ae2af2000c559200e146428b8ff30af6006c000800d002a00a40028099005a08fc8678108802b1a7c80385171ba20034000803f0b7a01c2006c001003615747f990070a2e00542ac80030d4e0344002804700a608fc15182230bea00fc01e8022800315747c880550d3e00bc80385c921da146427e855900061a9c068800f06a60004089812d219e118c011400181a2401c0078353002a005c00d857b0a3215640018001030209040a3800d00450006007803500023eec03981cd1d1500d603a809a805f401c34f80170a2e146427e8015008e17cc2fa8931125224ac49b8933015600d200dd007002e14641d24017a00e15d47f985170a3200542ac805b0176018400b801b032e0d9c89080d106d201dc1d5801905da0224027803a8037017400bc06100b60a3c05d90070a323fcc1d685750af6157428b80150ab2005c079900b0896432c80c80cf0052027c2fd4017851e02ec30d836702be005c002802e802f034409681c9013a006c1e2809f002e040a030c05b051e02ec80385191fe60eb42ba857b01a201840b0808c80c3401c2ba857b01a2030403e405ba00e14647f983ad0aea15ec2ae855901a2032402d806101822c2a030c093089a40dc03691af0c36405a02dd0070a323fcc1d6855d019215d42bd851709fa00542ac800301a21a7c2e48047007e17cc2fa80a100c643b41138067012a233c30d80230942016c0e483fd0a5622bc92190f080b71284501812d0726018481583110f121e0c3d987710f7a1e3c1fc805b03e2021202dc05b011e139459640a181a204b40018099072644840ae800f000a00b402580f501ca08a204dc00f00061a9c457927126590266068812d015a001411f92bd005a067204ad0ed00ce0f8c22a403d89fa06740da838f0079022e4b183171319016e04a8b1c807f17cc6e34029819e00962f98046802b00fc00a82b5008d0056803803f0aea157404c8079008e00a428c8015074e145c1e280d1004a04bc0a08f9105660adc24b80cf015a17cc77b808b00b5026614780c880b7016c041c2270d3d016e28c83a50a2e033c0028223033a008c4b3896312ca029c4ae403f814209cc01f8047014204ac2ac9007013603b404c805b0c46402a02dd0070ab204ac050809b1c7a02642ad827300b2187434f80e90a3215640688161025a03b400185f31b8e)) (q (ReplayFast.packedGroup 5 0x1348038003009a0344023801d0be6263c0368987076a00144ab8691001e001c2c582d50b921a046e3823f1a9e3b3418485b71ec61eec458802c800f000c002808a8007013400180190016001c1ae802f015e401c27e800505fe24dc4ed89af0736073429b4003809a006401780030846004400f4003809a006401780af06c2000c0048011179e01ec0664003809a005400c80af005e0d74001800b06aa401c27e8efb0f061e3486d8703017230b40098623123646dc013807a802b000c00c800b000e0d740178c3b002a00c2001c019000e00bc00180d10d55007e03d80308033006424080af00160d5400f835d0d5200aa005c04d0032000c1ae869f0b9200dc24080250066002c51586a9003d00de01788fc8067001c1ae8003144a1aa400c8481003e009602680190d3e1724003835d000602bc06882210016063200fc04d015e1a048fd9006803301340578001000e0d744bb86a9000628a44d38019003e0e6c4e6401f809a02bc0038049134d0066026800111e9005603d804d015e06440088171001100361cd8a368007013400c81a3002200fc09d869f109a17240018977139a24bc057811f13a1000e02680070032004401f813b109a1a7c2e4800d002a067c06885510f86378480384fd0006013400c8011007e007a001d2390005005602680af01a2001c4d481ad0df6407c04b908500a100360268019000e03440088015109a04ec01f8191015e1a0480384fd001a06b437d9191135d0036026801901a200442a8910d002a213401f81a3032202bc340900709fa0e6c00689db189a464200fc0af068e00aa00cc37500320acc0234019809a0dd41478015003203ac04182ca8033011c01980150032008c249816501a2001c1d2801f025e03fc0528063004a376c01c8f408067005400c802302ca001c01983a5003e001484a8025800e0e94011849303f60db405280631bb63c3c1258ec4803f124c0578007014a018c74d82f71e8100660268047096e001c80380230a3a03442a887c306ea0a3c70e4015808e0134003900700460842005c04d0902401c27e839b0e561e8c0944007809a001c00580150032422c072900721da005c265803c803300640264007809a001c00cccd1008e004403d4007809a401c00a8007223a4354023801f099e03e48864017809e0132003c047002e001c0178936800f013400b9085009a18dc00a83930016401c00390d500da13f44998931125624bc08d8061076a120403983f6802f00140268017003217d40384019809a002c003811b001e421401280370032276c47e835d008200aa00cc04d00da43540058015000e003c01b837106ba) (q (ReplayFast.packedGroup 4 0x1a9c009800d00760344939801d0b9200bc27e8001092600cc0018607019600543118059088a043c01089d8802b1f2435e829d0f4624bc7ef88e28027008c017803d004600bc08b80148023008c01d80290a390036068802a801700bc01180d10072008c270805d0036008c270851d00750026003801703b602ba003c017008e008c0038027006a00240368025007613f4068800b001e00440098481001a00040188493022e00cc00a4007800e005c004802f004600ec27e80d10032002c007801100261204000801b041a1e8200dc023008e00bc00b801b08d200b401b4019803a1724017803b09fa009423080190102007a01ec0d1007300ac000400381a2000a015c003001e12040154037893227d4379400380060152019c03f009900c600181ee8057000c0c540278006261a012c0031309007e0018c9c8033000c647401580060daa009c0031319004600189928017000c4c540098006263a003c00312ad0006017804d200e000c02680d1008e007400285f3001e002418b896500aa001c000806d12ba0ed41a685c90d0213f428c818b1b8e353c6894001809a000c068800f000a256c1cd8c250f6a000480387a92602062a004c04d00060344023801d0be601540078007131e00244c2839b0002401c0c584fd001a049c17a80428013) (ReplayFast.packedGroup 0 0x500020344003800b00da33140074001805e002400380230022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34005 : (runProg 6 (evenMask 217) (s34005,get4 s34005 0) p34005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h82 h94 h100 h114 h119 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u31 := (R u95 Z1553 95)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s34005 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,Z4938,Z973,Z973⟩,⟨Z1885,(R Z5494 u114 114),Z1885,Z1885⟩,⟨(R (R Z2718 u100 100) u114 114),Z6889,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4220,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z5119,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2047 36),Z5620,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7076,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4751 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z5243,(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨(R u36 Z2244 36),(R Z5860 u114 114),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3456,(R Z7405 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4824 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),Z5382,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,Z6748,Z2493,Z2493⟩,⟨Z3677,Z7667,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3996 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,Z4966,Z1002,Z1002⟩,⟨Z1923,Z5518,Z1923,Z1923⟩,⟨(R u126 Z2813 126),Z6920,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z296,(R Z4346 u114 114),Z296,Z296⟩,⟨Z1203,(R Z5178 u114 114),Z1203,Z1203⟩,⟨(R u57 Z2089 57),Z5645,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z7158,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩,⟨⟨Z483,(R (R Z4769 u12 12) u76 76),Z483,Z483⟩,⟨(R u28 Z1403 28),Z5288,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6245,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3505,(R Z7490 u82 82),Z3505,Z3505⟩⟩,⟨⟨Z799,(R (R Z4857 u12 12) u76 76),Z799,Z799⟩,⟨Z1743,Z5420,Z1743,Z1743⟩,⟨Z2576,Z6786,Z2576,Z2576⟩,⟨Z3758,Z7725,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4028 u12 12) u76 76) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1049,Z4989,Z1049,Z1049⟩,⟨Z1962,(R Z5553 u114 114),Z1962,Z1962⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6957 u82 82),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4580,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1226,Z5204,Z1226,Z1226⟩,⟨(R Z2157 u46 46),Z5750,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3337,Z7265,Z3337,Z3337⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4788 u12 12) u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u95 Z1487 95),(R Z5321 u114 114),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2380 126),Z6470,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3564,(R Z7541 u82 82),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4876 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,Z5440,Z1805,Z1805⟩,⟨(R (R Z2660 u119 119) u123 123),Z6814,(R (R Z2660 u119 119) u123 123),(R (R Z2660 u119 119) u123 123)⟩,⟨Z3803,Z7828,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4108,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1087,Z5063,Z1087,Z1087⟩,⟨(R u7 Z1993 7),Z5600,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),Z7023,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4733 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),Z5225,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z5794,Z2189,Z2189⟩,⟨Z3386,Z7300,Z3386,Z3386⟩⟩,⟨⟨Z650,(R (R Z4806 u12 12) u76 76),Z650,Z650⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5344,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6716,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3620,Z7612,Z3620,Z3620⟩⟩,⟨⟨Z942,(R (R Z4895 u12 12) u76 76),Z942,Z942⟩,⟨(R u36 Z1828 36),Z5473,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2680 36),(R Z6862 u119 119),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u28 Z978 28),(R Z4946 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1898,Z5500,Z1898,Z1898⟩,⟨(R Z2741 u54 54),Z6895,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z267,Z4261,Z267,Z267⟩,⟨(R u7 Z1148 7),Z5141,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2064,Z5628,Z2064,Z2064⟩,⟨(R u57 Z3020 57),(R Z7084 u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4755 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1349 28),Z5259,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u36 Z2250 36),Z6006,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3472,Z7438,Z3472,Z3472⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4830 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1700 65),Z5393,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z6756,Z2507,Z2507⟩,⟨Z3712,Z7676,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4000 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1017 u82 82) u92 92),Z4972,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z1931,Z5535,Z1931,Z1931⟩,⟨Z2828,Z6927,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z304 7),Z4412,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,Z5188,Z1210,Z1210⟩,⟨(R u121 Z2115 121),Z5715,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7173,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4774 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1412 28),(R Z5300 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2313,Z6326,Z2313,Z2313⟩,⟨Z3519,(R Z7499 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R Z4862 u12 12) u76 76) u114 114),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5424,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R Z2585 u54 54),(R Z6794 u82 82),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3762,Z7801,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4038 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1060,Z5029,Z1060,Z1060⟩,⟨Z1969,Z5564,Z1969,Z1969⟩,⟨Z2917,Z6976,Z2917,Z2917⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4636,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1230,Z5209,Z1230,Z1230⟩,⟨Z2163,Z5759,Z2163,Z2163⟩,⟨Z3353,Z7270,Z3353,Z3353⟩⟩,⟨⟨Z602,(R (R Z4792 u12 12) u76 76),Z602,Z602⟩,⟨(R u62 Z1509 62),Z5325,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2388 126),Z6611,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3581,(R Z7552 u82 82),Z3581,Z3581⟩⟩,⟨⟨Z877,(R (R Z4880 u12 12) u76 76),Z877,Z877⟩,⟨(R Z1815 u100 100),Z5457,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2666,Z6824,Z2666,Z2666⟩,Z3821⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4132,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1101 u54 54),(R Z5067 u114 114),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5606,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u57 Z2945 57),Z7048,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4737 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R Z5229 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2214 u47 47),Z5814,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3413,(R Z7314 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z654,(R (R Z4810 u12 12) u76 76),Z654,Z654⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5348,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2454,Z6720,Z2454,Z2454⟩,⟨Z3649,Z7621,Z3649,Z3649⟩⟩,⟨⟨Z948,(R (R Z4901 u12 12) u76 76),Z948,Z948⟩,⟨(R u36 Z1832 36),Z5477,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2684,Z6867,Z2684,Z2684⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3980 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,Z4953,Z982,Z982⟩,⟨Z1903,Z5510,Z1903,Z1903⟩,⟨(R (R Z2767 u119 119) u125 125),(R Z6900 u119 119),(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨Z287,Z4278,Z287,Z287⟩,⟨(R u71 Z1167 71),(R Z5151 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2076,Z5633,Z2076,Z2076⟩,⟨(R u57 Z3033 57),Z7107,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R (R Z4760 u12 12) u76 76),Z436,Z436⟩,⟨(R u95 Z1379 95),Z5269,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u36 Z2259 36),Z6041,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3491,Z7464,Z3491,Z3491⟩⟩,⟨⟨Z758,(R (R Z4834 u12 12) u76 76),Z758,Z758⟩,⟨Z1706,(R Z5404 u114 114),Z1706,Z1706⟩,⟨(R u57 Z2521 57),Z6760,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3719,Z7706,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4012 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1021 u92 92),Z4977,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5542,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2849 u63 63),Z6938,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4528,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1217,Z5195,Z1217,Z1217⟩,⟨(R u121 Z2123 121),(R Z5732 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3207 126),(R Z7204 u82 82),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z491,(R (R (R Z4778 u12 12) u76 76) u114 114),Z491,Z491⟩,⟨Z1447,Z5308,Z1447,Z1447⟩,⟨(R Z2320 u46 46),Z6343,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3525,(R Z7510 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z811,(R (R Z4866 u12 12) u76 76),Z811,Z811⟩,⟨Z1765,Z5432,Z1765,Z1765⟩,⟨Z2632,(R Z6800 u82 82),Z2632,Z2632⟩,⟨Z3778,Z7810,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1074,(R Z5045 u114 114),Z1074,Z1074⟩,⟨Z1974,(R Z5575 u114 114),Z1974,Z1974⟩,⟨(R (R Z2926 u119 119) u128 128),Z6986,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4660,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1234,Z5214,Z1234,Z1234⟩,⟨Z2175,(R Z5768 u114 114),Z2175,Z2175⟩,⟨Z3372,Z7279,Z3372,Z3372⟩⟩,⟨⟨Z620,(R (R Z4796 u12 12) u76 76),Z620,Z620⟩,⟨(R u62 Z1516 62),Z5332,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2394 126),Z6639,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3591,(R Z7562 u82 82),Z3591,Z3591⟩⟩,⟨⟨Z884,(R (R Z4885 u12 12) u76 76),Z884,Z884⟩,⟨(R u36 Z1820 36),Z5462,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2670,Z6833,Z2670,Z2670⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4180,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1118,Z5078,Z1118,Z1118⟩,⟨Z2030,(R Z5611 u114 114),Z2030,Z2030⟩,⟨(R u121 Z2953 121),Z7060,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4742 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1290 28),Z5233,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u111 Z2220 111),Z5833,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3422,Z7371,Z3422,Z3422⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4816 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1630 u31 31) u64 64),Z5366,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6726,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3656,Z7628,Z3656,Z3656⟩⟩,⟨⟨Z964,Z4922,Z964,Z964⟩,⟨(R u36 Z1836 36),(R Z5482 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2699,Z6874,Z2699,Z2699⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3988 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z987 28),(R Z4960 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1919,Z5514,Z1919,Z1919⟩,⟨(R u126 Z2800 126),Z6911,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z292,Z4304,Z292,Z292⟩,⟨Z1193,Z5165,Z1193,Z1193⟩,⟨(R Z2081 u100 100),(R Z5638 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u28 Z3091 28),Z7146,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4764 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1396 28),(R Z5279 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2280,Z6151,Z2280,Z2280⟩,⟨Z3498,Z7477,Z3498,Z3498⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4851 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1724 36),Z5412,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2550 121),Z6773,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3737,Z7713,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4020 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1032,Z4984,Z1032,Z1032⟩,⟨Z1953,Z5547,Z1953,Z1953⟩,⟨Z2884,Z6942,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z319 71),Z4556,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,Z5200,Z1222,Z1222⟩,⟨Z2131,(R Z5741 u114 114),Z2131,Z2131⟩,⟨Z3325,Z7221,Z3325,Z3325⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4782 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1470 u31 31),Z5317,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u111 Z2334 111),Z6423,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3545,(R Z7517 u82 82),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4871 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z5436,Z1782,Z1782⟩,⟨Z2642,Z6810,Z2642,Z2642⟩,⟨Z3784,Z7819,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4084,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1078,Z5054,Z1078,Z1078⟩,⟨(R u7 Z1981 7),Z5581,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2935 57),Z7011,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4700,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),Z5219,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,Z5781,Z2185,Z2185⟩,⟨Z3378,(R Z7292 u119 119),Z3378,Z3378⟩⟩,⟨⟨Z635,(R (R Z4802 u12 12) u76 76),Z635,Z635⟩,⟨(R u95 Z1580 95),Z5336,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6695,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3596,Z7605,Z3596,Z3596⟩⟩,⟨⟨Z917,(R (R (R Z4890 u12 12) u76 76) u114 114),Z917,Z917⟩,⟨(R u36 Z1824 36),(R Z5467 u114 114),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2676 36),Z6857,(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4202,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5091,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u36 Z2041 36),Z5615,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7064,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4746 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1305,Z5239,Z1305,Z1305⟩,⟨(R u111 Z2233 111),(R Z5854 u114 114),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3428,Z7384,Z3428,Z3428⟩⟩,⟨⟨Z689,(R (R (R Z4820 u12 12) u76 76) u114 114),Z689,Z689⟩,⟨(R u1 Z1663 1),Z5375,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2485 111),Z6740,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3671,Z7641,Z3671,Z3671⟩⟩,⟨⟨Z969,Z4932,Z969,Z969⟩,⟨(R u36 Z1842 36),(R Z5488 u114 114),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2714 u114 114),Z6885,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z975 28),Z4939,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1888,(R Z5495 u114 114),Z1888,Z1888⟩,⟨Z2719,Z6890,Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4248,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5121 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2050,Z5621,Z2050,Z2050⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7077,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4752 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5244,Z1341,Z1341⟩,⟨Z2245,Z5864,Z2245,Z2245⟩,⟨Z3458,Z7416,Z3458,Z3458⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4827 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),Z5385,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,Z6749,Z2495,Z2495⟩,⟨Z3707,Z7668,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3997 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,Z4968,Z1003,Z1003⟩,⟨Z1924,Z5519,Z1924,Z1924⟩,⟨(R u126 Z2818 126),Z6924,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z297,Z4360,Z297,Z297⟩,⟨Z1205,(R Z5180 u114 114),Z1205,Z1205⟩,⟨(R u57 Z2095 57),Z5648,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7162 u119 119),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4770 u12 12) u76 76),Z484,Z484⟩,⟨(R u28 Z1405 28),Z5290,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6269,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3506,(R Z7494 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z800,(R (R Z4859 u12 12) u76 76),Z800,Z800⟩,⟨Z1756,Z5421,Z1756,Z1756⟩,⟨(R Z2581 u54 54),Z6787,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3759,Z7728,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4030 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1053,Z5004,Z1053,Z1053⟩,⟨Z1963,Z5559,Z1963,Z1963⟩,⟨(R (R Z2902 u54 54) u64 64),Z6963,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4612,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1227,Z5205,Z1227,Z1227⟩,⟨(R Z2159 u46 46),Z5754,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3341,Z7266,Z3341,Z3341⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4789 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5322,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z6471,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3566,(R Z7542 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R Z859 u82 82),(R (R (R Z4877 u12 12) u76 76) u114 114),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1808,Z5441,Z1808,Z1808⟩,⟨(R (R Z2661 u119 119) u123 123),Z6816,(R (R Z2661 u119 119) u123 123),(R (R Z2661 u119 119) u123 123)⟩,⟨Z3805,Z7838,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z141,Z4112,Z141,Z141⟩,⟨Z1088,Z5064,Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5601,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),Z7037,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4734 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),Z5226,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z5798,Z2198,Z2198⟩,⟨Z3388,Z7301,Z3388,Z3388⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4807 u12 12) u76 76) u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5345,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z6717 u82 82),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3641,Z7613,Z3641,Z3641⟩⟩,⟨⟨Z943,(R (R Z4896 u12 12) u76 76),Z943,Z943⟩,⟨(R u36 Z1829 36),Z5474,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2681,Z6863,Z2681,Z2681⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3974 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z979 28),Z4947,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1899,Z5501,Z1899,Z1899⟩,⟨(R Z2744 u54 54),Z6896,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z268,Z4262,Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z5142 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2070,Z5629,Z2070,Z2070⟩,⟨(R u57 Z3021 57),(R Z7087 u82 82),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4757 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1350 28),Z5260,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u36 Z2253 36),Z6029,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3473,Z7461,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4831 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z5395,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z6757,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R Z7677 u119 119),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4006 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1018 u82 82) u92 92),(R Z4973 u114 114),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z1937,Z5538,Z1937,Z1937⟩,⟨Z2829,Z6928,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z305 7),Z4516,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1212,Z5190,Z1212,Z1212⟩,⟨(R u121 Z2117 121),Z5723,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3183 62),Z7182,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4775 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5301 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6331,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3521,(R Z7506 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4863 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5425 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2586 u54 54),(R Z6795 u82 82),(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3763,Z7803,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4040 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,Z5031,Z1070,Z1070⟩,⟨Z1971,(R Z5572 u114 114),Z1971,Z1971⟩,⟨Z2920,Z6977,Z2920,Z2920⟩⟩,⟨⟨Z334,Z4640,Z334,Z334⟩,⟨Z1231,Z5211,Z1231,Z1231⟩,⟨Z2164,(R Z5762 u114 114),Z2164,Z2164⟩,⟨Z3355,Z7272,Z3355,Z3355⟩⟩,⟨⟨Z605,(R (R (R Z4793 u12 12) u76 76) u114 114),Z605,Z605⟩,⟨(R u62 Z1510 62),Z5327,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2390 126),Z6614,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3583,(R Z7555 u82 82),Z3583,Z3583⟩⟩,⟨⟨Z879,(R (R Z4881 u12 12) u76 76),Z879,Z879⟩,⟨(R Z1816 u100 100),(R Z5458 u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2667,(R Z6828 u119 119),Z2667,Z2667⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4168 u114 114),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1102 u54 54),Z5068,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2016 71),Z5608,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),(R Z7054 u82 82),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4738 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),Z5230,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2216 111),(R Z5826 u114 114),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3415,Z7326,Z3415,Z3415⟩⟩,⟨⟨Z657,(R (R Z4811 u12 12) u76 76),Z657,Z657⟩,⟨(R u95 (R Z1600 u79 79) 95),Z5349,(R u95 (R Z1600 u79 79) 95),(R u95 (R Z1600 u79 79) 95)⟩,⟨Z2472,Z6723,Z2472,Z2472⟩,⟨Z3651,(R Z7622 u119 119),Z3651,Z3651⟩⟩,⟨⟨Z950,Z4904,Z950,Z950⟩,⟨(R u36 Z1833 36),Z5478,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2685 36),Z6869,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3982 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z983,Z4955,Z983,Z983⟩,⟨Z1905,Z5511,Z1905,Z1905⟩,⟨(R (R Z2769 u119 119) u125 125),Z6901,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨Z288,Z4288,Z288,Z288⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5153,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z2077 u100 100),Z5634,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3034 57),Z7112,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R (R Z4761 u12 12) u76 76),Z440,Z440⟩,⟨(R u95 Z1384 95),Z5273,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2269,Z6043,Z2269,Z2269⟩,⟨Z3493,Z7468,Z3493,Z3493⟩⟩,⟨⟨Z762,(R (R Z4835 u12 12) u76 76),Z762,Z762⟩,⟨Z1712,(R Z5405 u114 114),Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z6762,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3722,Z7707,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4014 u12 12) u76 76),Z35,Z35⟩,⟨(R (R Z1022 u82 82) u92 92),Z4980,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5543,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2850 u63 63),Z6939,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4532 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1219,Z5197,Z1219,Z1219⟩,⟨(R u121 Z2125 121),Z5736,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7209 u82 82),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4779 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1455,Z5313,Z1455,Z1455⟩,⟨(R u111 Z2323 111),(R Z6359 u82 82),(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3528,(R Z7514 u82 82),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4868 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1771 36),Z5433,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2634,(R Z6801 u82 82),Z2634,Z2634⟩,⟨Z3780,Z7813,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,Z5048,Z1075,Z1075⟩,⟨Z1975,Z5577,Z1975,Z1975⟩,⟨(R (R Z2928 u119 119) u128 128),Z6988,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),Z4664,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨Z2177,Z5770,Z2177,Z2177⟩,⟨Z3373,Z7283,Z3373,Z3373⟩⟩,⟨⟨Z621,(R (R Z4797 u12 12) u76 76),Z621,Z621⟩,⟨(R u62 Z1518 62),Z5333,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2396,Z6675,Z2396,Z2396⟩,⟨Z3593,Z7572,Z3593,Z3593⟩⟩,⟨⟨Z885,(R (R Z4886 u12 12) u76 76),Z885,Z885⟩,⟨(R u36 Z1821 36),Z5464,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2671,Z6834,Z2671,Z2671⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4184,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5079,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2032,Z5612,Z2032,Z2032⟩,⟨(R u121 Z2961 121),Z7061,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4743 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1291 28),Z5236,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u111 Z2222 111),Z5835,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3424,Z7377,Z3424,Z3424⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4817 u12 12) u76 76),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u95 Z1640 95),Z5369,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6731,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3658,(R Z7632 u119 119),Z3658,Z3658⟩⟩,⟨⟨Z966,Z4923,Z966,Z966⟩,⟨(R u36 Z1837 36),Z5484,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2701,Z6876,Z2701,Z2701⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3990 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z4961,Z989,Z989⟩,⟨Z1920,(R Z5515 u114 114),Z1920,Z1920⟩,⟨(R u126 Z2806 126),Z6912,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z293,Z4306,Z293,Z293⟩,⟨Z1195,Z5167,Z1195,Z1195⟩,⟨(R Z2082 u100 100),(R Z5639 u114 114),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z3092 u64 64),Z7147,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z472,(R (R Z4765 u12 12) u76 76),Z472,Z472⟩,⟨(R u28 Z1398 28),Z5281,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2289 u100 100),Z6155,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3500,(R Z7478 u119 119),Z3500,Z3500⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4852 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1726 36),Z5413,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2551 121),Z6774,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3738,Z7718,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4022 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R Z4985 u114 114),Z1038,Z1038⟩,⟨Z1954,Z5548,Z1954,Z1954⟩,⟨Z2885,(R Z6953 u82 82),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z321 71),Z4560,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1223,Z5201,Z1223,Z1223⟩,⟨Z2136,Z5744,Z2136,Z2136⟩,⟨Z3326,Z7232,Z3326,Z3326⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4784 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1472,Z5318,Z1472,Z1472⟩,⟨(R u111 Z2336 111),Z6426,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3546,(R Z7518 u82 82),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4872 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,(R Z5437 u114 114),Z1791,Z1791⟩,⟨Z2643,Z6811,Z2643,Z2643⟩,⟨Z3786,Z7823,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4092,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z5057,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z5582,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2936 57),Z7016,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4712,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),Z5220,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2186,Z5783,Z2186,Z2186⟩,⟨Z3382,(R Z7293 u82 82),Z3382,Z3382⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4803 u12 12) u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u95 Z1581 95),Z5341,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z6713,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3613,Z7606,Z3613,Z3613⟩⟩,⟨⟨Z926,(R (R (R Z4891 u12 12) u76 76) u114 114),Z926,Z926⟩,⟨(R u36 Z1825 36),Z5468,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2677,Z6858,Z2677,Z2677⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4212,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5094,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u36 Z2042 36),Z5617,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7068 u82 82),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4747 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,Z5240,Z1313,Z1313⟩,⟨(R Z2239 u123 123),(R Z5855 u114 114),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3441,Z7386,Z3441,Z3441⟩⟩,⟨⟨Z691,(R (R Z4821 u12 12) u76 76),Z691,Z691⟩,⟨(R u1 Z1666 1),(R Z5376 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2487 111),Z6741,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3672,Z7660,Z3672,Z3672⟩⟩,⟨⟨Z970,Z4933,Z970,Z970⟩,⟨(R u36 Z1844 36),Z5489,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6886,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,Z4941,Z976,Z976⟩,⟨Z1894,(R Z5496 u114 114),Z1894,Z1894⟩,⟨Z2735,Z6893,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4254,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5138,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2058,Z5623,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7078,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4753 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1343 28),Z5245,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u36 Z2247 36),Z5866,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3469,Z7417,Z3469,Z3469⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4828 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),Z5388,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,(R Z6750 u82 82),Z2498,Z2498⟩,⟨Z3708,Z7673,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3998 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1006,Z4969,Z1006,Z1006⟩,⟨Z1925,Z5532,Z1925,Z1925⟩,⟨(R Z2821 u114 114),Z6925,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z298,Z4392,Z298,Z298⟩,⟨Z1207,(R Z5181 u114 114),Z1207,Z1207⟩,⟨(R u57 Z2100 57),Z5650,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7165,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z485,(R (R Z4771 u12 12) u76 76),Z485,Z485⟩,⟨(R u28 Z1407 28),Z5296,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6270,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3515,(R Z7495 u82 82),Z3515,Z3515⟩⟩,⟨⟨Z804,(R (R Z4860 u12 12) u76 76),Z804,Z804⟩,⟨(R (R Z1759 u100 100) u114 114),Z5422,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2582 u54 54),Z6788,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3760,Z7798,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4031 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,Z5019,Z1056,Z1056⟩,⟨Z1965,(R Z5560 u114 114),Z1965,Z1965⟩,⟨(R (R Z2904 u54 54) u64 64),Z6965,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4624,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,Z5206,Z1228,Z1228⟩,⟨(R Z2161 u46 46),(R Z5755 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3351,Z7267,Z3351,Z3351⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4790 u12 12) u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u62 Z1504 62),Z5323,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2384 126),Z6510,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3568,(R Z7546 u82 82),Z3568,Z3568⟩⟩,⟨⟨Z871,(R (R Z4878 u12 12) u76 76),Z871,Z871⟩,⟨(R Z1813 u100 100),Z5454,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2664 u119 119) u123 123),Z6818,(R (R Z2664 u119 119) u123 123),(R (R Z2664 u119 119) u123 123)⟩,⟨Z3806,Z7844,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4116,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1098 u54 54),Z5065,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u71 Z2007 71),(R Z5602 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2942 57),Z7046,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4735 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z5227,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u47 47),Z5800,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3390,Z7302,Z3390,Z3390⟩⟩,⟨⟨Z652,(R (R Z4808 u12 12) u76 76),Z652,Z652⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5346 u114 114),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6718,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3644,Z7618,Z3644,Z3644⟩⟩,⟨⟨Z945,(R (R Z4898 u12 12) u76 76),Z945,Z945⟩,⟨(R u36 Z1830 36),(R Z5475 u114 114),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2682 36),Z6864,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3976 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z980,Z4948,Z980,Z980⟩,⟨Z1900,Z5504,Z1900,Z1900⟩,⟨Z2764,Z6897,Z2764,Z2764⟩⟩,⟨⟨Z269,Z4264,Z269,Z269⟩,⟨(R u71 Z1161 71),Z5145,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,Z5630,Z2071,Z2071⟩,⟨(R u57 Z3022 57),(R Z7089 u82 82),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4758 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1351 28),Z5266,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2254,Z6030,Z2254,Z2254⟩,⟨Z3488,Z7462,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z5399,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z6758,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3715,Z7683,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4008 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1019 u82 82),Z4975,(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5539,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2847 u63 63),(R Z6932 u82 82),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4520,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1213,Z5193,Z1213,Z1213⟩,⟨(R u121 Z2119 121),Z5725,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z7195,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4776 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1416 28),Z5303,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6335,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3522,(R Z7507 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z4864 u12 12) u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1763 u114 114),Z5427,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2613,(R Z6798 u82 82),Z2613,Z2613⟩,⟨Z3775,Z7804,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4042 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R Z5042 u114 114),Z1072,Z1072⟩,⟨Z1972,(R Z5573 u114 114),Z1972,Z1972⟩,⟨Z2923,Z6978,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z335 7),Z4644,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1232,Z5212,Z1232,Z1232⟩,⟨Z2166,Z5764,Z2166,Z2166⟩,⟨Z3357,Z7273,Z3357,Z3357⟩⟩,⟨⟨Z609,(R (R Z4794 u12 12) u76 76),Z609,Z609⟩,⟨(R u62 Z1513 62),Z5329,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2391 126),Z6623,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3585,(R (R Z7556 u82 82) u119 119),Z3585,Z3585⟩⟩,⟨⟨Z882,(R (R (R Z4883 u12 12) u76 76) u114 114),Z882,Z882⟩,⟨Z1817,Z5459,Z1817,Z1817⟩,⟨Z2668,Z6831,Z2668,Z2668⟩,Z3824⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4172,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1105,Z5074,Z1105,Z1105⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5609,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z2948 57),Z7055,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4740 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1282,Z5231,Z1282,Z1282⟩,⟨Z2217,Z5828,Z2217,Z2217⟩,⟨Z3417,Z7337,Z3417,Z3417⟩⟩,⟨⟨Z663,(R (R Z4813 u12 12) u76 76),Z663,Z663⟩,⟨Z1606,Z5350,Z1606,Z1606⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6724,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3653,Z7623,Z3653,Z3653⟩⟩,⟨⟨Z952,Z4905,Z952,Z952⟩,⟨(R u36 Z1834 36),Z5479,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2686 36),Z6872,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3984 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z984 28),Z4956,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1909,Z5512,Z1909,Z1909⟩,⟨(R Z2770 u125 125),Z6902,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z289,(R Z4290 u114 114),Z289,Z289⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5157,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R Z2078 u100 100),Z5635,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3071,Z7122,Z3071,Z3071⟩⟩,⟨⟨Z459,(R (R (R Z4762 u12 12) u76 76) u114 114),Z459,Z459⟩,⟨(R (R Z1391 u92 92) u123 123),Z5275,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2271,Z6077,Z2271,Z2271⟩,⟨Z3495,Z7469,Z3495,Z3495⟩⟩,⟨⟨Z773,(R (R Z4836 u12 12) u76 76),Z773,Z773⟩,⟨Z1720,Z5408,Z1720,Z1720⟩,⟨(R u121 Z2547 121),Z6764,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3733,Z7708,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4016 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z4981,Z1023,Z1023⟩,⟨Z1951,Z5544,Z1951,Z1951⟩,⟨(R Z2851 u63 63),Z6940,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z317 7),Z4544,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1220,Z5198,Z1220,Z1220⟩,⟨(R u121 Z2126 121),(R Z5738 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z7210 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4780 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1464,Z5314,Z1464,Z1464⟩,⟨Z2330,(R Z6378 u82 82),Z2330,Z2330⟩,⟨Z3531,(R Z7515 u82 82),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4869 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1773 36),Z5434,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2635,(R Z6804 u82 82),Z2635,Z2635⟩,⟨Z3782,(R Z7814 u119 119),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4060,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5049,Z1076,Z1076⟩,⟨Z1976,Z5578,Z1976,Z1976⟩,⟨(R (R Z2929 u119 119) u128 128),Z6990,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4680 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5216 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,Z5772,Z2180,Z2180⟩,⟨Z3375,Z7285,Z3375,Z3375⟩⟩,⟨⟨Z631,(R (R Z4799 u12 12) u76 76),Z631,Z631⟩,⟨(R u62 Z1519 62),(R Z5334 u114 114),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u111 Z2428 111),Z6683,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3594,Z7582,Z3594,Z3594⟩⟩,⟨⟨Z887,(R (R Z4887 u12 12) u76 76),Z887,Z887⟩,⟨(R u36 Z1822 36),Z5465,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2672 36),Z6835,(R u36 Z2672 36),(R u36 Z2672 36)⟩,Z3828⟩⟩,⟨⟨⟨Z194,Z4190,Z194,Z194⟩,⟨(R (R Z1124 u82 82) u94 94),Z5080,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u36 Z2036 36),Z5613,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z2962 121),Z7062,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z386,(R (R Z4744 u12 12) u76 76),Z386,Z386⟩,⟨(R u28 Z1300 28),Z5237,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2224,Z5848,Z2224,Z2224⟩,⟨Z3425,Z7381,Z3425,Z3425⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4818 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5371,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u111 Z2481 111),Z6732,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3663,Z7637,Z3663,Z3663⟩⟩,⟨⟨Z967,Z4924,Z967,Z967⟩,⟨(R u36 Z1838 36),Z5485,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2710,Z6879,Z2710,Z2710⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3992 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z990 28),Z4962,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1921,Z5516,Z1921,Z1921⟩,⟨(R u126 Z2807 126),(R Z6918 u82 82),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z294,Z4330,Z294,Z294⟩,⟨Z1197,Z5168,Z1197,Z1197⟩,⟨Z2083,(R Z5640 u114 114),Z2083,Z2083⟩,⟨(R (R Z3118 u123 123) u128 128),Z7152,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨Z473,(R (R Z4766 u12 12) u76 76),Z473,Z473⟩,⟨(R u28 Z1399 28),Z5282,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6207,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3501,Z7479,Z3501,Z3501⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z4853 u12 12) u76 76) u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,Z5415,Z1729,Z1729⟩,⟨(R Z2556 u114 114),Z6780,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3739,Z7719,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4024 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z4987,Z1044,Z1044⟩,⟨Z1956,Z5549,Z1956,Z1956⟩,⟨Z2888,(R Z6954 u82 82),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z322 71),Z4564,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,(R Z5202 u114 114),Z1224,Z1224⟩,⟨Z2138,Z5745,Z2138,Z2138⟩,⟨Z3331,Z7242,Z3331,Z3331⟩⟩,⟨⟨Z519,(R (R Z4785 u12 12) u76 76),Z519,Z519⟩,⟨(R u95 Z1484 95),Z5319,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R Z2346 u125 125),Z6429,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3547,(R Z7520 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4873 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1802,Z5438,Z1802,Z1802⟩,⟨Z2649,Z6812,Z2649,Z2649⟩,⟨Z3789,Z7825,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4096,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1081,Z5060,Z1081,Z1081⟩,⟨(R u7 Z1987 7),Z5584,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),Z7017,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4716,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1268 121),Z5222,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,Z5784,Z2187,Z2187⟩,⟨Z3384,Z7294,Z3384,Z3384⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4804 u12 12) u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5342,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6714,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3615,Z7607,Z3615,Z3615⟩⟩,⟨⟨Z938,(R (R (R Z4892 u12 12) u76 76) u114 114),Z938,Z938⟩,⟨(R u36 Z1826 36),Z5469,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u36 Z2678 36),Z6859,(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4216,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,(R Z5096 u114 114),Z1129,Z1129⟩,⟨Z2044,Z5618,Z2044,Z2044⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7074,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4748 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R Z5241 u114 114),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2242,(R Z5857 u114 114),Z2242,Z2242⟩,⟨Z3446,(R Z7387 u119 119),Z3446,Z3446⟩⟩,⟨⟨Z693,(R (R Z4822 u12 12) u76 76),Z693,Z693⟩,⟨(R u1 Z1672 1),Z5378,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u111 Z2489 111),Z6742,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3674,Z7661,Z3674,Z3674⟩⟩,⟨⟨Z971,Z4935,Z971,Z971⟩,⟨Z1871,Z5490,Z1871,Z1871⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z6887 u82 82),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z977,Z4942,Z977,Z977⟩,⟨Z1897,(R Z5497 u114 114),Z1897,Z1897⟩,⟨(R Z2740 u54 54),Z6894,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z247,Z4258,Z247,Z247⟩,⟨(R u7 Z1145 7),Z5140,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2059,(R Z5626 u114 114),Z2059,Z2059⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7083 u82 82),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4754 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1344 28),Z5258,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2248,Z5869,Z2248,Z2248⟩,⟨Z3471,Z7428,Z3471,Z3471⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4829 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5391 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u128 128),Z6752,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3710,Z7674,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3999 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1015,Z4971,Z1015,Z1015⟩,⟨Z1928,Z5534,Z1928,Z1928⟩,⟨Z2826,Z6926,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z302 7),Z4406,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1209,Z5185,Z1209,Z1209⟩,⟨(R u121 Z2112 121),Z5708,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7168,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z486,(R (R Z4773 u12 12) u76 76),Z486,Z486⟩,⟨(R u28 Z1409 28),(R Z5298 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2295,Z6271,Z2295,Z2295⟩,⟨Z3517,(R Z7496 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4861 u12 12) u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1760 u100 100),Z5423,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2584,(R Z6793 u82 82),Z2584,Z2584⟩,⟨Z3761,Z7799,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4036 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,Z5021,Z1058,Z1058⟩,⟨Z1966,Z5562,Z1966,Z1966⟩,⟨Z2916,Z6974,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z332 71),(R Z4628 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1229,Z5208,Z1229,Z1229⟩,⟨(R Z2162 u46 46),Z5757,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3352,Z7268,Z3352,Z3352⟩⟩,⟨⟨Z599,(R (R Z4791 u12 12) u76 76),Z599,Z599⟩,⟨(R u62 Z1507 62),Z5324,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2386 126),Z6606,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3570,(R Z7547 u82 82),Z3570,Z3570⟩⟩,⟨⟨Z875,(R (R Z4879 u12 12) u76 76),Z875,Z875⟩,⟨(R Z1814 u100 100),Z5456,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2665 u119 119) u123 123),Z6823,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,⟨Z3818,(R Z7851 u119 119),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z179,Z4128,Z179,Z179⟩,⟨(R Z1100 u54 54),Z5066,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2010 71),Z5604,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2943 57),Z7047,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4736 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),Z5228,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u47 47),Z5812,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3412,Z7303,Z3412,Z3412⟩⟩,⟨⟨Z653,(R (R Z4809 u12 12) u76 76),Z653,Z653⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5347,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z6719,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3645,Z7619,Z3645,Z3645⟩⟩,⟨⟨Z947,(R (R Z4899 u12 12) u76 76),Z947,Z947⟩,⟨(R u36 Z1831 36),Z5476,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2683 36),Z6865,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3978 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z981 28),Z4952,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1902,Z5506,Z1902,Z1902⟩,⟨(R (R Z2766 u119 119) u125 125),Z6899,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨Z285,Z4274,Z285,Z285⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5149,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2072,(R Z5632 u114 114),Z2072,Z2072⟩,⟨(R u57 Z3032 57),Z7101,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4759 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1378 95),Z5268,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u36 Z2256 36),Z6031,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3489,Z7463,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4833 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5401,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z6759,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3716,Z7705,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4010 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4976,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5540,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2848,Z6933,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z308 7),Z4524,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1215,Z5194,Z1215,Z1215⟩,⟨(R u121 Z2121 121),Z5730,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3204 126),Z7196,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4777 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5305,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6341,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3524,(R Z7508 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4865 u12 12) u76 76),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5428,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2620,(R Z6799 u82 82),Z2620,Z2620⟩,⟨Z3776,Z7808,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4044 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1073,(R Z5044 u114 114),Z1073,Z1073⟩,⟨Z1973,(R Z5574 u114 114),Z1973,Z1973⟩,⟨(R (R Z2925 u119 119) u128 128),Z6980,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4652 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1233,Z5213,Z1233,Z1233⟩,⟨Z2173,Z5766,Z2173,Z2173⟩,⟨Z3359,Z7278,Z3359,Z3359⟩⟩,⟨⟨Z611,(R (R Z4795 u12 12) u76 76),Z611,Z611⟩,⟨(R u62 Z1515 62),Z5330,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2393 126),Z6635,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3589,(R Z7559 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z883,(R (R Z4884 u12 12) u76 76),Z883,Z883⟩,⟨(R u36 Z1819 36),Z5461,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2669 36),Z6832,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3825⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4176,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1106,Z5075,Z1106,Z1106⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5610,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2951 121),Z7056,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4741 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1288,Z5232,Z1288,Z1288⟩,⟨Z2219,Z5830,Z2219,Z2219⟩,⟨Z3418,Z7347,Z3418,Z3418⟩⟩,⟨⟨Z664,(R (R Z4815 u12 12) u76 76),Z664,Z664⟩,⟨(R u28 Z1623 28),Z5365,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6725,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3654,Z7625,Z3654,Z3654⟩⟩,⟨⟨Z958,Z4921,Z958,Z958⟩,⟨(R u36 Z1835 36),Z5481,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2697,(R Z6873 u119 119),Z2697,Z2697⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3986 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z985 28),Z4958,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1914,Z5513,Z1914,Z1914⟩,⟨(R (R Z2771 u119 119) u125 125),Z6909,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z291,(R Z4292 u114 114),Z291,Z291⟩,⟨Z1182,(R Z5159 u114 114),Z1182,Z1182⟩,⟨(R Z2079 u100 100),Z5636,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u28 Z3081 28),Z7145,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4763 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1395 28),Z5277,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2274,Z6111,Z2274,Z2274⟩,⟨Z3496,Z7474,Z3496,Z3496⟩⟩,⟨⟨Z774,(R (R Z4849 u12 12) u76 76),Z774,Z774⟩,⟨(R u36 Z1723 36),Z5410,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2548 121),Z6767,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3735,Z7712,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4018 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z4982,Z1025,Z1025⟩,⟨Z1952,(R Z5545 u114 114),Z1952,Z1952⟩,⟨Z2878,Z6941,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),Z4548,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1221,Z5199,Z1221,Z1221⟩,⟨(R u121 Z2128 121),(R Z5740 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,(R (R Z7214 u82 82) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4781 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1469 u31 31),Z5316,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u111 Z2332 111),(R Z6386 u82 82),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3534,(R Z7516 u82 82),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4870 u12 12) u76 76) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1777,Z5435,Z1777,Z1777⟩,⟨Z2637,Z6807,Z2637,Z2637⟩,⟨Z3783,Z7818,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4080,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5052,Z1077,Z1077⟩,⟨Z1977,Z5579,Z1977,Z1977⟩,⟨(R Z2930 u128 128),Z7010,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4688 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),Z5218,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2183,(R Z5777 u114 114),Z2183,Z2183⟩,⟨Z3376,Z7288,Z3376,Z3376⟩⟩,⟨⟨Z632,(R (R Z4800 u12 12) u76 76),Z632,Z632⟩,⟨(R u62 Z1520 62),Z5335,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u111 Z2429 111),Z6694,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3595,Z7584,Z3595,Z3595⟩⟩,⟨⟨Z888,(R (R (R Z4889 u12 12) u76 76) u114 114),Z888,Z888⟩,⟨(R u36 Z1823 36),Z5466,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u36 Z2674 36),Z6856,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4194,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),Z5083,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2038,Z5614,Z2038,Z2038⟩,⟨(R u121 Z2963 121),Z7063,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,(R (R (R Z4745 u12 12) u76 76) u114 114),Z387,Z387⟩,⟨(R u28 Z1302 28),Z5238,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u111 Z2226 111),Z5850,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3427,Z7383,Z3427,Z3427⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4819 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1659,Z5374,Z1659,Z1659⟩,⟨(R u111 Z2482 111),Z6733,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3668,Z7639,Z3668,Z3668⟩⟩,⟨⟨Z968,(R Z4931 u114 114),Z968,Z968⟩,⟨(R u36 Z1839 36),Z5486,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6884,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3994 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z993,Z4964,Z993,Z993⟩,⟨Z1922,Z5517,Z1922,Z1922⟩,⟨(R u126 Z2812 126),Z6919,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z295,Z4334,Z295,Z295⟩,⟨Z1200,Z5175,Z1200,Z1200⟩,⟨(R u57 Z2086 57),(R Z5641 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3119 u92 92) u123 123) u128 128),Z7153,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩⟩,⟨⟨Z476,(R (R Z4768 u12 12) u76 76),Z476,Z476⟩,⟨(R u28 Z1401 28),Z5283,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2291 u76 76),Z6213,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3503,Z7484,Z3503,Z3503⟩⟩,⟨⟨Z798,(R (R Z4856 u12 12) u76 76),Z798,Z798⟩,⟨Z1737,Z5418,Z1737,Z1737⟩,⟨Z2570,Z6785,Z2570,Z2570⟩,⟨Z3756,(R Z7722 u119 119),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4026 u12 12) u76 76) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,Z4988,Z1046,Z1046⟩,⟨Z1960,Z5552,Z1960,Z1960⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6955 u82 82),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4576,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1225,Z5203,Z1225,Z1225⟩,⟨Z2145,Z5748,Z2145,Z2145⟩,⟨Z3335,Z7243,Z3335,Z3335⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4786 u12 12) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u95 Z1485 95),Z5320,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2377 126),Z6469,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3550,(R Z7539 u82 82),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4874 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,Z5439,Z1803,Z1803⟩,⟨Z2655,Z6813,Z2655,Z2655⟩,⟨Z3801,(R Z7826 u119 119),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4100 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z5062,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5598,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z7022,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4724,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),Z5224,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2188,Z5786,Z2188,Z2188⟩,⟨Z3385,Z7299,Z3385,Z3385⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4805 u12 12) u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u95 Z1584 95),Z5343,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u111 Z2438 111),Z6715,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3619,Z7608,Z3619,Z3619⟩⟩,⟨⟨Z940,(R (R Z4894 u12 12) u76 76),Z940,Z940⟩,⟨(R u36 Z1827 36),Z5471,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2679,Z6861,Z2679,Z2679⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4218,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z5102,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2046,(R Z5619 u114 114),Z2046,Z2046⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7075,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4749 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5242,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2243,(R Z5858 u114 114),Z2243,Z2243⟩,⟨Z3451,Z7390,Z3451,Z3451⟩⟩,⟨⟨Z696,(R (R Z4823 u12 12) u76 76),Z696,Z696⟩,⟨(R u65 Z1689 65),Z5380,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,Z6743,Z2491,Z2491⟩,⟨Z3675,Z7662,Z3675,Z3675⟩⟩,⟨⟨(R u28 Z972 28),Z4937,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1879,Z5492,Z1879,Z1879⟩,⟨(R Z2717 u100 100),Z6888,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34005 ok34005)
