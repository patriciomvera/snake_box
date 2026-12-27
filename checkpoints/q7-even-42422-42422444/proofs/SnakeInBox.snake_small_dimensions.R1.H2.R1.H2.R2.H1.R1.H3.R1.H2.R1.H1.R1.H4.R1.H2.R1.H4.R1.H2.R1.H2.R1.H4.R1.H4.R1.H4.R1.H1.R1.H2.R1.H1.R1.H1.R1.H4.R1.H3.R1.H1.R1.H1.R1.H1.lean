import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s33738 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440973) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 8633913981795782049820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 963886874261880904) (lf 5436465223) (lf 5436465223)) (lf 9076870068535266164902)) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 7896125292435443646508) (lf 12282405043) (lf 12282405043)) (node (lf 972894631594852500) (lf 9150666053121420951658) (lf 972894631594852500) (lf 972894631594852500)) (lf 1648378493627318350)) (node (node (lf 117110136283269) (lf 1053944576715079738) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816283967642) (lf 8486511179185817124916) (lf 102816283967642) (lf 102816283967642)) (node (lf 136903762026649) (lf 7674737324360576057356) (lf 136903762026649) (lf 136903762026649)) (lf 16712130775)) (node (node (lf 981886983751221386) (lf 8633850929201975492632) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 40136939708425) (lf 8265096210403906191418) (lf 40136939708425) (lf 40136939708425)) (lf 123710025212113) (lf 3375389))) (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 8486457122796149047324) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966972615) (lf 1053965465221333064) (lf 14966972615) (lf 14966972615)) (lf 16712016103)) (node (node (lf 1433739) (lf 10201653272) (lf 1433739) (lf 1433739)) (node (lf 93091568025196665124454420) (lf 9150620983040286703660) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 118755510911012) (lf 119311441748119) (lf 119311441748119)) (lf 62129856913457)) (node (node (lf 100615582834835) (lf 15033524320) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292335) (lf 119858981978166) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 7453232285785140805654) (lf 122610245066955) (lf 122610245066955)) (lf 1007707)) (node (node (lf 990878240020267148) (lf 10201137176) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745161) (lf 13690830920) (lf 57730333745161) (lf 57730333745161)) (lf 1892579) (lf 3260711))) (node (node (node (lf 4630814725) (lf 3359079) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350157) (lf 9150395803058917769260) (lf 33538393350157) (lf 33538393350157)) (node (lf 123159329751244) (lf 8855473095452583051340) (lf 123159329751244) (lf 123159329751244)) (lf 131407411765419)) (node (node (lf 1812127763) (lf 11543830572) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 119858847760436) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 7674566185375712411656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1085498367919587536)) (node (node (lf 2214797333) (lf 123151745351687) (lf 2214797333) (lf 2214797333)) (node (lf 8338874188302428700867) (lf 7896161326730020814902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832803997) (lf 7969759139746015428640) (lf 14832803997) (lf 14832803997)) (lf 3187075)) (node (node (lf 10625473221738958618640) (lf 1116976278525247512) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8043708269824413548682) (lf 117661971955796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15839543492) (lf 3309881))) (node (node (node (lf 9739988966106397196292) (lf 3342703) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450033) (lf 11543314476) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8486484176279750525014) (lf 14698569923) (lf 14698569923)) (lf 15906726093)) (node (node (lf 46732801187861) (lf 1116991672695062580) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638710399003) (lf 8265060178308352278580) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287332377) (lf 7305577262904345001996) (lf 53332287332377) (lf 53332287332377)) (lf 1859795)) (node (node (lf 972861642219094152) (lf 1117012563684425818) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 98530627489893313900199942) (lf 12482838586) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101321423) (lf 7674737355146901635140) (lf 15101321423) (lf 15101321423)) (lf 3211535)) (node (node (lf 12013887651) (lf 9150620972045170425880) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323595) (lf 131956025983066) (lf 130306155323595) (lf 130306155323595)) (lf 131407277777095) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3211601) (lf 155659) (lf 155659)) (node (lf 15637815433) (lf 116558702215196) (lf 15637815433) (lf 15637815433)) (node (lf 6375989323) (lf 1053958868151468104) (lf 6375989323) (lf 6375989323)) (lf 62129454243913)) (node (node (lf 112711552835717) (lf 3219847) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856883) (lf 9150503889449974857772) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 666609718919331852) (lf 52232775721031) (lf 52232775721031)) (lf 132507192058031)) (node (node (lf 7822230218758660702340) (lf 589835) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094124061) (lf 8855473082258443518004) (lf 4094124061) (lf 4094124061)) (node (lf 9150593986187843240088) (lf 7231817312605183361044) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 2023607)) (node (node (lf 33537319477275) (lf 8486313005409049673752) (lf 33537319477275) (lf 33537319477275)) (node (lf 57730333745223) (lf 8265105217603160948794) (lf 57730333745223) (lf 57730333745223)) (lf 123710025113761) (lf 3490077))) (node (node (node (lf 1335435) (lf 3473755) (lf 1335435) (lf 1335435)) (node (lf 129205167022243) (lf 8486484144393913319452) (lf 129205167022243) (lf 129205167022243)) (node (lf 1712209) (lf 1080992560946430024) (lf 1712209) (lf 1712209)) (lf 1925227)) (node (node (lf 1695919) (lf 963853892201398296) (lf 1695919) (lf 1695919)) (node (lf 1482900) (lf 100067638165556) (lf 1482900) (lf 1482900)) (node (lf 119311441649815) (lf 936856482887630916) (lf 119311441649815) (lf 119311441649815)) (lf 13577312605488510992464)) (node (node (lf 819738705199775878) (lf 15704580202) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 5033730115) (lf 131953610063926) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867162) (lf 6272613645666841002010) (lf 999920078253867162) (lf 999920078253867162)) (lf 1711434936395595836)) (node (node (lf 4228128799) (lf 119856968712216) (lf 4228128799) (lf 4228128799)) (node (lf 58829979623499) (lf 15033172040) (lf 58829979623499) (lf 58829979623499)) (lf 15772475619) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3228009) (lf 10000375941) (lf 10000375941)) (node (lf 129753983303820) (lf 7822239236948668891180) (lf 129753983303820) (lf 129753983303820)) (node (lf 131956429430988) (lf 9150666036628746534988) (lf 131956429430988) (lf 131956429430988)) (lf 1071986469458493610)) (node (node (lf 12013707411) (lf 1053936880133685292) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 131953475846196) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287348821) (lf 7969930263337716285448) (lf 53332287348821) (lf 53332287348821)) (lf 974965)) (node (node (lf 88520954929301) (lf 136348770959432) (lf 88520954929301) (lf 88520954929301)) (node (lf 11953832472922519257092) (lf 8043744286519220420662) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332690034719) (lf 972891874627551268) (lf 53332690034719) (lf 53332690034719)) (lf 3350935)) (node (node (lf 10805805208) (lf 8265096191712208519192) (lf 10805805208) (lf 10805805208)) (node (lf 8634058124478159274122) (lf 128657088397396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 61029942616135) (lf 3473723))) (node (node (node (lf 9740205143287027277830) (lf 3457393) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1369155862660481040) (lf 119858310889516) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12544308436063486623764) (lf 9150639020528540401750) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16175177901)) (node (node (lf 117108257235091) (lf 12214255627) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576050203) (lf 8265096207105371308084) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 8191020978444014092300) (lf 66526963769417) (lf 66526963769417)) (lf 991349)) (node (node (lf 50031738724379) (lf 1117021359777448042) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768159698950) (lf 119859250413626) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14967038159) (lf 7969930297422576746566) (lf 14967038159) (lf 14967038159)) (lf 3326223)) (node (node (lf 1315079680977813508) (lf 94568469331996) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 130306155323589) (lf 131956428636256) (lf 130306155323589) (lf 130306155323589)) (lf 128108608413863) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 127555161342088) (lf 126454307012636) (lf 127555161342088) (lf 127555161342088)) (node (lf 7449862223) (lf 1008923970718318664) (lf 7449862223) (lf 7449862223)) (lf 1621357445551800392)) (node (node (lf 918828891447050372) (lf 3441021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824083) (lf 9150539918246993887276) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 936825696562053132) (lf 47834326425623) (lf 47834326425623)) (lf 131407411994799)) (node (node (lf 30238650343447) (lf 14228185172) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 9150666023434607001652) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 7231844334202947633172) (lf 1794139) (lf 1794139)) (lf 2039929)) (node (node (lf 10478020865789331144716) (lf 100065759117336) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729796874309) (lf 8634058113476532584506) (lf 57729796874309) (lf 57729796874309)) (lf 123709622460577) (lf 3277089))) (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 8633913990596238000266) (lf 8855473069064303984668) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192781) (lf 8855392030659290234956) (lf 62128917192781) (lf 62128917192781)) (lf 109412288176133265261609034)) (node (node (lf 2214731785) (lf 1116976279532273688) (lf 2214731785) (lf 2214731785)) (node (lf 4228309015) (lf 9150404814656219037748) (lf 4228309015) (lf 4228309015)) (node (lf 118211661586583) (lf 972888578441543754) (lf 118211661586583) (lf 118211661586583)) (lf 13577312604388730732592)) (node (node (lf 963870385950048390) (lf 16107266160) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13624713411) (lf 1008906378532159542) (lf 13624713411) (lf 13624713411)) (node (lf 15101305051) (lf 7969741122048971030554) (lf 15101305051) (lf 15101305051)) (lf 16577847487)) (node (node (lf 6375596059) (lf 131951596797976) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 16643981384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15772442787) (lf 3244337))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (node (lf 12819243183) (lf 8633895976193365557292) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 8634040113371674230868) (lf 6107619411) (lf 6107619411)) (lf 7584194667)) (node (node (lf 14161207443) (lf 12080701492) (lf 14161207443) (lf 14161207443)) (node (lf 3691421721) (lf 963869282075738164) (lf 3691421721) (lf 3691421721)) (node (lf 53332287348809) (lf 5682263784414951669772) (lf 53332287348809) (lf 53332287348809)) (lf 974931)) (node (node (lf 119307817394327) (lf 1117004867103031372) (lf 119307817394327) (lf 119307817394327)) (node (lf 14295867589) (lf 8265123229802647207990) (lf 14295867589) (lf 14295867589)) (node (lf 12913153249393756454942) (lf 8560199068592405823526) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211529)) (node (node (lf 15033704600) (lf 8265105198911463276568) (lf 15033704600) (lf 15033704600)) (node (lf 44535388921869) (lf 123159664394326) (lf 44535388921869) (lf 44535388921869)) (lf 56631493189671) (lf 3244351))) (node (node (node (lf 106507) (lf 3391859) (lf 106507) (lf 106507)) (node (lf 132503030849709) (lf 131952938975276) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530389) (lf 9150639022727563657306) (lf 119311307530389) (lf 119311307530389)) (lf 1957999)) (node (node (lf 99516339658901) (lf 954863185889493046) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178115550791936065562) (lf 9150539922645040398388) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123709622509781) (lf 7010456379322219577356) (lf 123709622509781) (lf 123709622509781)) (lf 8121147495)) (node (node (lf 85232590957989897410068490) (lf 85772107743256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 963883583311200390) (lf 131953878499386) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 53332690018337) (lf 7969930299621600002122) (lf 53332690018337) (lf 53332690018337)) (lf 3277079)) (node (node (lf 1324114369164140550) (lf 98966515908636) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8707854109071898132676) (lf 136354877866086) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 135805726941383) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 10994520700901422022666) (lf 1035913683047874588) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16040730831) (lf 1008926169741606984) (lf 16040730831) (lf 16040730831)) (lf 16175145191)) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 3557187605) (lf 8634085127377715462188) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215151174) (lf 909809595953266710) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16040911023)) (node (node (lf 84023517438318590189256710) (lf 14630838362) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 174826577117214) (lf 12214403126) (lf 174826577117214) (lf 174826577117214)) (node (lf 12765696388194831515674) (lf 7969930269934786052116) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 16712122584)) (node (node (lf 88521223348365) (lf 8264961083723387158552) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729259970569) (lf 9150620990736868098106) (lf 57729259970569) (lf 57729259970569)) (lf 1013431976446263456) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350187) (lf 7527082324569524437036) (lf 33538393350187) (lf 33538393350187)) (node (lf 101553901350691461298487312) (lf 8855419052257054507084) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 131407546245323)) (node (node (lf 5436088337) (lf 1080949681804935196) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 12080185396) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 1044953869060997208) (lf 135804116066455) (lf 135804116066455)) (lf 132507191877809)) (node (node (lf 48930482233367) (lf 16644137080) (lf 48930482233367) (lf 48930482233367)) (node (lf 14161600707) (lf 8265060179407863906358) (lf 14161600707) (lf 14161600707)) (node (lf 15101305045) (lf 7969849208440028119066) (lf 15101305045) (lf 15101305045)) (lf 16510730430)) (node (node (lf 1318945) (lf 963853888912949272) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 126457528238156) (lf 129206375243971) (lf 129206375243971)) (lf 15906709701) (lf 3522869))) (node (node (node (lf 1237127) (lf 3244399) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 837764093523214380) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 8855473099850629562452) (lf 14295916691) (lf 14295916691)) (lf 7584194605)) (node (node (lf 1220629) (lf 981883684142137396) (lf 1220629) (lf 1220629)) (node (lf 171527438237720) (lf 1080962874132201524) (lf 171527438237720) (lf 171527438237720)) (node (lf 48934106505241) (lf 6272559594774731063308) (lf 48934106505241) (lf 48934106505241)) (lf 111830139851395718072385586)) (node (node (lf 119307280490633) (lf 1117009265149542484) (lf 119307280490633) (lf 119307280490633)) (node (lf 954875284410613892) (lf 9150593966940080570422) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025195727) (lf 7674755355251759988778) (lf 123710025195727) (lf 123710025195727)) (lf 3326217)) (node (node (lf 2886000675) (lf 8634085116382599184408) (lf 2886000675) (lf 2886000675)) (node (lf 12249124497688531386380) (lf 136353804124246) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 108203214782563847118798886) (lf 3547567))) (node (node (node (lf 1155211) (lf 3252619) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 1053936877918814252) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 9150666047623862812768) (lf 119311307415701) (lf 119311307415701)) (lf 1648379043718709350)) (node (node (lf 117110136316053) (lf 1116992772206690358) (lf 117110136316053) (lf 117110136316053)) (node (lf 102816351084699) (lf 8265123228703135580212) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622509721) (lf 6272613637970259607564) (lf 123709622509721) (lf 123709622509721)) (lf 7986798647)) (node (node (lf 120409073868947) (lf 6641602569237720039448) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486466157489704943750) (lf 7896125300132025040954) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1585320401457315872) (lf 8781695125257353756746) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195163)) (node (node (lf 12282355879) (lf 100066027552796) (lf 12282355879) (lf 12282355879)) (node (lf 8707854107422429315212) (lf 981896874993221704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9076870068535266394310) (lf 3293515))))) (node (node (node (node (node (lf 155653) (lf 3457357) (lf 155653) (lf 155653)) (node (lf 11879637129) (lf 9150422815860589019164) (lf 11879637129) (lf 11879637129)) (node (lf 6376005711) (lf 981901273039798344) (lf 6376005711) (lf 6376005711)) (lf 9076870067985174806694)) (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550840499) (lf 8265060173910305767468) (lf 12550840499) (lf 12550840499)) (node (lf 990909030104334484) (lf 882780302010253320) (lf 990909030104334484) (lf 990909030104334484)) (lf 132507192090855)) (node (node (lf 6641530511650192507012) (lf 1080966174479351866) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855786745484361882) (lf 8634085131775761973300) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930329) (lf 8560199054298754662412) (lf 136904298930329) (lf 136904298930329)) (lf 16712130743)) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (node (lf 48933703852103) (lf 8634031091878768312378) (lf 48933703852103) (lf 48933703852103)) (lf 123710025212065) (lf 3391773))) (node (node (node (lf 1335431) (lf 3359067) (lf 1335431) (lf 1335431)) (node (lf 129204227498147) (lf 8634031075386093895708) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 1080987063388209224) (lf 16040714439) (lf 16040714439)) (lf 16712081641)) (node (node (lf 1695883) (lf 10201686040) (lf 1695883) (lf 1695883)) (node (lf 1482930) (lf 8855491092258906521644) (lf 1482930) (lf 1482930)) (node (lf 122610110881991) (lf 972868787232243750) (lf 122610110881991) (lf 122610110881991)) (lf 62129856716849)) (node (node (lf 118207768879251) (lf 15436144742) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015844192430) (lf 123157516910646) (lf 105015844192430) (lf 105015844192430)) (node (lf 122610245066907) (lf 7453340372176197894166) (lf 122610245066907) (lf 122610245066907)) (lf 1007675)) (node (node (lf 990879889489035404) (lf 112160387203096) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 99135754527527676485877828) (lf 14227767368) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1925347) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3408231) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 100067101294636) (lf 130304007577741) (lf 130304007577741)) (node (lf 131955422773452) (lf 9150621000632472748108) (lf 131955422773452) (lf 131955422773452)) (lf 129207851638955)) (node (node (lf 3422740499) (lf 11543863340) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 123157382692916) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 7674737322161552801800) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1085498367919587504)) (node (node (lf 2214797321) (lf 123154362794056) (lf 2214797321) (lf 2214797321)) (node (lf 1613893) (lf 8265096208204882935862) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 7969885240535582031904) (lf 14832738461) (lf 14832738461)) (lf 3252619)) (node (node (lf 10625756950164884652048) (lf 8265060162915189489688) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8634004080183119200394) (lf 119860995244116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15839592644) (lf 3359035))) (node (node (node (lf 79791760533807327459983364) (lf 3375473) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62125695672337) (lf 112161729380396) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 9150566962934502342742) (lf 14698569875) (lf 14698569875)) (lf 15906726061)) (node (node (lf 46732801122309) (lf 1116991672963498036) (lf 46732801122309) (lf 46732801122309)) (node (lf 33539064422427) (lf 8633995059783214399540) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526426865737) (lf 7453151215494289850380) (lf 66526426865737) (lf 66526426865737)) (lf 1859763)) (node (node (lf 972865490711134344) (lf 1117015862219309152) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 98531217785703672605851654) (lf 112162668904506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 122610245099727) (lf 7969930296323065118788) (lf 122610245099727) (lf 122610245099727)) (lf 3244303)) (node (node (lf 15235113123) (lf 9150638986443679940632) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849541) (lf 136354072559706) (lf 121509793849541) (lf 121509793849541)) (lf 131407277777063) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3244369) (lf 286731) (lf 286731)) (node (lf 11812520072) (lf 117658213859356) (lf 11812520072) (lf 11812520072)) (node (lf 7449731147) (lf 1080980466318344264) (lf 7449731147) (lf 7449731147)) (lf 66527500755017)) (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 7896161321232462676012) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 720652914045222924) (lf 52232775720983) (lf 52232775720983)) (lf 16175194319)) (node (node (lf 7822230220957683957892) (lf 1138760) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 9150620987438333214772) (lf 4094074925) (lf 4094074925)) (node (lf 1117012018962530456) (lf 7674539170375017906196) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 16577781975)) (node (node (lf 15944730714125) (lf 8633886957998994522136) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 8855401027962940342330) (lf 48933166964745) (lf 48933166964745)) (lf 123709890961617) (lf 3522845))) (node (node (node (lf 1597579) (lf 3490139) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 9150566931048665137180) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 1117021358502264904) (lf 62128917192783) (lf 62128917192783)) (lf 59930564976683)) (node (node (lf 113261375733894) (lf 1008889885857349639) (lf 113261375733894) (lf 113261375733894)) (node (lf 1499191) (lf 7896026217641687826484) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 972885279906660420) (lf 135804250415255) (lf 135804250415255)) (lf 13577312605488510992432)) (node (node (lf 963853893275631750) (lf 15704612970) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5033746499) (lf 136351656640566) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253801626) (lf 7010483408616565243930) (lf 999920078253801626) (lf 999920078253801626)) (lf 1941725)) (node (node (lf 6375612447) (lf 123155503644696) (lf 6375612447) (lf 6375612447)) (node (lf 99739700883462732043010058) (lf 15435874376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15504007363) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 129754184654988) (lf 7896026213243641315372) (lf 129754184654988) (lf 129754184654988)) (node (lf 1728595) (lf 8043744303011894837332) (lf 1728595) (lf 1728595)) (lf 1062978719843958954)) (node (node (lf 14161191059) (lf 1080958477897957420) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 136351522422836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106603593) (lf 8560226073697495678984) (lf 48934106603593) (lf 48934106603593)) (lf 958563)) (node (node (lf 84122774184073) (lf 1053954472319729740) (lf 84122774184073) (lf 84122774184073)) (node (lf 117111747289283) (lf 8265105215404137693238) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690001999) (lf 1044953867785797668) (lf 53332690001999) (lf 53332690001999)) (lf 3482023)) (node (node (lf 123156108116120) (lf 8486457120597125791768) (lf 123156108116120) (lf 123156108116120)) (node (lf 1679437) (lf 131955623329876) (lf 1679437) (lf 1679437)) (lf 61029942616103) (lf 3506491))) (node (node (node (lf 10268778629) (lf 3482023) (lf 10268778629) (lf 10268778629)) (node (lf 1369155862660481040) (lf 123156845821996) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 12544308434414017740820) (lf 9150666042126304673878) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1941709)) (node (node (lf 99516339626131) (lf 12214951990) (lf 99516339626131) (lf 99516339626131)) (node (lf 32439015923739) (lf 8486457135990288580660) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287234073) (lf 8559955859918876213260) (lf 53332287234073) (lf 53332287234073)) (lf 958549)) (node (node (lf 50031738740763) (lf 1117024658312331376) (lf 50031738740763) (lf 50031738740763)) (node (lf 127007486173379) (lf 123157785346106) (lf 127007486173379) (lf 127007486173379)) (node (lf 1008928926708973774) (lf 8560226107782356140102) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162391)) (node (node (lf 1368103) (lf 774704902646890524) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 136354475212896) (lf 114912724033677) (lf 114912724033677)) (lf 131407143526599) (lf 3408201)))) (node (node (node (node (lf 548899) (lf 3424597) (lf 548899) (lf 548899)) (node (lf 15570698376) (lf 128653330300956) (lf 15570698376) (lf 15570698376)) (node (lf 14027448523) (lf 1053959967663112264) (lf 14027448523) (lf 14027448523)) (lf 1621361843598311496)) (node (node (lf 918828892453707914) (lf 3473789) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 6863008549520194945170) (lf 8855401020266358947884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65427317907527) (lf 972854493581082636) (lf 65427317907527) (lf 65427317907527)) (lf 16040943823)) (node (node (lf 47830836387863) (lf 14228217940) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638576148511) (lf 102266795671606) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909840411) (lf 7969714097152671875092) (lf 52232909840411) (lf 52232909840411)) (lf 8121032793)) (node (node (lf 10478020867438799912972) (lf 819738699897421848) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 44535120437257) (lf 9150566947541339553850) (lf 44535120437257) (lf 44535120437257)) (lf 1013431976714764496) (lf 3293473))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 9150620974244193681436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192777) (lf 9150539935839179931724) (lf 62128917192777) (lf 62128917192777)) (lf 109412288176133265261609002)) (node (node (lf 3288473609) (lf 819740903416971292) (lf 3288473609) (lf 3288473609)) (node (lf 3691307031) (lf 102266661453876) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068487) (lf 972891876573773904) (lf 135804653068487) (lf 135804653068487)) (lf 132507192107185)) (node (node (lf 1253401) (lf 16643981319) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 1035927976699035702) (lf 14161584323) (lf 14161584323)) (node (lf 14832853205) (lf 7969759136447480545306) (lf 14832853205) (lf 14832853205)) (lf 16577716415)) (node (node (lf 4228112407) (lf 136349643374616) (lf 4228112407) (lf 4228112407)) (node (lf 113813212455107) (lf 116561923440716) (lf 113813212455107) (lf 113813212455107)) (lf 15906709731) (lf 3260721))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 16040468655) (lf 8855256905078282829868) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (lf 7315742797)) (node (node (lf 12013756563) (lf 12080021515) (lf 12013756563) (lf 12013756563)) (node (lf 8120623157) (lf 981883680853655604) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769431) (lf 5903624713299868942348) (lf 66526963769431) (lf 66526963769431)) (lf 974899)) (node (node (lf 119307280507017) (lf 963886877818667092) (lf 119307280507017) (lf 119307280507017)) (node (lf 117111747289221) (lf 9150566945342316298294) (lf 117111747289221) (lf 117111747289221)) (node (lf 12913153249393488019486) (lf 8781559997477323096102) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227913)) (node (node (lf 1335331) (lf 9150548914451132366872) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 126458199326806) (lf 42336231399437) (lf 42336231399437)) (lf 61029808136231) (lf 3277119))) (node (node (node (lf 221195) (lf 3424627) (lf 221195) (lf 221195)) (node (lf 16174686383) (lf 136350985551916) (lf 16174686383) (lf 16174686383)) (node (lf 117112149942421) (lf 9150666044325327929434) (lf 117112149942421) (lf 117112149942421)) (lf 62129856929895)) (node (node (lf 117108525703317) (lf 981884783653765174) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911276715) (lf 8265105214304626065460) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043093) (lf 7231817308207136849932) (lf 136903762043093) (lf 136903762043093)) (lf 8121147479)) (node (node (lf 102814874558611) (lf 8486204919017992585240) (lf 102814874558611) (lf 102814874558611)) (node (lf 1035941177349128326) (lf 136351925076026) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 53332689952801) (lf 8191291228506517274698) (lf 53332689952801) (lf 53332689952801)) (lf 3293463)) (node (node (lf 10847144912192639614982) (lf 8486313007608072929308) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8117504253868195217548) (lf 131957099724906) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 135805726941351) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 10994736873683535806474) (lf 1080949679992668188) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893198023) (lf 1035947767908483144) (lf 13893198023) (lf 13893198023)) (lf 16712016103)) (node (node (lf 647179) (lf 9060286475) (lf 647179) (lf 647179)) (node (lf 4094074917) (lf 9150593961442522431532) (lf 4094074917) (lf 4094074917)) (node (lf 103367511432038939215151126) (lf 972859991139221526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8855513644349823500462)) (node (node (lf 84023517546404981246148614) (lf 14630871130) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1432179320012849182) (lf 112162400469046) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 122610379350219) (lf 8781695095570539806740) (lf 122610379350219) (lf 122610379350219)) (lf 136905708339416)) (node (node (lf 720662262378037388) (lf 8855256894083166552088) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 57730333810761) (lf 8855491099955487916090) (lf 57730333810761) (lf 57730333810761)) (lf 1013430876934635680) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 7822230229749414133804) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 9150566957436944203852) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 131407546245291)) (node (node (lf 5436219409) (lf 1116978478823964700) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 112162266251316) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 5460866824533992112136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 132507057856721)) (node (node (lf 1677910025) (lf 112155286896647) (lf 1677910025) (lf 1677910025)) (node (lf 15235342531) (lf 8633995060882726027318) (lf 15235342531) (lf 15235342531)) (node (lf 15101305037) (lf 7969885237237047148570) (lf 15101305037) (lf 15101305037)) (lf 16510599358)) (node (node (lf 18143888220177) (lf 1008889885857742872) (lf 18143888220177) (lf 18143888220177)) (node (lf 129207314784459) (lf 128656551526476) (lf 129207314784459) (lf 129207314784459)) (lf 129757943185604) (lf 3178809))) (node (node (node (lf 1368199) (lf 3260783) (lf 1368199) (lf 1368199)) (node (lf 12819226791) (lf 7527109346167288709164) (lf 12819226791) (lf 12819226791)) (node (lf 14698602707) (lf 9150621005030519259220) (lf 14698602707) (lf 14698602707)) (lf 7315497005)) (node (node (lf 29139004497941) (lf 1008905281637974068) (lf 29139004497941) (lf 29139004497941)) (node (lf 171531867439128) (lf 1116991671688036404) (lf 171531867439128) (lf 171531867439128)) (node (lf 66526426882073) (lf 6493920523659648335884) (lf 66526426882073) (lf 66526426882073)) (lf 2023651)) (node (node (lf 119307817394313) (lf 1008923973335646294) (lf 119307817394313) (lf 119307817394313)) (node (lf 1630279) (lf 8855473083357955145782) (lf 1630279) (lf 1630279)) (node (lf 15101321435) (lf 7969903260431649685546) (lf 15101321435) (lf 15101321435)) (lf 3195149)) (node (node (lf 11476983971) (lf 8855446045267516456984) (lf 11476983971) (lf 11476983971)) (node (lf 12249124496039062568972) (lf 123159932829786) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 108203214755541699262988326) (lf 3195205))) (node (node (node (lf 1269899) (lf 3375481) (lf 1269899) (lf 1269899)) (node (lf 3691421747) (lf 1080958476085690412) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 8855491124144743727206) (lf 121510330671253) (lf 121510330671253)) (lf 13503521126143666995278)) (node (node (lf 99516339626117) (lf 12483354682) (lf 99516339626117) (lf 99516339626117)) (node (lf 104466155454634) (lf 8634058110177997701172) (lf 104466155454634) (lf 104466155454634)) (node (lf 136903762043033) (lf 7231844329804901122060) (lf 136903762043033) (lf 136903762043033)) (lf 7986667575)) (node (node (lf 837755303000948874) (lf 94568200896536) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 44535120453701) (lf 8855355991966666555450) (lf 44535120453701) (lf 44535120453701)) (node (lf 1585320401457250336) (lf 8560262142076933308496) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244315)) (node (node (lf 15503581351) (lf 9150404801462079504412) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898083468) (lf 1008918473160097864) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9076870068535266394278) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3490125) (lf 286725) (lf 286725)) (node (lf 15637815463) (lf 10469572636) (lf 15637815463) (lf 15637815463)) (node (lf 7449747535) (lf 1008922871206674504) (lf 7449747535) (lf 7449747535)) (lf 1908841)) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170915) (lf 8633995055385167888428) (lf 12148170915) (lf 12148170915)) (node (lf 990910679573102740) (lf 972852294557827080) (lf 990910679573102740) (lf 990910679573102740)) (lf 16175194347)) (node (node (lf 7822122132367603810436) (lf 1116994971498381370) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094124085) (lf 8855446060660679245876) (lf 4094124085) (lf 4094124085)) (node (lf 1117015867454570708) (lf 6272586620770541846548) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 2023655)) (node (node (lf 18143888236565) (lf 7896017195049270280216) (lf 18143888236565) (lf 18143888236565)) (node (lf 57729796874311) (lf 8855392020763685584954) (lf 57729796874311) (lf 57729796874311)) (lf 123710025179345) (lf 3440925))) (node (node (node (lf 1597575) (lf 3391835) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 9150539909450900865052) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 1117015860944044104) (lf 16040845519) (lf 16040845519)) (lf 1974505)) (node (node (lf 1433735) (lf 83571943997464) (lf 1433735) (lf 1433735)) (node (lf 12148162708) (lf 9150638997438796218412) (lf 12148162708) (lf 12148162708)) (node (lf 122610110881943) (lf 972881981371777086) (lf 122610110881943) (lf 122610110881943)) (lf 62129722695761)) (node (node (lf 118209782161559) (lf 15435874315) (lf 118209782161559) (lf 118209782161559)) (node (lf 1597507) (lf 126456051843126) (lf 1597507) (lf 1597507)) (node (lf 122610245001371) (lf 7969885235038023893014) (lf 122610245001371) (lf 122610245001371)) (lf 1007725)) (node (node (lf 2214846491) (lf 116558433779736) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 14362001480) (lf 1663051) (lf 1663051)) (lf 1859779) (lf 3326247))) (node (node (node (lf 10000343173) (lf 3424615) (lf 10000343173) (lf 10000343173)) (node (lf 96768634470540) (lf 819749695013699628) (lf 96768634470540) (lf 96768634470540)) (node (lf 1080987069898670284) (lf 8855491109851092566092) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1071986469458690250)) (node (node (lf 10134659219) (lf 918828891312324652) (lf 10134659219) (lf 10134659219)) (node (lf 855784546461073558) (lf 126455917625396) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798001593970114710) (lf 7969885227341442498568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1085498367650955440)) (node (node (lf 5972959257) (lf 123151745351691) (lf 5972959257) (lf 5972959257)) (node (lf 46734412161093) (lf 8486457137089800208438) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 7969930276531855818784) (lf 1826911) (lf 1826911)) (lf 3293443)) (node (node (lf 10625756950164884619280) (lf 8855355973274968883224) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8634058124478226456714) (lf 123159530176596) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1892455) (lf 3391803))) (node (node (node (lf 9740205138888510980100) (lf 3408241) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 167129056116752) (lf 116559775957036) (lf 167129056116752) (lf 167129056116752)) (node (lf 8043744303020015894674) (lf 9150593984532266614870) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1974509)) (node (node (lf 86321931657363) (lf 12214255623) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638576115755) (lf 8855355988668131672116) (lf 34638576115755) (lf 34638576115755)) (node (lf 48933972287513) (lf 7674512144379207122956) (lf 48933972287513) (lf 48933972287513)) (lf 1728691)) (node (node (lf 972865490711117960) (lf 1117019160754192486) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 98531217821732469624815622) (lf 116560715481146) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14967070935) (lf 8560199086184591867974) (lf 14967070935) (lf 14967070935)) (lf 3260687)) (node (node (lf 1017911383730471075) (lf 9150666008041444212760) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 112713566560397) (lf 126458870415456) (lf 112713566560397) (lf 112713566560397)) (lf 135805324288199) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3342673) (lf 548875) (lf 548875)) (node (lf 15570698406) (lf 119857237147676) (lf 15570698406) (lf 15570698406)) (node (lf 6375989319) (lf 1117009263874179144) (lf 6375989319) (lf 6375989319)) (lf 66528037642313)) (node (node (lf 774704907278172292) (lf 3391869) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388627) (lf 8634031084182186917932) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 720652914447876108) (lf 48934106488855) (lf 48934106488855)) (lf 16175194287)) (node (node (lf 7822230220957885309060) (lf 13691314252) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074909) (lf 8855491096656953032756) (lf 4094074909) (lf 4094074909)) (node (lf 1117015867454570648) (lf 7969687075554907602964) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 16577781943)) (node (node (lf 18143888187405) (lf 8855247886883911794712) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259986953) (lf 9150548933142830039098) (lf 57729259986953) (lf 57729259986953)) (lf 123709890961569) (lf 3178785))) (node (node (node (lf 1335443) (lf 3162463) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 8486511165991677591580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 1117024657037197384) (lf 53331750395977) (lf 53331750395977)) (lf 61030076604459)) (node (node (lf 1140957193) (lf 1008889888475185176) (lf 1140957193) (lf 1140957193)) (node (lf 3691405351) (lf 8264961099116549947444) (lf 3691405351) (lf 3691405351)) (node (lf 122609976631495) (lf 972886379418288198) (lf 122609976631495) (lf 122609976631495)) (lf 13577312605488510795824)) (node (node (lf 7896026202252887867526) (lf 16107044871) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 6644359235) (lf 954863182198407222) (lf 6644359235) (lf 6644359235)) (node (lf 990912328639266970) (lf 7231844337501482516506) (lf 990912328639266970) (lf 990912328639266970)) (lf 1933532)) (node (node (lf 2080595991) (lf 126454038577176) (lf 2080595991) (lf 2080595991)) (node (lf 99740291179273090748661770) (lf 15704342600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15504007331) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 11879702699) (lf 8043600165833586163756) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (lf 1071985919098699946)) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220062870) (lf 918833285130944564) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526426882133) (lf 8560262102494514708488) (lf 66526426882133) (lf 66526426882133)) (lf 958547)) (node (node (lf 119307280507029) (lf 1080976068271767559) (lf 119307280507029) (lf 119307280507029)) (node (lf 13758931139) (lf 8486466144289054965814) (lf 13758931139) (lf 13758931139)) (node (lf 53332690001951) (lf 7453340380972290916390) (lf 53332690001951) (lf 53332690001951)) (lf 3514795)) (node (node (lf 123156108116120) (lf 8634031073187070640152) (lf 123156108116120) (lf 123156108116120)) (node (lf 44535388921925) (lf 136353669906516) (lf 44535388921925) (lf 44535388921925)) (lf 65427989127239) (lf 3522875))) (node (node (node (lf 83572078723204) (lf 3506545) (lf 83572078723204) (lf 83572078723204)) (node (lf 167133284016144) (lf 126455380754476) (lf 167133284016144) (lf 167133284016144)) (node (lf 12544308436063486509076) (lf 8634085152666482901082) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1941677)) (node (node (lf 117108525670547) (lf 100064618414134) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550665770) (lf 8634031088580233429044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769369) (lf 8781316788803793485836) (lf 66526963769369) (lf 66526963769369)) (lf 958517)) (node (node (lf 85231410240267290920763402) (lf 6346382606463792283672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 127008023044291) (lf 126456320278586) (lf 127008023044291) (lf 127008023044291)) (node (lf 1843297) (lf 8191327255104513048646) (lf 1843297) (lf 1843297)) (lf 3211543)) (node (node (lf 1324087979878400006) (lf 7822194192156302082076) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 121510062301325) (lf 128658296356966) (lf 121510062301325) (lf 121510062301325)) (lf 131407143526567) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 131951865233436) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 1080981565829988424) (lf 14027448519) (lf 14027448519)) (lf 13282196226605860044872)) (node (node (lf 7527046286980775231620) (lf 3506557) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 9150548925446248644652) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 936830094608564244) (lf 52232641372183) (lf 52232641372183)) (lf 16040943791)) (node (node (lf 47832447000599) (lf 14362402902) (lf 47832447000599) (lf 47832447000599)) (node (lf 1432179320012849182) (lf 8264979114614571089974) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 12765696389844703002698) (lf 7969885233938512265236) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 13872496543863466164312)) (node (node (lf 88521223397525) (lf 7822239225953552613400) (lf 88521223397525) (lf 88521223397525)) (node (lf 57730333745221) (lf 8486511182484352008250) (lf 57730333745221) (lf 57730333745221)) (lf 1013431976714764448) (lf 3326241))) (node (node (node (lf 1089541) (lf 3342687) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 9150666010240467468316) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 8855401037858544992332) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 109412288176133265261412394)) (node (node (lf 5435957257) (lf 10470088732) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 8264979113515059462196) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976533143) (lf 972891876976427088) (lf 122609976533143) (lf 122609976533143)) (lf 132507192074449)) (node (node (lf 18143619768329) (lf 16644104312) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235326147) (lf 1080963973643829302) (lf 15235326147) (lf 15235326147)) (node (lf 14832853197) (lf 7969786158045244817434) (lf 14832853197) (lf 14832853197)) (lf 16040845503)) (node (node (lf 6375596055) (lf 918817891968155672) (lf 6375596055) (lf 6375596055)) (node (lf 120410416455883) (lf 117661435084876) (lf 120410416455883) (lf 120410416455883)) (lf 15638225093) (lf 3309873))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 11745452199) (lf 9150404810258172526636) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 9150566961834990714964) (lf 14698586323) (lf 14698586323)) (lf 7315742765)) (node (node (lf 14161240211) (lf 12080734260) (lf 14161240211) (lf 14161240211)) (node (lf 8120623129) (lf 1008905279020531764) (lf 8120623129) (lf 8120623129)) (node (lf 53332287348761) (lf 666609713080860684) (lf 53332287348761) (lf 53332287348761)) (lf 1007715)) (node (node (lf 88520954912905) (lf 1008922873824018516) (lf 88520954912905) (lf 88520954912905)) (node (lf 13758931077) (lf 8486511180285328752694) (lf 13758931077) (lf 13758931077)) (node (lf 12913148743045081579550) (lf 7969930279830390702118) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260681)) (node (node (lf 2617548835) (lf 8486484142194890063896) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 128657222615126) (lf 44535388872717) (lf 44535388872717)) (lf 65427854647335) (lf 3309887))) (node (node (node (lf 352267) (lf 3473779) (lf 352267) (lf 352267)) (node (lf 16174686381) (lf 954857684640268332) (lf 16174686381) (lf 16174686381)) (node (lf 121510599237829) (lf 9150621011627589025888) (lf 121510599237829) (lf 121510599237829)) (lf 62129856897103)) (node (node (lf 99516071190661) (lf 1008906381418037302) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015911276699) (lf 8855401024664405458996) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764505) (lf 7674539165976971395084) (lf 119311441764505) (lf 119311441764505)) (lf 8121147447)) (node (node (lf 120407060603027) (lf 8633778871607937433624) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035945575395639430) (lf 1116994970222919738) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 53332287299617) (lf 8560226109981379395658) (lf 53332287299617) (lf 53332287299617)) (lf 3326231)) (node (node (lf 12282290339) (lf 8633886960198017777692) (lf 12282290339) (lf 12282290339)) (node (lf 8707800064226900869260) (lf 136355146301546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 131407143297191) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 1116978477548503068) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14966972619) (lf 1080983764853276744) (lf 14966972619) (lf 14966972619)) (lf 1908967)) (node (node (lf 647199) (lf 810731504870522904) (lf 647199) (lf 647199)) (node (lf 4094074901) (lf 8634112148975479734316) (lf 4094074901) (lf 4094074901)) (node (lf 103367511432038939215052822) (lf 972862190162477082) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1974385)) (node (node (lf 84023517546408279848181766) (lf 15033171975) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819325111) (lf 116560447045686) (lf 12819325111) (lf 12819325111)) (node (lf 122610379350171) (lf 7674566193072293806102) (lf 122610379350171) (lf 122610379350171)) (lf 16712007896)) (node (node (lf 990879889489084564) (lf 102264782405656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933703852041) (lf 9150639005135377612858) (lf 48933703852041) (lf 48933703852041)) (lf 1859683) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 33538124898341) (lf 8633886968994110799916) (lf 33538124898341) (lf 33538124898341)) (node (lf 132505178595533) (lf 8634085144969901506636) (lf 132505178595533) (lf 132505178595533)) (lf 131407411962059)) (node (node (lf 1204243) (lf 819749699509993516) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 116560312827956) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 7674521149379438624776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 132507057660081)) (node (node (lf 48929945346057) (lf 116557292929096) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161633475) (lf 8855355989767643299894) (lf 14161633475) (lf 14161633475)) (node (lf 15101304989) (lf 7969903251635556663322) (lf 15101304989) (lf 15101304989)) (lf 15973728446)) (node (node (lf 53328528777241) (lf 1035911484024619032) (lf 53328528777241) (lf 53328528777241)) (node (lf 129206509461699) (lf 131955086458956) (lf 129206509461699) (lf 129206509461699)) (lf 15839592674) (lf 3227961))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 16040452263) (lf 8855274919476792344620) (lf 16040452263) (lf 16040452263)) (node (lf 14430134467) (lf 9150639019429028773972) (lf 14430134467) (lf 14430134467)) (lf 16175177963)) (node (node (lf 46731190542357) (lf 1008905281906409524) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 7822338320538517733428) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 7010429357724455305228) (lf 53332287332425) (lf 53332287332425)) (lf 2023635)) (node (node (lf 720660063086346376) (lf 1008923973604081750) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 56630151028807) (lf 9150639002936354357302) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025162959) (lf 8560262121186212380714) (lf 123710025162959) (lf 123710025162959)) (lf 3260685)) (node (node (lf 12013854883) (lf 9150593950447406153752) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531337228) (lf 126458467762266) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 128108608643271) (lf 3227973))) (node (node (node (lf 1400971) (lf 3408249) (lf 1400971) (lf 1400971)) (node (lf 3959857203) (lf 1116987273641525292) (lf 3959857203) (lf 3959857203)) (node (lf 990910679573217476) (lf 9150639029324633423974) (lf 990910679573217476) (lf 990910679573217476)) (lf 1648379043718709326)) (node (node (lf 117108525670533) (lf 12483387450) (lf 117108525670533) (lf 117108525670533)) (node (lf 104466155454618) (lf 8855419039062914973748) (lf 104466155454618) (lf 104466155454618)) (node (lf 136904298930389) (lf 7453250294686092181516) (lf 136904298930389) (lf 136904298930389)) (lf 2040055)) (node (node (lf 981870491076804746) (lf 774702703623634968) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 48933166964805) (lf 9150503897146556252218) (lf 48933166964805) (lf 48933166964805)) (lf 1585320401054597152) (lf 3277083)) (node (node (lf 15503646887) (lf 102265050841116) (lf 15503646887) (lf 15503646887)) (node (lf 1695823) (lf 1080976068271767624) (lf 1695823) (lf 1695823)) (lf 8781695141208057757862) (lf 3375437))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 15637733513) (lf 112160655638556) (lf 15637733513) (lf 15637733513)) (node (lf 5302214727) (lf 1035944469373550664) (lf 5302214727) (lf 5302214727)) (lf 66528037642343)) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 8855355984270085161004) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 666609718516678668) (lf 1761367) (lf 1761367)) (lf 16175194343)) (node (node (lf 7822230220957885309074) (lf 1105992) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094124077) (lf 9150593965840568942644) (lf 4094124077) (lf 4094124077)) (node (lf 1008925627905638552) (lf 7010456383720266088468) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 2023639)) (node (node (lf 18143888236557) (lf 8264952076524132401176) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 9150539925943575281722) (lf 44535120453641) (lf 44535120453641)) (lf 123710025179297) (lf 3473693))) (node (node (node (lf 1204363) (lf 3440987) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 9150548916650155622428) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125297862) (lf 1117019159478976584) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2040041)) (node (node (lf 1695879) (lf 954846692946640920) (lf 1695879) (lf 1695879)) (node (lf 12148162708) (lf 9150666019036560490540) (lf 12148162708) (lf 12148162708)) (node (lf 135804250415303) (lf 891820486613844036) (lf 135804250415303) (lf 135804250415303)) (lf 62129454063665)) (node (node (lf 118209782145171) (lf 15436177510) (lf 118209782145171) (lf 118209782145171)) (node (lf 4765294659) (lf 128655075131446) (lf 4765294659) (lf 4765294659)) (node (lf 999920078253867210) (lf 7969930271034297679894) (lf 999920078253867210) (lf 999920078253867210)) (lf 892989)) (node (node (lf 2214846487) (lf 117657945423896) (lf 2214846487) (lf 2214846487)) (node (lf 58829174317131) (lf 14630469704) (lf 58829174317131) (lf 58829174317131)) (lf 1859747) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (node (lf 129754184655018) (lf 7527091331768779194412) (lf 129754184655018) (lf 129754184655018)) (node (lf 131956429430990) (lf 9150639015030982262860) (lf 131956429430990) (lf 131956429430990)) (lf 1071986469458690218)) (node (node (lf 10403094675) (lf 963864887586111532) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161190) (lf 128654940913716) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 8560181037701221892104) (lf 1777753) (lf 1777753)) (lf 1085497268139327664)) (node (node (lf 5972893705) (lf 126452897726536) (lf 5972893705) (lf 5972893705)) (node (lf 46734143692805) (lf 9150539923744552026166) (lf 46734143692805) (lf 46734143692805)) (node (lf 53332690034775) (lf 972886377069330468) (lf 53332690034775) (lf 53332690034775)) (lf 3318163)) (node (node (lf 123705863938201) (lf 9150503878454858579992) (lf 123705863938201) (lf 123705863938201)) (node (lf 8634058123378647646346) (lf 126458065109076) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 57731273482311) (lf 3440955))) (node (node (node (lf 9740205143286557491204) (lf 3441009) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 167133284016172) (lf 117659287601196) (lf 167133284016172) (lf 167133284016172)) (node (lf 12544308436063486623812) (lf 9150621006130030886998) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16175177933)) (node (node (lf 99516071190675) (lf 12214919222) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638576115739) (lf 9150503893848021368884) (lf 34638576115739) (lf 34638576115739)) (node (lf 66526426865689) (lf 7969660049559096819724) (lf 66526426865689) (lf 66526426865689)) (lf 135255098540210)) (node (node (lf 1269787) (lf 1080992562758418538) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768226848774) (lf 117660227125306) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14967070927) (lf 8781560015069509140550) (lf 14967070927) (lf 14967070927)) (lf 3293455)) (node (node (lf 1315075282931302404) (lf 6641602571436743295004) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 121510062301381) (lf 128657893703776) (lf 121510062301381) (lf 121510062301381)) (lf 135805324288167) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 15570616456) (lf 123155772080156) (lf 15570616456) (lf 15570616456)) (node (lf 7449731143) (lf 981902372551442504) (lf 7449731143) (lf 7449731143)) (lf 1621361844068098150)) (node (node (lf 918820095354028164) (lf 3416479) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12550824099) (lf 8855392013067104190508) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 936825696159399948) (lf 52232641470535) (lf 52232641470535)) (lf 16040943847)) (node (node (lf 1237015) (lf 13691347020) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 9150639001836842729524) (lf 4094009373) (lf 4094009373)) (node (lf 1117015867454554264) (lf 6272613642368306118676) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 16577650871)) (node (node (lf 33537319477269) (lf 9150395792063801491480) (lf 33537319477269) (lf 33537319477269)) (node (lf 48933703852101) (lf 8265123232001670463546) (lf 48933703852101) (lf 48933703852101)) (lf 123709890896033) (lf 3244321))) (node (node (node (lf 1597587) (lf 3211615) (lf 1597587) (lf 1597587)) (node (lf 8633913991695816810634) (lf 9150593952646429409308) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62127843418185) (lf 8634031101774372962380) (lf 62127843418185) (lf 62127843418185)) (lf 58830516477995)) (node (node (lf 2214731789) (lf 1008889885857349643) (lf 2214731789) (lf 2214731789)) (node (lf 4228309031) (lf 8855256909476329340980) (lf 4228309031) (lf 4228309031)) (node (lf 122609976631447) (lf 936859781019861066) (lf 122609976631447) (lf 122609976631447)) (lf 13577312605488242360368)) (node (node (lf 963870386017198214) (lf 16107233392) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 13356277955) (lf 963870381587365942) (lf 13356277955) (lf 13356277955)) (node (lf 999919527894007962) (lf 7969714100451206758426) (lf 999919527894007962) (lf 999919527894007962)) (lf 16577847519)) (node (node (lf 4228112411) (lf 128653061865496) (lf 4228112411) (lf 4228112411)) (node (lf 99740291233317385855918090) (lf 16107044936) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 15772442819) (lf 3211569))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (node (lf 11879702695) (lf 8264961094718503436332) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 8486466160781729382484) (lf 6107603027) (lf 6107603027)) (lf 1941613)) (node (node (lf 12013723795) (lf 819754097288069172) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 954862082686779444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 5534689831825006821388) (lf 48934106603545) (lf 48934106603545)) (lf 1007735)) (node (node (lf 88520954929289) (lf 1080976070084001868) (lf 88520954929289) (lf 88520954929289)) (node (lf 14295802051) (lf 9150548930943806783542) (lf 14295802051) (lf 14295802051)) (node (lf 105784551419033653416149022) (lf 7453376409769309945894) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178761)) (node (node (lf 15033704604) (lf 9150539907251877609496) (lf 15033704604) (lf 15033704604)) (node (lf 59928820162635) (lf 119861129461846) (lf 59928820162635) (lf 59928820162635)) (lf 57731273252903) (lf 3162431))) (node (node (node (lf 1138699) (lf 3359091) (lf 1138699) (lf 1138699)) (node (lf 11879702701) (lf 128654404042796) (lf 11879702701) (lf 11879702701)) (node (lf 119311307530437) (lf 9150593986731289870426) (lf 119311307530437) (lf 119311307530437)) (lf 15906480301)) (node (node (lf 117110136283283) (lf 100060390408203) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178124558541550665754) (lf 8855392017465150701620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426767385) (lf 6272586616372495335436) (lf 66526426767385) (lf 66526426767385)) (lf 2023543)) (node (node (lf 85232590831888008332066826) (lf 6641530511643681980440) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127008023109831) (lf 128655343566906) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332690018385) (lf 8560262136579375169606) (lf 53332690018385) (lf 53332690018385)) (lf 3227927)) (node (node (lf 1324114368157466630) (lf 9150359765465805717532) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 121509793800333) (lf 131956831289446) (lf 121509793800333) (lf 121509793800333)) (lf 127008828350631) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 136349911810076) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 1117010363385823304) (lf 14966989007) (lf 14966989007)) (lf 1621361844068098120)) (node (node (lf 253969) (lf 3539325) (lf 253969) (lf 253969)) (node (lf 3557187621) (lf 9150566939844758159404) (lf 3557187621) (lf 3557187621)) (node (lf 65426780905495) (lf 972858891627593748) (lf 65426780905495) (lf 65426780905495)) (lf 16040911055)) (node (node (lf 84022336846697872777953286) (lf 14362435670) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1432179320012849182) (lf 9150422830154240180278) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 12765696389844703002650) (lf 7674755343157132083220) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 16712122600)) (node (node (lf 88521223397517) (lf 7896026202248525037592) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166948361) (lf 9150593969139103825978) (lf 48933166948361) (lf 48933166948361)) (lf 1013431976714698912) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 98967589650476) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 9150548943038434689100) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 109412288167125515646877738)) (node (node (lf 3288604689) (lf 10470121500) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 9150422829054728552500) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068439) (lf 999917872787210328) (lf 135804653068439) (lf 135804653068439)) (lf 132507192074417)) (node (node (lf 2214797335) (lf 16643981323) (lf 2214797335) (lf 2214797335)) (node (lf 13624729795) (lf 1116992771199664182) (lf 13624729795) (lf 13624729795)) (node (lf 14832853149) (lf 7453340374375221149722) (lf 14832853149) (lf 14832853149)) (lf 16510730462)) (node (node (lf 6375858207) (lf 954846689523990552) (lf 6375858207) (lf 6375858207)) (node (lf 129206509478091) (lf 123158993305676) (lf 129206509478091) (lf 129206509478091)) (lf 15906660549) (lf 3326257))) (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (node (lf 12819226795) (lf 102266124582956) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 9150593983432754987092) (lf 14295916739) (lf 14295916739)) (lf 7584194637)) (node (node (lf 7748434236364146507923) (lf 98965106786356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120606745) (lf 1053941275965325364) (lf 8120606745) (lf 8120606745)) (node (lf 66526426882121) (lf 6124985642184786214924) (lf 66526426882121) (lf 66526426882121)) (lf 1007699)) (node (node (lf 119307817394325) (lf 1008922874092453972) (lf 119307817394325) (lf 119307817394325)) (node (lf 14295801989) (lf 8634085132875273601078) (lf 14295801989) (lf 14295801989)) (node (lf 123710025195735) (lf 8560181056392919564330) (lf 123710025195735) (lf 123710025195735)) (lf 3293449)) (node (node (lf 2885984291) (lf 9150566928849641881624) (lf 2885984291) (lf 2885984291)) (node (lf 12249124497688531386436) (lf 131955757547606) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 108203214782563847118798918) (lf 3350935))) (node (node (node (lf 614411) (lf 3506547) (lf 614411) (lf 614411)) (node (lf 131953275027628) (lf 1035922479140896812) (lf 131953275027628) (lf 131953275027628)) (node (lf 121510599237781) (lf 9150639026026098540640) (lf 121510599237781) (lf 121510599237781)) (lf 61030076833871)) (node (node (lf 117108257235077) (lf 1053942377691824182) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 9150548929844295155764) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930391) (lf 7969687071156861091852) (lf 136904298930391) (lf 136904298930391)) (lf 7986798679)) (node (node (lf 120409073885339) (lf 9150287705672744402968) (lf 120409073885339) (lf 120409073885339)) (node (lf 1035945575865442438) (lf 7822338323837052616762) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1585320401457315920) (lf 8560262138778398425162) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162395)) (node (node (lf 15503515811) (lf 9150395794262824747036) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132620) (lf 136355548954736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 135805189808295) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 9150503880653881835548) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 1117012562409111624) (lf 16040714443) (lf 16040714443)) (lf 16175145191)) (node (node (lf 9961593097067841011718) (lf 819738704125280280) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 3557072917) (lf 8855473077860397006892) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748167) (lf 972865488697360416) (lf 119311441748167) (lf 119311441748167)) (lf 62129856913489)) (node (node (lf 84023517546408279781031942) (lf 15033491552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819325103) (lf 117659958689846) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 6272640665065582018582) (lf 121510733439179) (lf 121510733439179)) (lf 1007723)) (node (node (lf 990879889489084556) (lf 8633913979596758794264) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729796874249) (lf 9150666026733141884986) (lf 57729796874249) (lf 57729796874249)) (lf 7181492323) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 8855247897879028072492) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 9150593979034708475980) (lf 132506252353741) (lf 132506252353741)) (lf 131407411962027)) (node (node (lf 1543675923) (lf 11543085063) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 117659824472116) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 7969687068957837836296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 132506789224625)) (node (node (lf 5972893719) (lf 117656804573256) (lf 5972893719) (lf 5972893719)) (node (lf 15235375299) (lf 9150503894947532996662) (lf 15235375299) (lf 15235375299)) (node (lf 14832804045) (lf 8781623041275036631066) (lf 14832804045) (lf 14832804045)) (lf 135255903944894)) (node (node (lf 53328528777233) (lf 1080947480969412632) (lf 53328528777233) (lf 53328528777233)) (node (lf 129207314768067) (lf 136353133035596) (lf 129207314768067) (lf 129207314768067)) (lf 15571108036) (lf 3277113))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 16040583343) (lf 9150422824656682041388) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 9150666041026793046100) (lf 14430134419) (lf 14430134419)) (lf 1941739)) (node (node (lf 46732801155093) (lf 1080962875676033076) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638710399019) (lf 8043699249423435006004) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526963769429) (lf 7231790286609372577804) (lf 66526963769429) (lf 66526963769429)) (lf 2023603)) (node (node (lf 972865490711134356) (lf 1117010364661170262) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 56630687899719) (lf 9150666024534118629430) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321431) (lf 7969903271426765963326) (lf 15101321431) (lf 15101321431)) (lf 3162383)) (node (node (lf 15235080355) (lf 8855473066865280729112) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 128657491050586) (lf 114912724082885) (lf 114912724082885)) (lf 128108608643239) (lf 3162439))) (node (node (node (lf 1663115) (lf 3424633) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 7822338316140471222316) (lf 3959873587) (lf 3959873587)) (node (lf 990910679573217428) (lf 9150666050922397696102) (lf 990910679573217428) (lf 990910679573217428)) (lf 1648379043718676558)) (node (node (lf 117110136348821) (lf 981886982677020730) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466155389082) (lf 9150566944242804670516) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622493337) (lf 7674638245168773726220) (lf 123709622493337) (lf 123709622493337)) (lf 16712130791)) (node (node (lf 981886983818403978) (lf 7822194189957278826520) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 57729259987013) (lf 7896161328929044070458) (lf 57729259987013) (lf 57729259987013)) (lf 123710025212121) (lf 3293467)) (node (node (lf 127005875298467) (lf 837755297430192156) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465227) (lf 1117004865827602504) (lf 5436465227) (lf 5436465227)) (lf 9076843046387410583718) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p33738 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ea2036c059029e04a400d806c9d67008401783729ce339c418d4eb18b22111a757c58703990de602e83789d5b39243e84e7d8d0a1cf23eac8330fa934860598e7c8f47014c690477f8efe1e8a715c2b31c5534860d782e91c420c6c3cfc79f10f21f423fdc2af056234823bbc7d70ff51d164438776802b00543a287a29d5701ec7514ea984fa0c146d04ea78242035a71ace350439367e03e8d9e9c8b011c6d8476580a6391204fc765013d3a9620a80aa9d47105c055406d80b201b2750c04f1c353a7e35184369d3b01d47304e9b9c721d3a173c32b05cd3a66027814300c200140f64e3f9c7e027a74bc7e10fe722243f94e9580fa093405543c580fe0f12722c2af03e51d7e027809f0ebe221c3a78065000a38926f2c09f1c8a04623efcde50fbd3a4e2788358879301fc1e44e9180b6093c0554e8f855e3882746c2b51c553a2e15a8e609d1315b42a94e8587fe013c1958e849d0f013c742c38706c51d8e3b1809e9d07201c21b47638ec61d4c03247698ed2027a173c62d07610b8617382e11b412bb62b98aec8e87013c3a14e818ebe027a73fc09f0ebe221c3d6826c9c4b38940f74e7d827638aa738ce71013d21c644788710db139ee027803700c139e63a987b09cef04d40588e2a9ceb15cc21d4e2b809e394c41987a303da003c0028e2a9ca7013c3ab87731ca538fe71f81f09ce7027c18c8e718eca1f4e42e87d29c5f027c71781c48f5720cc3d54dbb80b2129409547dd90f21f723f4c7d70fd11dfe419877e8ec31d8404f4aed813e10ec6dd875e9447094c360421985d208624fac4510a8e145a4e6c07504311f1644787c4931703845e4497592ea262c57680dd13e925d64ba80db01be288a4bac9cd01c225d23a2c8330e8939be394887d111e22323a6c74d102d2096447882490ff220443f47678ece027a408c88f10211e9e3d38de504c939b60fc82c69117222c3944e6b883202aa71ac09f1c6a1ea2734c8870f4d399e0ec85d303e5399643c879e8ea721e43a94e63826a0702730c051013e391408f47c391321f0a72fc59103a139763d48e5104d11d6e444875a9b431b643948da110dd224644887289caf01d402981d91cae086c3ce8e4391121ea271fce430f3d1e6e0298e568e9301e4021808c8e8f1fa404f87490ed11d063cd87a30e821d1c3a787e71c7d1f8e3b1809e8e87027c3af87630e821d0c3a787e31c7f38fc0324e5b90f21f8a72cc7a310661f9a72bc1d903dd3956195849506d1055602281548edf0144059813b013e1d7c3b187410e861d3c3b78e5380c2000c08b426b84d6027a728c8890f5d393e03f8e4d882602aa725ce45013d3906720809e9c9321e43b74e47816e387a722c76f1c8721e43b14e418eca179408b426b8ece09ac3dac7470f6938fe00383628ed7221c3b54e1b80c2027c70d874e8efb21743be4e299c521e6a71ec1ad022d38ee443879a8ef322243bc4e39910e1f7a71bc09f0ef238d644487609c6302dc7184e3380a607b40e0879b110e1e32718c1c1013e38be70d878c82ff01ec0bf4e2d818a04a23b8c77110ba1e82715c11700c21dac714c8870e9d388e03e8e2280db053c0364dd580fe3752713c7470f45214644788509c4b1e8c04f87470ecd388e12b822e9c4307640f64e1f84ca387604f87ad1c37221c3af48698c4e1c5a3a5c74b10d1060603d81809c331a1c39c4e1789d210cc3068dee9c2b14fc23e4e1389e61c62708c1dd03be1b9a3a6c74d1109383e09282ca9c1b1bc430587149c171bdc1af84989c030a04152457b8e5215ec700888c9c131c0c38c44fb8e0213ec38c4e0781fe11fa702c2830549380e2bb88111c03223c41c4dff88a613d46fec54101e611fa6fdc28301f20a926fcc5350e5921ce43986d89027220440947cb905620fc3e548239132208a6fbc499101e206e44c881a9beb078c12c822c89371bec26a8115093537ce12b822a9be309541164def8e2a15dc43f8881107537b637584cb089a119a6f5c01b005e0d62664c4b5095a035a261c3370985331603f841b066e0f22661ccc319920e146624cc3998e332c1c48cc29bd309a46f3c79b1bcb221c3d64de3910e1f3a663c39b0706331a6f0c05d06e61c2c1b8415580ae05540364ddf8fca179642e87708bbb17742f286e69bbb0a0c1514ddb8e0e15aa6ecc0a3014e00ca6ebc05d08360dc26eac41d0791374e0a781c89ba31b043638dcf84a6373621280aa9b97032c2324dc98a760fda6e3c6db0dc212fa37fc6ff0e3537163838c6488730ffc21c4dc380ae056c036482d910e20b26e0c53b07f536fe2c48dbd882e111a6ddc887100d130e03f841b078112f626186dd0979163e2c7872c9b5f01fc1988dae9b7310546dbc05d065e0dca6dac415088d36ce02b841506e536c602b806c9b5f0f7c20983c09b5b10541b84dab8dca0a8a6d4c66f1b4f150c3964da58e420ea43298da38a2a1ca44118da19132222a6cfc259045d18d63908653075218d26cec66f1b3714ec3964d998dca1b740fe82ca9b2f1c841d485189b2b032c06a819c9b2703540be4d9188ae11640194d8f83b609541004d8d8e42151c22885149b17195c1eb4d899b12134c26b8ba89b132e942748bd09b0f361459784e91695361626984d71661360e5ec8beb1b0313445d847158dd21c526bfc42f086630fa6bec35f0745) (ReplayFast.packedGroup 6 0x1e027d3c2250c8d3e96445827d0f860bc2737ce6f0e29353613e82f080e301dc0388d4c9f4703fc1544fa190fe214a6a6c43107b1348e39982fc8ff7348c3fd82b31a991e1e40187869f3f014c3f38e5b1c4e1f8c00581ee9f3b01dc205883e9f3714d42964f998bb23e5e42388749f2b012c0474dc1878a0f241988dc099ff02d405680b319fd3e4e195838d1f230d8c74dce9b00c9377e02884951112377c08f4f8f807202cc1cc80649f1b16a43224f8b8a7a068a7c4c03907020d8c74d80629f0f010c04746b984a61ae420c869a9a471fec6914f85819a3ae22b1c5631f07116c2934f81819a05ea7bfc66f07f13df62918d929ef70ac408b4f7984ee1adc1074f7781a60a0c0bd4f758b4a00ca7b9c45b0a62155c2934f71825204c425281649edf031c0ca817a9edb0e6c7b5c7130c293aee32f8eba9ed305ec0bf80d50a4d3d9e11b81d71cb93d962da86e69ec7121c2a94ec38b623b0a2f8c5eb0be21b9a7b0c66d04913d7e2a0872c9ebb094413b4f5b8e121cda7acc55f0b250cee19d83390dcd3d5e3f483609c6b01d41748e349eab38a40f74f539062154a743c04b1d0d3d4673b83589e9f10541b94f4d821215040cf4f4b88a611f27a4c85f104e14527a3c68b0e6d3d160ea8e7b1c5207b27a1c42306e53d0614082a29e7f150c7164f3d88420de279dc25106453ce62c481d09e6f1c1c2af873a9e6b1d64406843a9e6719843254f318d261cda797c2b31c413cb634e867a9e57168c2dd4f298cba3c9e34286489e4b1f5418c4f2380b202aa35ec6bd0e593c8620287e29e3f02a42204ddb9bb61ce278ec53f0e591d463a8879703cd3c6e17481af02d91d76042875d0f22070278cc2511d453c5e3338da69e2b0ff40554f13820a043406482a29e231f5c3d24f0f818a04c2786c74b10e93c2e02c8ec49e1317141b94f07825600bc1b84f05803636c2774cee905d93c0e0f7801306c53c0619783709dff0b0415c86e69dfb097c6e64ef788423bda77dc77103e13be6351867c9def12d41bb4ef588420dc2779c27d05d93bc629f847e9ddf19ac6e44eed896a0dc2775c41508813ba63e1888a9dcf0cbc25183709dc720fc3b4874f0fd23b8a772c39d00d13b8e032800706c137a62e586a11bd207ba770c495023d3a0e41f8e829dab3b541914edf865e0de276ec5c506f13b6e3a980649db3108c6db4ed78a7a1cb276ac25f0e6d3b4e38387369da3097c767c4230155397672e821a9d9b097c0554e9990421b62743c3eb01213a06200883e8f4f01d411b81d70f4d39de19a83330dcd39d6383855f0e6d399e449883d0aed395640288929c7f113c1a28466859b399471042c5858a1b7c1664e3383e2389672c83629b171c4c16d4d838fa63b2a663c0b71c65330e0298e249133014c71f489781623a623a0c0550e81086603a8218912b100c73a42e780ee0b9a447c4110aa9223602a8e669113102472a48878c0a330a440cd891b0521e602e8ea490e7069c73b486f88023a1a435c39d198d0196027806480c3013c0304067809e019a031c04f00c501a602780688c6f1c7c31b46338e3e18ca318c71f0c611456390851482db01cc0b641ed80a607b210dc075043505be039816e82e301cc0b8436580aa0d921b1c05506c502160388084875b01dc1d6436180aa0d821b4c05506d10d9e02a836683e7014c0f941ef80a607ba0f8c05303e1047e028811e8233014408c411b80a2046a08ec0510239045e0288116875701dc1d543af80ee0eba430c4311b150a8637682a088db1bac236446b8dd611aa234c6eb08d1087603a821c876301dc1d842ed8e460bb228cc7210a31145e390851685e31c8c17842ef8e460bba233c6eb08cd217e4408872908b2204422481f9102207a42bc88f11191ffe44787fe8f07223c3c1484990f221223dec8790f791e6643c8798907f221c74047f1910e215a3ecc8870fe11f363ec87cc8f731f643dc478b8fb21e2a41ec83f107920ae41f882a904320fc4104817907e205a402c83f10091fbe41f87ee8f1320fc3c4485590d62152423c86b108d200e43588028fdb21ac3f6485d913221ba427c899109d210644c88408faf1f5c430484d8fae213241ac7d7106920363eb880c906720cc42f484b9066212a3e0c8330f8120c642e88308f7f21743df479190ba1e423edc8890fb51e5e44487968e53225c3944893912a1ca2446c88d0e5121de44987288db321dc36c487590ea1b62437c86f0db13b2e17481af062938860298e209c7b03040288e3c93eb1c844fa4e138e02384a6fac07d1be937c603e8df09be701f46f94dad80ba36b21e0c07f0781025603c8094812301e404843c380fe0f0a1e3c07f078d080602d8200846701f4119422b80fa08aa116c07d045908be03e822e846301f4118437380ba0dca097c059025d04c602c8130811f01e4047408d80f20232049c079012504b602c812c825701640954d9380f6364a0bec07b02f905ee03d817a86eb01741ba437780ba0dda1b8c05d06e1375e19b8dd69d93011c6e14d8f80b6363a763c0431b613b1612f8e6a9c5b19ac39647a78f4e086a0a4c059029238b2761c5af00653b06062812980b204a23e7c8870f9e0c6275fc6610e593af67148e8e9d77168c3254eb980b2053c0944eb78cde091a747c0531d1d3ad605b82649ca30abc3d147a99ca2)) (q (ReplayFast.packedGroup 6 0x422632d83d6a10f114c842c70f0dcd420e092870f2103116c2939003098941f6187907ca0ff1cac0cf819d0092024283ec65b010641ee43b880307b941e638784baa0ef0a1c07782a6a0eb395443050738ce6167c318507189fe3fc2837c04b012941b613086aaa0d301e403e8f60a0cf140438c4f559eaa0192777c07f00f23bba716c53f1c59418637c859f1b4138663828e189f271bf47d54f4d885e1aa2793c4311ccd3ba67fa90109ba7141c38c44f789ee3fca687c53b1a1d34fe229855f0e0e12fa46cc65d11b11b6636c881708cd34f623488170db123c632d88f09a7714fc75f4d3981f20aa269bc07f00fa3aea69ac67106221ce2699c6e3054534c606c82a89a0b14c46824d0f8cce343a464c07f00fa194c75d88c89a5714e42788fde9a53102c33f88330ecd343e03f8079087e0fda682c07f00f6156c2954cf980fa341467c81870316343a67ccd0500f201f466c818519f123c603f807d0caa23c267bc3a90c6133d61d4851491eb113c234481980fe01ec29988f48f731ee440c4cf180f2009c00c807b1e9a066a47ac4550a59145e2a285168c47188c38d406f80de009c09481310f9313ec49c444588520c4e43b874b0d51028642a87c880df23d447e802702620c4c03788b71a5633c405081690f8e246a050c027026222dc18880a100f201f403d87071e6e1cec2528277088a14fc8338d351a6633dc11d88c2888b2484051807900f611144878931118610c40418cf49a0b01e403e807b19de34a40c68d0499e334ac47e8027026223d4189806f116e0c24188872b0dd21c8c38387391c322364338892b124e33c44614d2b9a560c4a697c4071f2534ae3958d0d80fa01e41244d078b421b9a678c59f0caa085c65fcfc10c65252e39183071dd123ce03f807d0ca2195c478cebb12951f1e03f807b0f8d236603f807d1e4d22ce45989670cb22322459c6510caa232a037c8eb11ea22dc0508323062623d447e8027026201fc03d806f12361f1e22d85650a5d01be184827f004e04a4098807f00f201ec0b48cf11a6e0bbc3e3881320d222cc27c85390a7601bc489890f01b2113c1e9846a916701e403d8cf1039e2484695818d1a0e053407c906d12250c4e01381310626028419184ab094a1cea189c0270262356c830831311e60b4c15488d88627009c09890611fbe23d447e80a1064601bc79b81cf116501be013813100de3cdc833406f916e009c094813300f605a46978d391ba60c4c03740ad8cae224a037c0a100fe01e4037802900f6343469e8cf7197e0abc01d804f015a0184698874f04023e7441f8d3f080e17d469d48b3916623c40b48d2f80f201ec6978d0ca0db01e403d844f09be11a4697cd2f031a33da830c0a106464182832c55f0b2923de03f807d0caa23da830c02702521cb4327906101f241a2830c0270262356c48d80d911ea23f445b86e90e460c24489844f1e6e419c7e34d5b80fe01ec22d852c91eb23f40138129026241848328d5b11ea357e050832291ef3aec47b4d5b80f201ec395819f0292068247ac07f1bfe01f403d906901e20a94396906b0dc6150c29b864b20ce243c48d892b0752356c6af82e91a7923c647884df11e941ae03c807b0a7a071c0cf506991d60b4c46a50679242137c4895065804e04a483081311fe624e2831c74d08d1418603c807b029a05440cd4fc79f8e224282fcff508cd41760258090a0b70494229847d097e13042108db69dd3195410b8ee883c307840f186e6a0b31b9c0f18300a0af209441c8578a0ab01d43b34e97880e0cac1b48e970761414e205832b0ba60da2828c5d306cd413e0608de4a09b0f0c1e485352011412e03b8409107d41260db87e2a08f03d4154413d827a0472822c56f0aa5410e17b817aa083108c1bb503f8d7e10542214e078a7a13c42298e06a07b40bc055807b06010f461e883cd19bd40ee3a58882a073339c09e8ccea06f193433083c0a06b108c39b4e9b88020e1c74d8366a06718b47b35031907a224a817c07d04ae02aa816c0bf018233426f2c0511bc940ae2d5870d0dcd1e7e3cf8318a05309943d489cca04f075c11b821aa04b103c2e48362a0471a8c1365021819a04c280fc4a3203b10841bb50038836400a725c1a71c96047280dc2f704ae0c8a80cc2f71be51e1e3c381908487090c04850178a86022c0d150158886165a809c53d2001404622684c908d1403e29c872ca01b14e423e500b8e063eaa804c45b0a510436063817a820f043400d8106a00f115423e50058a6e3ec2801c33706e54006336872c9fff19943634ffd90ee1d2c3584ffb80960f9419883589ff31c6c36d85bc9fef1b8c2e04ff5902e224a7f9c7010e313fc6299845508fd3fbe14183009fdb20442334feb88aa120a7f4c35109053f9e0928fe58e1e13127f1c70f05913f8622984809fbf114c23f4fdd86a217027edc70f024a0b227ecc22506013f5e2d186449fab14d41dd85269fa714dc7e54fd18f12224a7e7c8390aed3f36387812509ea12fa7e5c1770a513f262d380329f8f204c2344fc58fb620227e1c4310cae0f627bac5a71ee93f06427888a9f7f11542934fbd8dba149a7ddc5310e593ee629d8ebe9f6f14ec7d84fb584e202aa7d9c68d0d1602aa7d8c6650e593ebe12f869a9f5b03840c846398d3618e43964fab8c461c5a7d4c2f10f86) (ReplayFast.packedGroup 6 0x41e4092850ea3a3168430c85bca39f104c1e151cd863a472e384873a982713342718c129feb3fd4236502b851240aa8e4c33708360f0a8a1d1430e75471e38386e6a38b104c22351c38e16180a8e0c4130b2546fe16b89aaa37b41cc7d0919ca37703a4753516fa2de2b1a8dbd1b7157146e67b78594a36f0c145b047cb926a0b4c47342f18f960bc28dac30516e13f3e4128fcea3670c145b951b185ae26928d7c2d3163946b616b89b0a3570b5c4d451a985a62c828d3c45d0065469618e87090e7d468e3828602a3430f8c396513b8ce244ea8cfc4f909754676303908a9847137c2718c22a3371b8436d84baa333183438a51918b4246428cbc2c9232b03340be519385a62ca28c8c61d0bf1463e1868a169fa33f440c9518d8c4e170a8c5c85110ca1aa28b9c6f922e546261868a149803134c2748c00a30f117c37348878dfa3d1a435c88710d5461622f81271fc9460e36f82fca30302ec741517f89be11b2895d12b02c535361828d4ca2fb0d7c2eb485390be214c31b517b910a1c528bcc4cb185545de1aa85c0a2eb28d40708c5ea2e7217c42951718dd21bac5784a0f861a283a725c0511c9545be1868a12a2db2acc18489f0a2d72af41868a08a2d3076c12a8232a2cf1bf439d516589ba137c2648c169f4b0c143918fa4a2c70c1418689fc9f5309f47d48190a2c30b4c593515f89ba137c56d4e35835e38d2893c381224d408e05d9022a093014c82450458806411274dc0b51d35416e27a905a9bbf06d46ef515d8dc60bf2452c4c71149427e0d8909ea0a3103c828515b84a202aa7bdc1b31ef501c632b8070912b02e444a5159816e09b2173c40705cd223e0db888e9113015444451418a6645021d5c3ff07550fee2a183fa82931c1c0a450738ca241ca7ebc65f1fad232632d88c89beb18fc6fa5155a2aa02428abc61f06e53f2e1e283c300620cf47e58230839705440e55155803a007c11680a90785454e39587370e7a1b7417b8528a2a3174c3a0514f8e5605dc8a6c5290dca0c028a5c25901553b9e2108ee6a29310c42bb5147883e1cda8a2c6ed0e460c1443b51438dbe0bea400c71510fe20028a0c177223144fe14482c6a27b186c49e513b8622428289cc6e30bfd44de2d1865f0b7940de81b8646a24f00e41599127226b1d3c71d81f0a26707c4714806091db0acc47651318dca0b2a897c28305f944b61938364a25704bc7878164a25308dc75a4943883e0964320869a8e83250c3a051278276019a892c1d903e5448e383845b0aca12ea890c5652011447e5b28309141143661848a0a9ad70c341878a40999b14e423f49bd9382181c4de48879ad6221a665cab905ae2682435cd6b199621ac6664d6ba1b235aa291c0d50a45447604e81ed0ee2047288dc1d503d9446622a8528a22f1b9c73b91158b5a00ca889c32f1b590eae19483cd075544462f08f429be3076c6f8510f855e2262886c14301620182885c04107220d227adcf5b0645442633085af077219120f4c1d503da07a43cb879ca20f012c0465105899e135426d8c56a207174c0f751018a86068a87fc53f090543f62278466a1f721f42278feca1f307546615031a06215f287bc183208543d62c285110ad543ce292817c8b17162c39650f1939a1eac82a475d815e1d72232c4650dcd43be0da8495023143b61ef8daf21d73fc41ac50e98a6a0fda873c5411fbd43962dd90e38dc2120a870c5cf016e437e7cf836921bb00340098cc2a1b7143c286853f08a6120a439c2b510e51d363a68714a1b30e2c1c3838d1af5435e0ec8cc2a0b71c3c82d50d580220da2869c6690e59434637e871aa16b05dc85a50c38e12430a6b5cd6b073a0e7c6b74d6b9ad20e846b550cf8fca396c2f287e300120462863c5a10b79413e37086db098118063f9879c8bfb180436d85fc9fd3334c0d38cce9f23114c29f8fe89f130eec32243fb8cde022c1fd4f1d8e0a431a4adc1ad209d2556333865d0785250e00980051f2124fe3338f1c927b1bf438b48ad81be11b2454c44d08cd229e1938f88914b229445489551279229645688a9114a255426e88a6915322a44a1895b09d624fa4a1c4d509b2250a454c8ad114a1344454495580ba016422984c0927b24f427284e1128524f64aa84eb127943360f98771023d432e3338440a1931c0c38b50c780ba016c3438600a18b14dc39650c380b6016418e8289059d430633690bf9fee0a8a68ec05b00b20a041654cc18dfa21a265ec05900ae347465e8137198134760a1813b1a3942f602e805b217716842ff4e998dee3a647054837889a382c2bb881b106d42e60ea87e10fce1e5c713884b03d207cc1698612a16f06a418a4e2b827638aa3a0c74103dd42d614482fca16712a40a9812aa16314dc0d1437d864e0df41b050af83aa07ba76dcedb1015009600f8025005600c46c88480a15b1f743fa50ab9bb20dca854c5a90c99429e0a881d0a14b0f94851c3310781428638487388a47148c0c0509f8a2605c218dc1b7063503060d680c1023d427602881b50ecd426e22e833f0dcd426606884b10261425e0d9811ea12b0d5c2e04d3f8d2602aa2f5c41f0c7a0cfc1e141498abe39d479b84f11a56419469f859302920ae422984bb08fa36e42f586e690532154414509380b204ac848c0270155423e343908d8e0a1cda845c6f10e29))) (q (q (ReplayFast.packedGroup 6 0x18343048b0a976f0a0c07f82a495a72b345688d7315a52c864c682d5155d26164c2898709b62bca4c2c4ed09a6261256bcb0d0c1a2b5a571cad50c1a2c1237fc50d08f911c632d8ae28523150423882910b6f11548a081770ace498c296429188e20d5c1a785411f621bfc37e872d0b7216dc86892550dce11e4279925d052241fc6ec926f0ad642248f946ff88e20d5c1a7829516421bfc229870724ba2edc678926e976f430c3e546ff976e2c8423883510a823ec491a86fea4cf0bf417f807d24a11bfe44086fe976f11c41a883430a823ec45db50bd80f601f417f5089814a42f434d4b218a823ec42388351150a0d0c3768dff23ea22045db8b2124762f8c5fa8bf724ce2efa590cfb124922c825dbca850dda48fc8fa8be717b62edc5f48a6b1752224c1d4842f100a4222939c72d0b7224f24dcc4ed09a613a44dc527188a6471a678c1d119e149be928803302e648ca91ad24d02e648d24e8c9d109b613bc60849d19376135c4e85235825648d27e7cfcf18dd499e1d49074a4a30a3c1488032a0ff01ec03c81a088e31504238845502ee120c0798cc1249a497a4ecc6f50de62c7a280c1d1033d11c62a085b308e237fc928925e88e333042808f3f0b6611c42a08fb1090603cc93345019e7e14042a285b308e215047d8844b13b23624590c2d316412766376923b17ea2f8c6d28bbe8a0315047d88501090603b407980fd1e7e49bc37e916723e61cb492e831f13b21b9c17a81d120fd49be2a08501090603cc2d9925ea4d7331409484c4a4cf11f426386ff93221bfc590525f93221bfc59545019982140479f8453089616cc23886ed24ce48ec37f925ea4cf16cc280899096432c8458d8b1f16522c9c6b9c4311695140622b8f3f078e15047d88a8508a61b9422585b308e21bb4280844924d6059c6b9923b24ca222c41192669ae70b4c8b08b1916422c6c58f8b2908660ea46b9526b81e615040d09233003a0242933cbf517c6365c4fa8c36a4cb1c8438f8c70a4bf2d4c5a78b3f16ba151c6d251f58e421c7c5ef4b5788662d2e1d48a868dff0b444d9461b88260f222d9c54105120c7438482fb0b6608b48fa81e08b670c7414482fb246a02a412c91a524de15ac252847c88e31504238845502ee120c92680f324e22c8a238c6ff0a8211c42d9847d090603b40798dbb246a3cfc91f85450dda186c1688cc113b9186e5ab8b5116b22ce42798da508a22d2a2d9c6e10dfe2fac31385be88e31bfc2a08471090603b407980fd24d616cc8b3925e8b673ec423e831f17d61bf48f984f3127a1cb492e861b0b661a6c820841f068237624ecc5a50b42376434d44719e7e15047d88a850dba48fc933844b0dfe1bb45f585010e3211c40e8819d02ce2764932927185a226aa937c45324dd49a612c87388dff1504934927108fa120c07680f31b761bfc91ac289063a1c2491a82cea4e347d4921526f8dba15ac2128738a4db02a42b551f58dca1b7418e91f4a4d31504934848301e61bfc935c289234a0c743848df585f637d43735269a486499e18e920ea4cb1c7c5a88b391116208c6cb526386a2498619883c2a4bf27741688b588dff0b4c37f525d851e169c3734fcf8dda31e461f8a9b184a0ea4185842f1caa42226b9c5471ae514062a08500950f151c7e78d8c950b2a1432986550ca22a1a92dc431085a3072551caa30caa19445535259a4b2194c32a8a88a4b32a9432d8c4694a719543288a52a4af1c340fe85a10c3a17ea92ac6dd08de1c6a929c419088d494622984f308f9493e5f5924385a62c8a2ffc5ff0bf6108c1b846ff85ae2662280c5012485188631086fea49b0a2418e82fca4970a2418e82faa3e31c848f8524985120c7438491f4988b10c404183d89547320432c8aa4950b2a14622865b15452a1632b86591509209e24c881f104d491e3788e6ea48b0b5c4d7524381e612124c0c2d7130127665ab82d113b149061858a6ca47f0c2c53549ef861627ba91ec0f30a1947d68fa82faa4770c2c53952398a823ec291bd1e1078d48d66f882faa4670c0417e82570459264616982d7132148c62168576a45f0a248434e6f8dd239ba916c6250b8548ae2d385bca45319942d086190b75489e2998fb0a44b1c2c373522385aa2aa2910c70d222d487e263847ea3c319948f0521da3f608b2548c6551521486e13a824aa433113c8a9c44d18c5453e8a7866522a5479e8f389f0a42f0c3418589e8a42b037c23451fb8b4e17028f8c44f20bd293e1698a4e949b0b4c52651e583fa479260cc4df183147ae29d91faa2a747848f583c8a29f19948f84fcb8e56453c7e5841f22a5484e42587e6a42343e466b51f19bf247c2907c6dd0e7548361698a42a417220c42385d6a41309ec37c885c9f93170c2de83551f912b3e2748ace9447288c36352078c4a1b1a902c2891dd31c3416547018dd62c9c58f86551dd1188e3808622a0bf1bac82f520388b648063878125097d47fe21f8596a3fb096417d51fb887e164a8fcc43f0d8147de13980aaa3eb37c489f51f38dfa1cda8f8d1e123d60f0a8f7c6df0e2d47b61698a46a3d7104c20f86250d8147a632a86531471479e1878a36a3cb1c3489f51e38106224c40283daa3c30cfc19891df8c4a16ea8eec3590b81476e5e691d9a35e2af28ebc275048d47560408248a3a70b4c58d50799fca) (ReplayFast.packedGroup 6 0x4241408e768193032406586e69eff150c7bf52698a6e149a92ac0cf098148fe216923ea487118c294523d8cae39ba8a6c5a30cc60894323923d02ee14dc8a6873505fd48f679f923c97f310cc92d8bf8a47f0d1426e8d62a47b168c33182250c8e192c20f83c124770cc42e0521d844a492a6e4c6631dad304e60984cd1826139c4d34dc188c20f0a628c4d71571304e5e084db134929d653a921c87670ecc6e44a7597b2133c4d943b39b820ecc6ea497d94ea138c273897c94eb29d4277897e9813304c60484d718a1312e5d184d71781303e62584e3099a303a625cc4b09ae300a911c70b0bf5487662989cf09b23032906c129098147b61858a609323264446ec711244623728f4ced70339474e0e3859aa3a30cbc1ba5161a2c22b1a5e7c44f089a2f3a8d7c4f920cb071c83251a98ce645f238cc5030e31464e18f868d0e7145967d98736a2bf113c2288c5285f70c7c93482fa9b2f150423f48299052365a8aacad524d5445638586e70b5644528a0c34b09051e564068794931b0b544c65105a4be2b2a59dc5451675383e3878e0ea0bb11742d59224a0b346a456050578d0e423c3618f190d8140c62b48736a00b48fc56146fb84f61bec42f4fcf89aa415c6c64fcb886240c2767d0592465374e37e8dd29c0720a43184c7580ba3b3a636c3a907ad313621783d6987b13ac606419d9bba0672420c8410aed30be3828738976f11748e34ad5883a0f12555c45d0dcd291620983c490db03ec1534863868a10b426e8e0321f9210641e886c893711442a3849a8e030d1482f45d9875241ca0ceccc1033916ce2ec82419082218a0cec19d1596090452281771e7e40140ce8ad50a6e2edc890924d15562af426f87010a8a2b2455d84310b6615dc3028abf10721134408846718230d0c2df470182ee14dc294852b0dca3f2c3804bb79586067637682411e7e291480281770a6e067492c923b176e44845e68bf717ea2efc5ec871f0862132442b883902ee14dc8188577037215140cf914d22aa14aa5dbc19d17d52b5e20e83c28e030c0417e8257176d067652281770a6e3cfc12091211f62493456b91af033a0c2c906419d89be2a14376919323a610c416991610e3e40c40dc819d148603643804ad7948a05dc56b4b518de61d346f64b4b868a37b259dc6710e6d2b8e2d085be95af49349214ad38cca4742546c6df0e71293633285c2948b291479f824115862b3c5468ac108e22aec55c844f149a0ea45634a8d948a090455e4a45a4923cfc5224a4f8a8a1452522c2411676293c54687270616291454b8aa5151229f454cc44f0752294626e8a4d868a10b454c4a458616293426f830b0e4e47b4169844f148a29441a2842d07522a6623383d710062052546c2411676293c5468be324b22efc54c84dd17612a668f8834517612a368d491d315ae137c8f882d3068a2c62527ca4f16962a643768a8d187e30945698c6f18ee2b8c1a28da51f9e15148474a8d96962a645464b3b848246bc5e64ad785a62b5c32d865314a12b5e59d8655148d293e1858a4f15352a3656b86ed1126205c1698b39166238fc5a84a3d947a196c3298a8c947b30bc32a8a7e88e347a42388a3c9803112c82f4bb7a43a08b45abc01d00620d625a5c7210e3e31b2257c4af0dcd2d16368905e9643138c8f84a999532194c32a8a82953330f432d8a98961b0d342e04b07a4762b2a270c4e113092c1626f84e309ce26ea581c6591cdd2bce37a86f116892b8e93286ed16b22a6c63a8ad318ee09ec185906089c313842728c2495c32d6426e8b3695af0b4c26f8aac95ab1b8c2d39232959b2b345e24ad398de113c62b4acf959e2b6c58384dd15e12b3e569915f159d2b4e56a84e315d12b362748ba2955b2d0c2718b30930f332c5d8498593ba270426e89ce91bb497c4c143d9889a417a148c3d922ca300414848a5a4a20bea400c3d922ca26e44e7910518a50f66452880107b1236e0ce902102bd22966268c5709ae3012400c4cd09c630422dbc3710bf90f6661284cb18c90a4662984d1181909062a0824124e60f62120cbb707b216dc1ab834f06a20a442a08fb11002114c3838dff24ba33c412088a524dd090646d8cf124de430c12088e091b7237446d926e90030f641a885410b6e3ec41488343150a20044c38abb130a2b345568b0f15fe2d2c57b4aad930a49245558ad31559200657c8af315c22c0c5838b0515aa2b8c1d486f309ae10bc40083d68b6f15042db4ad395ae18345694acd886210cc5664af58a8203cc56cd05d03412a1e3748856930f261c27484d115ed261e56d84d315a10f6666083d8930b2bd45728afd161a2b641d4842d150d0f665db854107b211548a08565211116ce38a8885107a15dc2188ac887b315047d882910b663cfc4c284531bfe11f42638987159609061208b210c1a332a120d23d150a2b2455486f515821c54737887d11062b1c3ff874b157610c41d486b107b2090451b4985852226145ab4aad8e2a21f45638825157e2b046c683a91575261e5838aad05aa261a4c2c541098e12140798985160e2bdc26a898e96af15047d882911e7e16cc5ab8ac2a46b167c339863296af48d45878aff15b62c445738b5715ed48d65558ac9158e2b4c91a8e16a47b1c8438f8afa95571bd43798aaaa46b2afc2a38ac0a11311f491e84829ae7)) (q (ReplayFast.packedGroup 6 0x269c0de8a0aa6630cc456b532f882210142bb48cf8cbe233a996c6070bb54c462d09310a65710443404ec79d8e082a994c3bb1f354c9e298855b0a5104b6062812ca38315648e08526a64b2c6c1698abaa64714cc8905321824a058a2bcc5470af14c7e1ff8436a3df47bc151531d8cca34ca98dc1fb01550cd6332922b0b8616f41538335009a039c01953198dc214a4296833f15ad4c5e20e83c0a62b1b9436f84bea6271b7c1514f979f2e175a988c61d0b794c3e22f84c0a60f363c106518ba31618c2943c565250d4c16113821f0339393603d8e4c9d3f02ec74f4763809e1d8a980c5e91b6d44661e6910aa0eb10341be4ee180ae3a8a65ec07d04aa02aa47cc40706560d820f1c22f0456078c32248e1819a43ca46fc1b51dc1235e2c289b6919f168c323489f8d0a1b0a168c2d1198224d2168c8d1122a227c983891f00b6016426986f305a6239c86182c525ea0b2c47d83110dca241c168892f0c1a4664219887d11061f14412874b05de3bcc0b38215119e237c494866311ad237e02e805b0ca21aa433886732346248a46bc6470c961cd41d28d8d26022462467c215125e230432c82170d5224a4338865f0c8d0b4644f923905a12276342864685a34c1c16888d1113e0b4c02d805911ce0b2c372889d00ae073c0ae84771f6122c62999118913f3304168891f00b2015c148850502c2036448a893512221bcc83a90108fd720443f5489d80b2015c0b18dfd039d0b4648f80a705a2227444f88cf03a24c14470900b11be111c65e88d6913f0b4444e82d519822382168d30f113e23e416888b091f3330447c530f83a24c3c45048b1998222c2987c91f014e0b5c49a900b125e111c65e8906a61b02cc032507580b6015c40b88850e2a18141074cbd886632f27e9c65720e9348e36f86dd02ee348c7e95307a60e4c2e37e8934a6134c14450530791a20b4c38488e6a60b0b5c4684e25881e07547125303874a191244fc2d305ae227a177c27d060a0bba980c5330a514bfe314869aa5fb197c39652fb8a661cb297cc0e108d94bde383805d00b2116c2b284c4a5eb016c02c92f38dc61b6c16552f18e4609f442e50c98c4e4322831d0630e294bbe3428fd69f4f198c7d3401583aa005488d52eda31e2b2a690c2b31a411a0e32e8682a57f187c95f4f7f81163dfa90bc6652459479e90b91e6a5d719bc8bb518d8cda46327eec66b1fb94abe29892aea44714dc91150cf8cda48aa803c533200d052629c81488e331c0c38c50618e3e4182694c0771a5139060288e409ce306a47384f7984a63de21fac051219d0fce1fa872b07e54ba6157911aa5cf1ed413652e58ba6414c72c81f09c4b174c7129102a5c70e4c01c8062a5c31e843aa8061000a07ba4adc07312b54b4629892d0a5bf01346f58104a2cf1bf439b825f22cd4b7684786871c32186478c86c2a5b701341ac42ff8e72096417d82ff01a605f296cc6650c4a16f296bc4ff19994b56391830910ad48f6303923ca5a70ed429352d18ab6165a967c4190e6d4b369668c810cae311a966c6510ca63122280c07b00f21402965c07900fe0fe2964c07b00fe14b2963c12709824a6425f52c585ae2b128c3cc05230d4b0e09082caa58324e416988eaa403049490086e51fc54afe13986890d894af636e86df01ad4aee2d0870d03fa17fa958c5a5069e16ea92fd2b11799493e9278ac2a20b170c2de85a506b12376882925f11b94ae6332835724594ade37186db05914ad60fa81e4a4d3249c305890a9ab714dc6ad45f38be61b9a570c44f08d52ab65568ae0987b0d5c61e4cf18a8241fc0798cf0821301340844d5b9ab649a401951dd8b4e4772933c03302e6499a57cc2891c1d2aae3878aaa95d32ba487e8af884e30924125827104654ace4a58c68a5632ec42658bd89897312c26684e317494abe2ab9008a55b199476b52ab869e115c24146838d06191a954c65b0caa2eea180c07b00fa0c028eec66523b929462168a5107ae1b5c72a52a380fe4a8a921cc052109488e0ba9242a10b116c84245b7a44616da8f0d1e107854a9e12682530c8d4a9658c82d513414a8e1988032a4770f1c2d2923aa3bb007401891dca5430464004883ea53f0d146124ef3860a3bca94ec25704652c3e5878a40867b0cf41e0529b8dca0a92598c12b05952ab655684e9166145c63769170a53310841b95297898e12f4148529585024212934c53708c605d49348ad70a5949a629b92690a520f0c0ba8dd8a2a7457c8a98c5496632cb459884df166d1fee1d487faa5270cbc94549d184fa252a4dcc9b913a14a46165928f81a21b9a587cab7042e2c3a8c3c70f230d34ce69985bca51b16f437185a50b4e0a9c0758032a5170a141438032987b0d3c61e4c0585163012944c4ab09421b9a943c45b24d14a164be84e0980b0a3401949b7882e1102276d285136e13b4602528589ce137c4dd52838da2119a61ec0ff25012616216857c89c313844c28c3d18ad4a0683b82a7050a00ca54cc6531531065e0cb80cd02b929d66098a74a4ff1c3c22f828d0dcd49f62a08d91006603b423f445d824a480425e845d06e5265e4c984d7132d49ee09282c4a4f303c415452778a1e3f9c2824fa58dda3e92570cae1168d49d65668bb1179a13745f54acd959a138c26f8ba8a4e710bc6be526f8cae47c2935c04d06b2) (q (ReplayFast.packedGroup 6 0xf7c9304e57846e395a788c4070802338c672807f1dc13a361ef8cde9bd314946624679812e172c3cd87a50fae19e43168de919c519e635085cb0cf13a0e0298cc30ece09ac0e981d9106608d466c867b203237cc31482f3246537a620d805d205e33640ec8de91a4308dc66a4ad78002002c7aa4859884201742f08ceb0d7a21640554a3b9a42333a42cc5e119d617d466b85c504b21a2466c879b1cca1ec46df8ce50d4e09b23fecccf20723a323f8c1b9034e06946678cd12202238231bc4010ffa21643f88e5b100e0d8c74f832500260c9c1e5863719bd1ff635184010cfd18de20e807f0d4610049a28ad70a4a18a466881af035a3374667863719ae174c33d8f1103dd18de02c825b01550f6e51d8cba865b003435180bb080201543b48e830fae19f41958327065a003405d840100aa321c644865307b61ff4401884f10ee18dc11c826aa74f0d8c9d2cdb30fcd4e8e419867ea7431a8c2e484012742216433f53a18d4617241c288490c214e7e3d687f10cfd475e51d8cda9ee31f9c3ab9025000e01926d9c84b0c2128ee05d83871aa2335c351840119aa00dc032874f0eae1fc43da8269046a08dc66c8df10c5219f23d7c6a30176081c66b8cd50ba642bc73287b104d90d761ae812f0252129400d8ce707161cce6d88cba86bb01cc02c87331976054c0a78ce719a60e0c1c481a519ca33ac20b8209205e33541038cdb19b208dc66b80b71d6a1e6c1ae87ac8e67017c1c58381071a339c66f8ceb02a23dc406780d10e663d9210dc1d90436440c670421b83b2335411b81ef1c421714155900319c618b410d8e430f5e28ec6728db3005e3ae475a8cd294771a8c51d5157880a0dc41b98487096a12a42e28ce919ce06dc33f90451062216a744c5d3064e103c1b44b05890e12d48ab8ce9088e10440db8e889393101405a86a31e6a01a21eac71f07a9138627084ed89da2c1427784e91391398e4d18abb05ae2efa72ec66923ad2ace5c883071565345e253849f0dcd12ce25684b31c2128ee05d8e5c93db02c473149e7979a285c0708aca92ff12e437349798e1e12fa4b6c96d12f227b406f89e692f3036c06e8a3a92db25fc4b680e112f12e46185830514ad0f56390872317210f4e2a183f0879b0f3468b83d319c90f361ea83cd19c53b6e05a8edb13e54e6e0d3848d02394e462008575070610ea98fc5611e8d4b2e09285049443013408549f3879a4c7a4b9c9731442037c4f952698a3a05fa1f6c3ed136d41fe069817a87c70f8c28d9344926341a446146bd9262181435e907f0b421a1c382939b0bf11af6498860520fe168434387050d7a17e2914c8c30caa24aa912c453244941fe93493908a2f114428b495d81fe257245bc8b7118525762a0907e92af03c483f4931a72224c4306890a92031c8c38f890092a7254c26684df12b9254e4a984d312ad33f6218857c99f311342668468919719ac91448b980f201ec0cd88b9119633e245bc8b71256246c48788fd19df085c03f807900fa01ec0418cfd19de0ea40b48900a45314fc1a892ca91ff1c8439188fe9147228c16b88d49c070ea43298e030a291af691486650d821b0c77583e70d794e7629c8fb0a737028c01586871cea0dc2854c07f00fa42a29ccc6df0dc617e2108c1fd04214e5e3288d3712d14e5604183dca7271c0c38d53918c0a24f449c51398dbe44e27f7c2890601240e03e807b1fdd232e4658967042e240a9c7c45b0a5d3f263358fc8a71b00c40178292a71719ac2dd50e38a7e0d448718fdca7131c7c32988568ab30ed42ac8526a70f19b484a5385844a4e0e04782489da715947695381861e215a9bfc6031bae19129bec20302b94dee2b981ab03894de62118f22a6ef14942b5537583aa07ca9b9c74f00c10fae1f58f94a6e315a47a3536f944a037c4fb536d825200b4100536b8d1a1b0a70ec0bb1c394da62978f8109894d9e2518dd6a6cb146c396536385964a44843812aa3cb0c748f2536183c208b29afc671062502560248094a6bb19b42de52dd8a7e0d4423e5187a30e00ca30cc6870c32199496e86c0a6b71c1434785faa35318248d4535994da2fb410b8b6ca6af39e473d51bb88aa0a240bc91baa6ab114c856c70f024a13026f7c6f30a8e37ba1a4c5310a7a05f2048c329075a42b41a44043808602427e6c4531f994d4e695853909e2013423e4df7915211346fb4cf588a233d29a8c12502c11a0e2d48682a69f1adc4a151518cd6170a719c0c7019614a26bcc5410905359e03e82591cd5133e63389e1099e316a6b2c5cf1f3d354e2e78e329aa3103c8a84d4f8d36109439d4d2d84b208ca1bbc41506ed346e31291369a2307f41064cfb8dd6215a679ccf31aa235942e98d7899e733cc6a785c91aa533ce2e785cb1acd062e2e785d31a350616679818b030a33ea679ccf3031a34b20c3cd09030e34429a6c03700c54d2e3c887b286bb01541ae883ea6930784115534785ee3da29a2c41d21454d0e2dc872ca6831ed4132533f83c237ca73cce7904c94cee39683e926754cf63c881c4a6771af4221533981a204c2930c41324c1387670e9022a053075c11b9028a66f336c3d3ccd50f4e336270fc075046e387a4b7c0cd0255050614f8141031a25ba99ac41b066e0de286ec5cb215e1e944268610a173173c85c83629f3f3e7c86e8362a667) (ReplayFast.packedGroup 6 0x103c6748ce319da188403f9092912f0aac780837706e2337c2e2870d067600e415d913319ad0b060a982c08c43027409081330556188466e8cc719a60c643e887531cca225a663c0591b76331c6734621881a103c9df8ce8858304940a7921119ca188466e82b905824f2c670840f1e0a097c67653cb867636b2908c12508020ffc6708dd719c5331e04c83fd0716101c2078ce319da01fc055825919b207640f68e2900d1188666981250242016409982ab013a0ff4673802519c2101c206840f19c633a4676807f0156097412c825319ae336466d81d9198e1e8c0c190f319a100966d6911306ee0094625862124bd36ee0a88dba9ed739ec66a48ef86c6173c7b547479d92337c0ad85872422338475793cb19ca0dec200832700aa015c6e18019003633546dd8fc5199e33ac72c8209040e33b466d8cd71dfa4ee405d82b319ba0b141b088ef03661d1a9e5c8d71e2e36f2908d01f094644f428643db80aa0ffc03b80b907b60e0c7a98ce719d2082466d93c90fc6399490853c9834e06946678cd102a612944b743db817201541ff80770412336c1ed880b0fc606a40d581a7034a33746748ccf19a203349e29391278f339c0a98dbaa78b1a8c9df53c3857a335a1edc3ff1cb623e424380b900aa01dc1ed8ce9035615cc24a8489013e333c673883102a625bc66885130aa14efe39a8cec87b7335473283daa4230ffc03b8cd524224efc6705211a03e17142f49210a77f33541edc20707b6335c67692e927771cd466e4f53a762334c2b981ab00ee0e1467580b9080201541038cd519ae0754661809f06be3d4a88ec1d50802015405d8425083e33a46718077223a334c0d58573107e1f8c3c688071cb64eec1bd8cdf1c8a04cc0e253bb880210d447c83d1092a122472293b3999e4e6e0a98ce6a23b01dc2008055276244743f38e5b1c4e1f8c0f681b503620aac6678f8519a1447619593bf06c6173c67550eda762015466d80bb006e01943a78e391c7643b466b81d5220207b467682ab084a107c6748ce3209623e40da81b1090e333c8108cd0a1db4ec466d80bb006e01943ac880d0e9e38e41fe90ed0b8a475c6768425083e33a4671807711f2121c24a8489199e339c0a8936d12de0af46688cdd035e1d8a876c3fd01763a14671841f19da1a8c31bc6370875435601b8d2e9e2304c46674f05881a3c446744e4b9e0a335c09f8e4b00b61f943f485e50eb203049cd811b023a33446698003012e06cc0da807b00c233746748cbb04b6081c7708efd19d6373c6724e4b9e0a335c09f8e4b197602cc1c58e7b0e9e1dac08d811d002202741b04e4b827e4354200838301760d840068e4b19a6081c2678ceaa1ab33941be840f081a33b4674825d1e210df6263837d19be011c1038ceb071223e41b08ce3064a43b2782c13f056643540ea911b19da44743d087a51c7617943f4874f01824e6c08d811d19a2334c0088003012e06cc0da807b06c2018466e8ce9276232ec12f8ee119c939663388f051cb2333c9d98133277a435620785d3056607c43d087a50bca1fa486a811aa767391466f8f0519aa4ef475cce890ba61f9c71390ae9cb333b4782814f1c8a337c6d88cd50036081c75c8cd705563a2472c911a9e0b121c7828495277633a4104841719b64ecc67253c18412336a9dfc32b080e23e41b193b919da174c9dec20719ad4ee624393b927763c167828ccea777121c246849519ce33a40ad8ec90b0e3abc2b585070a823faa782c14f1e0a04aa9dcc487084a33a4244849519ce333c0ad812b0036370a7e2c3272762100435e8dcf0082336c05d86a7274e173c66b825d276a107c67189f31f8a44629dac057015542e605a80648083133c6738ec919be0c9c9d8840119aa010485c8f6b8406335a6e7c4cf19ce3b2466f83271b9d133e2678cdf064e3daa6e7cced0d3e4e92267c6bd00ae3dac00680130656338c26793b5083e373c2e7909399ae3db612e80aa9b9f4ec402b840106ce121c2468489199e33a40a7896f2126373c77e8cd104ba336c66e81af19ae02ec66144cf9ed60cac67184c70c0a4ec4200835b19da4e842e48cdb0e263db41b38487091a12246678ce9029e04bc09583e32726080c068847f0bfa133a7b6c69f0b921f9c4258f6c9ed74ec49dc8ced0b92409434f87e710963daa9dcd3b108024ed41b183610b9e121c246848919ae333c674825d029e109484953b58d7a015c3f38e27276a396c40587e71c4e4ec4200842519d215bc9db8cdb19aa080c66b85cf215d4ede05d86a708754ed6055825904ba336466b81d90b9e07ba9d9d3a107b633aa9d8c38707060dec65d87af99ce3b2466f43db8f5e0f6a134c23704d118de1c3840f10de3a141b3832d19c6153431b8ce887eb0ff420a8413082e10646708ce319d233b41018cdb07ea081c67543f58656172435093a51c8a3b24099815319a6333c0d580b7092a0fd444453a58b92337c1bf93a520494ebe2e4832b0c5a0b9c74b87f5092a122472d8ccf19ce40941bf838d19be32ec0a98e44a75b08242fe50d780ea435a821c14325c21e4471581c1199e060c9b982af19ba4eb403a807319b233440669042a75b20fc661874f000a44329d5c07500ee33646718413205d4dce0f888991c7600049b953a98ba6103c72d8e6506c649860099102a20302ec1c38d509eab))))) (q (q (q (ReplayFast.packedGroup 6 0x39ac20f8ce519c6010466d80bb0d4e27ca007ccd705b633ac2e782df19ce3b2466f837f064e1d1c674840d06c61f9c71387e50bca0acc0f9800f11bd0b7e21c8cd705b633ac35e80570c1e337c1ca84cf19ca10642a48ce1064e0b7c66c902f04b233747518f2319d2333c20682b51aa50b7e66b82db19d6152467085cf099e33943078cdf072a0b7c3cd87a50fd244b42448f3919d1133e21c82db19d61af402b84cf19c2108c4e68cd9015610e466b82db19d6097c1298cdd19b602ec35382af04da379c710454988720b6c30785491b62007c5718f428a93335c2a484388c1f0b6c6758e450e26335c0a78ccf0566131c38e860f19c2173c1c4848d184e2cdc60b91391c1d183e21c8e4519ae15264e682df19b110e666b82db19d61af402b8ced0b9610e4764804719ce3914099814f199e0acc2a4913307360e243d08ce519c217946dc9113082a0cbc38585b7090e1b84371811b017a445a2a4c2db19d610e47648ce70e26335c67685cb19aa42bc3d2884d0c2510e616d8ceb19ae33b466f85490c1e339c1ca84388c1f33b42a48cdf05b633ac66b85cb02b6335421c90af06fe0e443d28ce119ca213420a85910c1e110438890da8a93337c16d8ceb19ae172c34e869f0d42339466d8cd5215e1e943f4884d0a92339c3a3859119d236d42088ce106fe0c9c4774549872a122e38986128873437466a42df83b20b6c6758133029e333c15981ed0f421efc6c542db85b633842a482df19b90b6e9de8cd503d610e466e820919b60abc97487a11cca17943df87b1091633b44e6911119b2007c11b8db11b8609940a78ce7226a0b6c667448b99aa10e466e92e91cca1ec43d087bf0bca082466d82af03d6408c672848b199e1e6416d8ce68917335421c8cdd25d239943d8820919b6408c67284150f4220c40a78f071b62007c58242db99ba043c09f81b3058a0b6c08e848b1b0a162467442df840e0b7c66b45499cb233b430a8cd70412335466d8549083244746724615a772096c02b8203040e335466d8ceb0d7a21240558ce10c2a106467287af9f8a133c3d746158d7a015c6768dcf0b921a846728ea31b86104c6748ce719c61c4c1c4848911f2484c30a53b984b6015c00c804719aa337c101820719b633ac4248ce1064e3f1467293a39cd633b435093a49093015c35e825b01561054672842319da1a7c20d8ce3084233a41fe86050406336c36280bb1092339c7648cdf07e60f441c88bfc90931c4c1cd856f0876185e40588490c2d3bee77d811c887310e42a453379d920824571514ba006338a792c3991acf0dcc1978cde8f3306cc3cc8cbb016604ec7928e528f3306cc0ad8ec91b62337c66a801f0f321f4418c47999c9239943ee87992236121c66b8dd71b5a081c6718ce519d60ca488c479980ba06cc028811d212e04ec0048003001e32ec66a8d670fa21f543cc8e652236335c1018cdb03ce08dc66c8cbd07fa10543b380bb19c9359e0d983189abf123409f811c939b108c463c05700fa452a16fccd525d239943d8879d1c86082466d81d51cb233b416f8cd904b201f402b8d6719ca447405542df9cb233543028c87191208dc81389cd04ce099416f865101760c4a2a4ccd503aa07ac02b902f19b2082466d8245274608dc0f6879d0f42390c2f289cd05ba15246708e5919da097c05593b900f600646af88c719a236c409293368a93015c8178cd919aa082466d81d503d64e8c0f6879d1c86409c9f08ced0c5a338c30e900288734ef420d841508420ff402b93e119da4f0466a81d503d6014c671807719d2339405d86a327c6337c1e893a303da1e743d28e650fe620343f183ab0a9210e29f1ccd503aa07ac722814f2746333c0f68e2721394f8612f9111084600ac0554ed18d7a173c2e58ce11da233b29d1c2ab19ae0acc036c06d199d40de67686a3080a02ec2e280a9090e40dc66780510366460466b825519b24e8c82a51818366014415a90cd0fc63984732800f03e54336004800b2199455e35180bb04b6095c66b8cd919aa1e6c6f38268a06f0db48ab4e57849e094466b8cdd03b20ad46f4c1f30ee20302399c6a323011a4667680a9080a103c208840b19ca33846748ce306da1a442d48683206e155c22346918aca331209ecccf036a33a40d68cd10b8a121c0ec8ce7027a33741288cdb04be33b438584c10d2237a4671862d1cae335209ec1b3056a07cc3d085e5023a04f409987328d23085434888cea69b171467380471976335481c80b5073a4d343a78e3b27c2336412a90af19ad4f8666a85c527a207ec66b53df8d3a1a8c2238ce4a7bb069c0d493db999e4f6615e8cdca7af12549eac73519d14f4e15e8131251f033c94753d183ae07ba714ce2900c94f3e0948cce9e23121c24a8f10a79b06d40d881ab199e33446698f8521da32ea9e5c13b02394cde0608ccea5c712d46744aed88062bb2950ce2b19ad48463148232a26b339405d93c0a2670acc0f841198022004c08c877103dd424e3f287e70bca389c08c800f03dd3e2e40588071c924a82470cf8b11c13c161c3838b19ca16146734dbb835220fa663c0750fc5225e34d8629266d18861608cbb01320ff4092813305561884672840107fe10146708ce319da3c0499a8cdf0b8a17d4971913519ad18861608cbb01320ff409280590266225c670840d080e) (ReplayFast.packedGroup 6 0x336c05b86b519da103c66a869d00aa015c1d58cd7197a33643a3c075046e09aa1d5c6bf19b61ad467683ab19a91d1620b818b19ce1614223805719d61af4055874504e6336a3a2cceb0e8a105c0c58ce70b0a111c46b866704c21b0a3a2c057082e1af40c58ce70b0a3ecc223418b882e043c670800f19a6015c3a28ceb0d7a0e24055818b19b602dc3a3873504ba096466e8cd719b206a42e7879b0f4239943c887b1038a09b42b686148e8f33ac6708ced0b92336c02b86bd0156083465e81fb19b2091466a823714ed062e02b841719d61af40558ce11d22094c66b818b0bfa2eaa3a2d3c119aa105c0878ce1001e334c05b820719ae0eac67687350d6a337422381a925d215b43a243ab801e334c0ea80b700ae440c3d08e650f221ec4894826d19b24f7c817856d19ba06a40e2410f801e1d1c00f832f066e043c67583ab1b621e040af878519cd0eae1048cdb001e334c05b833719c601dc1978cdf067200bc67283f3079a0ffc3cb8ce70aea0e3c21a893b1012201c3f9883f0756069c0d28511199e334477b84b5026240ac0c04797801e334c05b901f279217842f48ced19ae1a8c0298e7e821f1d1c19b8ce300ee0cbc66f8325005610840078cd300ae043c67283f3079a02d41ff83910f2e407c9e485c50f323a4474a8cd721ae33623ccc93b19ca02d466d86a71cfd1e5e6728391016a003c6698ce70aea10d440587dd22163352087c747066e0cbc3c08ce7021e333c3c2c4b50049043e3a3832f066e1e0400f8db1001e043c0af47818842128c2c288d70ad636d4333853507f11d1e210805725321d1c66b85e919d61af498d4747801e334c2108371096a333c0d38487253217141598efa8cf30ad477d40b99c4e449205ac0b5017219e2020c04119a91d1699e87a08e3b10346708411081233b4671833722211a960f082328cff02dc059867999a6003c65d46158d3a111a308ccdf1b723382307c13b1975173601b8cd48b8f20c43f245498276333a267c14319a5125e207841108163384248cce926ce338a21cc49506cd10de2088207040633ac66d86a1016e4b9c84e43f58d4209b21e7cf0119bd0e5602e86bd015640bc12d825119b2335c66d807503b23b44059867919850c5e1fe867e85c3108c1bc42df9dfa33a216dcceb0406335465d824f0d7a016c05582d9806e0e7c85c875710960b64676869f0b92184216cc401006e0e7c85c8759101a1d3c3a28e39016a093c20f842519c633a474288f90912125424785c50b9a171c2438ce7199e0b6421b8895079e334c0a882da85b3171401b839f21721d543c8874f0e8a093c35282db02a20b6466942db990e3224095936d12de02f415e8cd1213e0b8466e42d9816a0b6a133c25d0852081c10285e31976336c67f8cd5006e099c670838721721d3c3aa8e690f220b64876842519a633a416dc14326f50b6666d825d0d3618a48138cd900b632f2133c0370bc610a42118db704ce337c314839321721d3c73487d9204e33644a18ce3079a0ffc19483ac8537081466d426784ba0866211869a83cf337c19393a483af080c1038cdb274233aa0e0c385276d053e66d811d841233aa020c04119ca030e02a800f19a6069c09b840101720ac4061811d0ee639243ea87c10f1e331c16c81c10536053c039809e829f06443c087c31a9a0c5a08ec00f19a6069c02a81170012027a061c00f19a602e42008137034e321c64485e50f221efc08e81171c7a070416c8495092e124405e8011018640b40c1830d19d243cc0c88ce30f0a1e2c1ed885f0e5233ac2e386a5070a4e9a09fc2b103aa07b43d08e650bca1f8c036c009022d0106158800f19a6069c0208cd703aa1e7c0f640418562003c6698311021e010466f8203040e336c09f806d03be4adc521823719b2095489b822c827f02dc1588137034e08d41228eb5042a1ec43d687b31c921ef46f187911c7a0b6418a81c105363ea2036c0b7034e015489b85bd1be219941f48cd908860ff470f404185620c440878041256e081c60840419632081c1bf8cea801f0b6c675800f0082338466a87af19ca053c0368ce707ea16448a8844081770ac4667406d801e33540a78cdf0082338409f82db19d61ebc672861519ba1af402b806d056202ea0a7c00f0406336c66a804119c2185466e8ec91c8a339c0a78ccf05621234725413f8082338416d8ceb001e33543d78ce50c2a1af402b81f91d4633a409f8ec91c8a339c9c9920107121c4c2448c16827f003c0fc804119c20b6c6758cd50f5e33941018cdb0d7a015c66f8327274502ee0d9848d1abe392c3ba8cdb0fd2093c83a8ea319d1010600780410406336a020c2db19d61af40078041017633b40a78e450c2a3374350813f19d633b4350826119be0ff42108415083633a467286c519c60fcc1e681b7072201dc4a68732827f003c66a861519ba0b6c67586bd00ae02ac65e81f919b23e1411b81d719a2099c3d48218817709749bc4041801e185466e8ccf036601043dd82b10f9d0106007861519ba0b6c675820319b60ac43cc8ce7027e362a007ccd708720b7c673800f19c227346e18cd9003e00d466a81d91e8617143cd879d0f2e079c11b933719b5003e16f8ce70e8e33a47648cdf0872335c16d8ceb0d7a015c2e7837f064e10341b187e71cb6389c405879b19b209640078ccf1e46)) (q (ReplayFast.packedGroup 6 0x108420b800f19da33846728cbb0ba64ec43a041bf87fa02cc66b8053019a3344039801b013e1d9c3f187690efa389c72d8777037e33b40e5841b0826338467285d324c20d723dec66f23410d761fe836310de0e0c65d939b1b61072e0668cd100e60ff40598cd700a6027c3be87690eee06fc67687e31cb61d9c713801319ba02f400d802d19c63f5c11982dd213e33a4210841719c233942e9832b1d0a0d8c65d835d024236c20dfc3fd017a00b42118425083e33846748ce30a26427c1958808802702cc66b8053019a334403980cf017a00b418881af002605bc0e5877d10920ff42118425083e1da46708ce919c61ddc289909f06560ba40df83b08ecb06bc05e802f03b20ba486b879b02e2101c3ce851119c6390c1e48629043918fe17087bd12fd17be25a82e08397004c0b780cd19a206bc0598cd700a601cc06880cf005e027c0e58ce90bde10041ff8ce119c612d42f893348bdf00bc06780d10026033466881af00e602cc66b805302de027c0138021039633a42e3cea319c9154631e82c38e5e1b9a0e5c40d19c217c47a1416f8042009c05a80ab08323392009c0cd19a206bc18880b319ae033c05e8021004e00b46768013016a02ac6728415082e104c6708ce919c6174c28982c30912339c0b7885b0fee4cac17381bf8c5217bc66c416f816a339420b8ce90826338c28980990efa20c40b78551030615b40df81cb19a50b0e82985c7111d004e67680cd19a206bc0598cd700a601cc31f87dd0ece027c3f18e271062396c161848711de33842e9836900261d92477c487019a33440d7802f096a12a46748ce7208a3d3c67242c3819a334403981af0166335c02987dd0ece20cc01788ef19d20b0c2e9837519c10b0e9958629058523be0598cd7019a334403981af0fba00bc79e88d799c2174c88747dd819e0334208840f081633a46708ce319924cd231fc7050c7d0b0e0668cd1062202cc66b80cf005a17bc66c82af058518fe06880cf1a0d17be17e8232858744946c187a0816702cc15e82c30042009c2f780b50156339420c84170e7d17be2f78ce100aa033466880b3057a33740d780cf01a20b0c37382ab00e61f7467688d719ca10043b387d5035e00b4765831519b20b7431f8d2c91af033466880b305560af466e85ef19c21f7467687e18042009c73547dd80aa06bc039840f0ece1f540d783188e87103c0eb8cbb23ae0e1c10287430b9233aa2f7c0b3057a033c06882c30dce049c01785ef05c20de4210873e81670344067802d040202cc67087bb8bde17dc37340b381a2033c01682010bda33b42e280cd19a20d6c4248785197602cc3dd81b119d2107420b8ce319ca1f748eb40b3881e02f401680b50166339466d8413082e08146718ce919d60cac289838d06c64ebc3f08cd90ef21fcc84f880987620b7490847bb8bda1e1465d8ced081e015403987bb10111e16676840f00aa0d6c039800f0f0a081c6698cdb19d6069405b876710bf1ed41fa484980424242404c5cd1c351eee2f68ced081e17140398133025e1c2c37385df19d60e343a181b119d212943dd47dd99c208042e28785040a335465d90d519d51f6e01080271d491f3e3388fd68f830e1c7a98cba8be70a3406682bd05f917b62f685f28f7f1cdc36d86448f7b107c31e904c8f77051c67347b3928633622d6c1330255077e2d684b319d207740ef8d1719ce076c018837319da336420d8ce30c9a18b43d9820719751ece2b7839d1cea30822d6c03106e90c5e2e581ef0f4a1f5c18b41f38b5a17143388031005a02d40f98ccf026204a484c836f0e1604cc0f08e110b6e336466a8cd7041232ec3dd93d083e717140f981f719ad07ce3d98029004607cc03a807719b2338c126841b01551eee71d874f1cf507ce0288405016a074c3f18e65056607ca3d9c029004606d40d98ce919ba10848ad47af892a174c6f4454f80a2014c9e18cce871f336475e8cdc8713003c6698ce70aea10a42a281ab0b32100c05a8389066e400c88885c50bea33ac66b839b128a43e21c4c4290846338c1c48cd70bea0dcc1978cdf07e60f441c78bfa871301dc20180b500a643e482585c5100e0dcc1978cdf07a20e3c21a411d8846094c9da86bd02390d9e35e8cea80db02dc0d381d503de1e743d08e270fb620c40368ce9080642742b990d700ee336467186411bae331424385110a9d01b621184a3203e4d9c77383710bc2338c66f8325223233aa008ccd703aa338488187a10f4a399471385e50fd200440368ce9091212549d9406d99ae33840ea91030f421794732840f0266014c0078cd30316339405a814f19ce054c9e48ccf0fc60acc036414f816a335c67081d522061e94406800f19a64e44351869f029d004620785d30266014c0078cd306d20d9c0068011071233a40c58ce5016a0e0c3b393c919cd0e26099800f19a606ac87787e3199e02dc0a98cdb19ce08241c48cea8f53094c735479f99ae17140078cbb0716103c0a38799215e33523ccc7a51c761fa43a78363000e019a3cbc1511cbd1e1610482030bf91e0667582d919a90eae1d58745840a335a1d5c2091976171420080b500aa174c676842504a61a6c39a862919ba0eac74a80ab19b201ec0ec8e3519a10eae02c8ccf036638aa0c5c10f19c2003c66984170316339c9e48585088e1d140078cd30d7e) (q (ReplayFast.packedGroup 6 0x1ea47518201082633b467482ab040a338c67585c91bbd027e0b68013199e027c12a825b19b2337415885f6813f0b8c67680730026333c0d6805102ce02dc0b6809f0bca046c67080bd005a0804155828d0e86398446f80d719ca121c2468ce908c6339c20b85850ad50b8e0398013199e06b40288167016e05b404f85e5257a046c67080bd005a097410082ab051a237c6748735059105b608d8ce10042009c1fe840f1eda33b205bc167016e096c0b68013199e06b4039811b19c201441718ced0f0a103c65d883f19aa1d3c09d8e7a85c70b8c67280b704b61f82171c167016e096c0b685c50026333c0d680730236338402884010e861da467687e90bc633ac1c2843927a905b608d80130cfe05bc66d820505c502de2f78ceb016e19fc14d40b78026333c2e28cdd0bde33ac2f18ced0176014408d8ce1081e06b40398767106617dc66c816d05ba02dc8b4416d823633840098ccf00e606b405e8e61091a339c24a8ce91c8204cc02887610ef239c40b68cd303063aba2fbc11b19c2004c6678073035a02f4730848d19ce12546748e41026601443b087791e360ba40c18e711d5e334a2f7ccdd02ce046c0098021004e1814171825d1e2a004c08d81670c0a0b8c12e816f199e06b40398ce100a202f40108027013e179405d88df1b9a33a2171d2bd273217e437080d682370b8c08d8cd70bea07ec2fb8021004e17ba2f8c41519c917be39b84210155175600982b3199d144e128825719b6336433f90d68237004c66782b302350ec666e902f19b10bae0098ccf0042009c17542e3805e0b8c1b942eb9e32337474882b519ad0b8e08d82ab0026333c01680a90402066e1598cd68237046c2108ce90026333c1fe81b5082a339405a80bd0836338c03b8e410266006c6d8860e8237004c667802f00360dc41b984870b8a0b8c672811b1976003c3ed8cd31b62069c0fd81331df6335a08dc19b19b600bc1b8845f090e0dcc0098ccf017a046c2518ce9036a047c2f2813b0cfe17140098ccf25c2335c3dd85f501a633b4668841112b5046e0cd8cdb0cfe00bc1b985c506e2117c6f0801319ce12fc81c811b0bca1d549708cd70bd233ac1d0806885c700bc1b88013199e0b8c67484a319ce0d7465d82eb0336336a1aec00f021e04e466942eb805e0dc41718ce90946339c009811b0bca40e41ce875504350b8e05a802f06e617141b8845f090e004c66780bd036a100c7308073219a334466b80d30f75086e33f806883974c3400281ec8237004c66780bd090e128c81c811a835f2b5c44c419b8026333c05e802f1092093c128824d19ae337466c837106e6121c2e29097019f1dc489240bb802602ea060c20106f20aac24380c0819b1dec73281d9056a07b2009c0bd005e033406780d119a201cc00981af033633b4129825f04b2097466d8cdd19b2335c33f82e900a6086c0e58ce10bde33a431f8ce3213e102471b41cb8026066c676825d19ae097c66e825919b23a3c009819b19da097466b8053019a334412f8cdd04b2336417481d904a6336c33f81af015201cc05e802f0f3a399472187790fc608740b884070c52072a10dc013033633b412e8cd704b233640ec825319b619fc12f8cdd0152033466880d1019e17142f88ce10eca1dfc0f7419b8026066c66d8251049a093c66e8cd919ae086c3ce82e30b8a0abc89242e384361e74009819b19b6093c66b825119ba093466c82e319c20abc44642e3802602a4759421b819a3344009819b19b6094466e824d19b20ba41278cd703b206bc05480bd005e390c3bc821d02e218a431681cb8a220f24671419b819a3344009819b19ae096c66e825519b20ba433f902919a9066e0d78013015203346688073005e066c674841103963384784867f21ae336412b910f19b9072e33f85d321f233520dfc75f0ec617140ddc0391acd066e01781bb080a103c672819b19c106ee029867f035e004c0668cd100e60344067802f0ece389c0dd8cdd035e03346688073002602a40178eed11ad06ee054825719b2076410d9103197606ec67041af802602a40668cd101a2033c0178021004e025c04e81b1034a06bc6748cd319ba3bf4007915b04b633b465d8cdb19ae06ec6708d5122020e2c672879719cd06ee1ca84b519d617741bc419b896a36b205bc6290d0102ce9d88d511975004e0138021015602cc66b80b7037e33640ec83fd00a60334668807301a2004c67084210836108c674852f19c633b40d885130c5a1d9c6618fd71c4e172c7108ceb0552189c57d82d318e1004e0098ce50166335c05b81bf19b207641fe8053019a334403980bd190e32240cd8ced084a107c6748ce30362144c3e0832b013e1f8c3b48cc30efa396c3bb85d10baa427c47c83b105c60bac247862b1b41066e0ec83fd019a334400d91030ba61e9486b87e903620d74674832b083a338a009c0b7037e33641fe801319ba02cc66b80cd19a2009c20a8f0b082e33846768ce90ba606c486b40b78166335c0668cd101a202d40b78ce519da105420b841319c233a42978ce30ba6144c05b8cbb0162334c3cb8ce707161e7c60d40b799a202d4672841319c6105c6748513082a33b40078cd3033602dc66d93ad001e334c66b80b519ca105467085d3145206ec4ea801119a906fe1fe80b319ae033466881bf036206946748cd3084a) (ReplayFast.packedGroup 6 0x2f404b80b50cfe339466d82eb04a6093408f8ced19b21dcc2e980b882db018c0008cd70026333c05e825f04b2337466c81b3056a3a72067c0630002335c05b8ce9013e33440098ccf017a14946718077019e05b4676825f19ba06cc745416d819e027c66880b719d21494671851100c6000466b811b19c2004c66785d323023a5c66e862d04ae3362067c0a900c602dc6748013199e02f404b80b50cfe339466d82eb04a6093408f8ced19b21db43f980ce80c7000466b80b719d2046c6708013199e121c2468ce700c602d433f80bb19ca336c054858505d6094c126856b19da33642e991250c02033a031c11b19c2004c667848d19ce121c0008cd7016e33a404f8cd10042009c03181a70366334c66e800f0e6a32ec676816d1d4633949d88d5082db161c054856b02ea073a031c013199e000466b82b300c6337405b8ce902da4efa031c013199e000466b8051056a018c0b68ced02e21f8c732911b19a905b60008cd7023633842e98899023633840008cd70ba619c405b8ce9013e3344017807500ee249466c8ce3083a14941e486432345018e0008cd7016e33a404f8cd10236338401780a900c601d403b8cd919c6096429283c919da190c2e991a31249018e0008cd70026333c02887e31cca018c67682591c423362031c11b19c2174c0f84001816e33a4000825519b209746768075049e336c33f8013199e014412d8cdd03661da43bb80cf107e1e343b387d5015202f40318cd30a2606cc243856b0ada071408a8318819f027c668811b19c2144429282e719c5018e000825519b201d41278cdb0cfe004c667805104b633740d987690eee097467680a9016e33a404f8cd1023633840678487091a339c2c380630ad6338c28882e6819f003c65d8001049e336c33f8013199e096c66e81b304aa336403a825d015202dc674809f19a202f46f2813320723abc2c381751bb5000605b8ce9013e334406a80d30026333c05e802d017600040678ced0bda05c410082ab1cc206cc9dd40cf819e05bc65d811b19c2008401391d7040a1e040554001819e02dc67480bb013e334408d8ce10026333c243848d19ce0004089816d19da05bc65d813519a6161c0318ce300ee1d0a0b6c013016e33a404f8cd101aa034c01685ed04021cd40b64001819e02dc67480bb013e334406a80d30026333c05e802d000232ec0078cd3034e05bc67685ed02e208041558e4082df046c0eb8ce08003046c6708013199e121c06780b719d202ec05e802d000205bc0d98cdd0e6a33b4067811b19c2475c10282da80c710749bb4001823633841c380b719d2027c668802f00ee00046718063083a14941e087590ad60f2c406856d086905be0288e410ed23a8415587e9000e08042e2886e819f02dc6748021004e171a05dc021004e02d42e340b7813e33442a280bb016e0aac01680cf19ae096c10080d501a617b484640b7819e335c05d825b0026333c0da811b19c2125404f8cd101aa034c05e802d11be1dd43f480b71cc201d403b800d19b2338c1b482f70b8a45a41008643057e1b9a05bc11b19c219fc0b780b719b6175467640bb819e335c08d8ce10042009c66e80bb02f202d433f8ce519b61ea41278ced016e17562e482e9840a33aa0bcccdd0236338405e8013199e02ec46f87750fd239240678cd7036a125404f8cd101a601440168e61198e003466c836904aa1714100816d8e120b22067c5d502da336c08d8ce102f233b42e980cf0026333c0da8495017a02dc8668e60819f046c6708013199e02f4126825119b2337415a80cf11bd05e60b68cdb0026333c0da811b19c2125404f8cd1017a094c0b781711bca39840bc813305560ad46698cdd064605cc0e44171813e3344017802d00ea01dc66c817119c505e60b68cdb04a605bc0098ccf036a046c6708495017a144a0b6c013199e06d408d8ce1092a02f433f816d1976003c66982e919da05e4289c1371bc905e6016807500ee336467181790c8234b2174c67f0026333c0da811b19c21254171c5d321bd05e604f8cd1023633840098ccf017a0b7417b8cdd056a237c75690b682db19fc0b64171883e19041198179079105b600980cd999e06d4715409f819a05b4676809f19ae004c66781ad004e094c0b78171276a38ac65d417182da33b40098ccf035a01cc08d8ce100a20ff420f842508321da46718ce919ca1fa419584950f820d82066c013199e027c66b82b319b6033401080271e2a336c0b88cdd0cfe05b46768013199e06b4039811b19c202f49eb8e6082e3033433f8013199e06b403980511ce600840138f14819b19fc0b68ced013e335c0098ccf035a046c67080bd005e02a412f825919ba336415a82e9019a17dc0b884070a22338c34a83c882db027c66b8013199e06b408d8ce10ba6103c17185ef19b619fc0b682b50a2633722f7c2e30152046c670809f19ae174c0098ccf035a02f4126825119b233740ec8e5705d20ad43d78487091a22340b68ce919ce1e7405a877919ca43d40b842e38236338404f8cd70ba6004c66782e3056602da171c013199e027c66b82b302db046c670840f0026333c0d68073013e335c2e98898816f046c6708013199e02f40108027016a02ac6728417082633a46ef8ce2813f046c6708013199e02f40108027005a02dc04f80b50cfe339466d824f1d22)))) (q (q (ReplayFast.packedGroup 6 0x15d49e38ce883a7003c66983db19c6000416d8cdf00ae011c95181d30662100402a82e51cb639941b0848702620aac10381ed19ad0b9605a80010f1e202c3f181c5086a25140998145079604ac7498ce685b7100402a80b500020dec19382db02a604ac24383611cb624243f142db86f6003c66983db19c6100402a80b519ce15d40a28207038a335c3c787930f1a4ea43da883f1f3e09b467680750b8a1a743d942cd99c2335c66a81d5059a33b48818e650f62408a166c261083e338c2128ce90f8201dc05a83fd0152447465d803721da1d8c15fc1ab19a50af61308ced083e338c2128ce90f820cac03b81d300aa02d41fe8001190e32240f581db19aa336411b82bd0e8e1d9c3f190f10d4e1eac72d902706c20d8c3178f110926123c24a8f99199e0b949ec42bd815209949e6429b99b61a9c21486050cfe108c20d8ced0d8a338c14d81db19aa40cc66c429b8836338c03b842119d2108c67686a707fa0804132892d1c39086e1cf821a84cb06d40db93da8437013c03b83fd0e661d8c1e88035065e37620b8c0c119d2100c05a8cd5006e05c4211841b19da338c1028ceb073e1a7c0328edb0e9e1d6466f876b101a0cbc21d856f19ce0dd424384a9093e129c6678e11036a080415593ca8183108406081719d2208141b340c1a03e339c1ce842100b6013c66d817106f212d42598ccf2072086c3a787530ed609940608cd100f602aa132c0b504b6095412e8cdd19b233b40d980751e4105c61978cdf00720cdc671901f19ce0e7421080b500ca3b6c3518ced04ba05c20a1ccdb03ea07e40a1867f04ca337414d822b046a4d5c66a429b82860aac33f82dd216e1f443a98f6a84cb050c9ee82ab0cfe000415e8ccf1ca61ed41328cd91ed61d3c3aa876b0f2238f44f690f719a109968948cd4839719fc00087531cca01a40e5813320720aac09441d7865e19fc9db843b19d61a8c8888cec82f3337c01c839d278a3b6c8a54175999e06cc3fe41718eb220343a787d907fe36dc66f83d100723b6c1948e9f075a1a7497f8cec82df0e2c1cb8610823f36e466f411b8b461702067c0370cfe35440328cd70e9e016c73490271aa2336465e8cd6817702ec6758cdb0d6a106408d816f019e02ac03e8cd9023e335c2f18d370d35047e0b786b50832047c3cd8e210b8a0acc34d8ccf1a6e3c8a08fc67f023d05be33f825f04b2097466e8cd919ae0abc710811f9cca1ec4690826482371ad420c844719b619fc2c2859119d2334c38e81ab023e335c029811b0b8a05bc0b8825f04b2337466c82af059a331a0b8c69b1a6e02aa0b7c05700b205b651d8cba823f336c33f805b04ba178c65e8896823719fc02990d7208633644638cba817733ac35a84190176171410485e30bc232ec66b8ce10886111c08c811b19ce16142c88ce919a61c740588143114e4cec66f411b8716051c08d8cdf07be338c203832b06c61fa43ac85cd00cd046e01c8327028e449c0338ccf0e9e016471c87a9013e0d8a08cc4430a76111a05dcceb08321ae435a80bb0886111c330858a817702ec067c05700b232ec0b09039114102ee35c8d370f51017e02c805f0cfe336c05a8ce50d7a02f43d48879017633b467087e70b920e3442580cf0916339a067c0b119a602d43cb8ce48133000424384890256054467340038d7a02d4672805f017a21e4670838d0132333c2a48003092a33a4751805b19ae173c159879903e1000e2a48ccf0d7a02d4672805f017a21e4670838d0132025c0018ce91d46016c66b85cf0232424c1b140038a92333c35e80b519ca017c05e887919c20e3404c8003017610e402d85cf19ad000e1c687e50fd217943ac90ef0006019a05eccbb0162334c33f8cdb016a339404c80010152094c127824d19da335c66c85cb0f361e943f480bd19c20e3403190510f320cac19384870266338c66f812b07be40e42c88440817b32ec33f8cdb049e335c1298ced0b96093466c879b0f4a21343d088310fa6094466e80b119a6033c06a815101790356000812b0252121c25a82ab19d20c6c44787a305ba144405940cf999e19fc66d824f19ae094c67685cb049a33643cd8e3b0e9e1e842f2825119ba02d46728097027619e47bd84870006019c1cc911319bd02f667387130742184a05dc0b519ca1af433f8cdb0f5233b443c80ab19c2104c031832b19c502e66d98756816f39a405c80b719b102e6205829b03b601f412d807704c219fc05c8d8f057a153c667883f035a334417b90190466198c12540b984b6016c71c80770b8a17a42ef85e719c201541958369107e0d8c24393d3199e22240d38ce919a64ec42e340b78c5a0a6c8138cd4816706046684063871a4092013ccbb013202740318027013f00040148019005601fc35e8ce319d6101c67085e12155018e02d92a0804f334c65d8f150027097412f8cd710e63372000c02f0236338404f8cd101a6035400083fd081e10342038ced19d2338c2928551079100060108027016e33a405c80011b9a33b2000c0b9016e33a4010809f19a23aac672811b19c2000466b85d30176018c0098ccf21be069c669800f016502e6031800119ae046c6708013199e033c05c816d19da174c8c08cdd04a2095c66d8cd922ae1e6c67287a50fd2414c7448ce31b5e337a05cc0a900c6000466b80b719d2046c6708013199e) (ReplayFast.packedGroup 6 0x961c687408023002465d805f0005003e35e800919761ea41298ce5015602d4211841f19c2338c2e68d2e801b4b8c6674009801233ac35e8057001a336c1018cd519ae009404b80b519ca1ea467685cb215e1e843e9800f10f2094466e82af0631003e0068cdb19aa080c66b800919d61af402b8025016a33943d48ced0b9642bc3d087d3012e003c00080111d2a4ed466c825119ba0abc3d1831519a20b740bd90b103010046670800d19b633541018cd7001233ac35e8057004a02d467287a919da172c85787a50fd20004209841719c633a48298889090e333c008812a804b002467586bd001a336c01293b507fa080c66b800f19a6015c0208ced0f5204742128ce519c233a41c285cf03563e7a020c00919d61af40068cdb004a4ed41fe820319ae014c66a800f19a6172c8578e6500821f8c0d58ce9082e4f242108ce5029e339a020cceb19ae172c3388077124a338c20d85fc804b003466d820319ae0024675800f19a6094c128824d19da337466c85cb0352435c2028411092e339416d8ce8801b0024675804119da1a8435e8057001a33940128415015619fc1308cd500a2335c65e81fb19b209141738075046e3d9c45f826b0cee29b2028c00919d61a840078cd30b9607540f78e650f624562020c00919d61af402b800d19ca009420a80ab04c209741064025801a339433f800919d61af40078cd300ae00046708041004a014467684190156097412c825f19ae336466e807503b21e6c0d48cc30f42101c206879119c633a40e1818321e639446684051804a33840068ce5001233ac0078cd30d42079c7228133031633a40d5805126960baa012c00d19ca3384020867f001233ac2b680250266391466f837f064e026c67683f50fbe409204dc00919d615b4020867f0d7a015c20c80ab04ba096466b8cd90f3639943d8861504d901060048ceb0d7a015c2e785c919ae33b412e8e6a804b33840128ccf001a33940048ceb0d7a015c04d804100ea01dc4928cd919c6104c0558cbd04b217f204dc40d031633a2020c00f19a6010466e80550cfe00246758dbb0f5a01441fa869d24a633b2020c00919d61af47858ced0b921a84207939f00a10096012804119b900960068ce504c2002410680572756002467586bd001e334c12d8ee1015633a420c843719d9003633f800919d61af40078cd300ae33540068ccf034e04dc04d8ce12742030c0128ced19ba15cc16f409b801233ac353867f001e334c04d81c50f261ed48ac409b801e334c2b9810f19d100961c28401038a1e549db400d801e334c0068cd7001233ac353800105ca009409493dd22b2074c3db8ce1101a10040e0402585ca003c6698cd5001233ac353867f0266054c673839b0e2600946708617272100960048ceb19ce0e6c214800f19a6043c6748599080606ac1c4894512823874676400d801233ac353800f19a600040068ccf05ca009467080510f6e20348598ce707364edc44a8ce9096a04c4160812a80db12a409540518cfe09b2012c401070a173c9db880b1cb63994781400d8cfe0024675800f19a6069c0068ce108020e146b2400d801a003c66981a700a6002467586a70cfe00940288ce71cfe0ffc201849080a300940078cd3034e014c0048ceb0d4e19fc1cd8aed06ba33a2012c00f19a6069c029867f001233ac03b809b0016338c19b841b004a339c1cd8139276e202c7c58e65090e3b740f7402580ee338c0078cd326ce400c2e28cd500da4232006c00f19a6069c0048ceb0ada15cc2ba8ce919ce003403b80730136338c668841d0a4a15ac24384a321c23382006c00f19a615cc67481a700a6002467586a70cfe04dc087826d19c23a043d64009801e334c0068ccf00a2069c0128ce5016a08241038cdb19ae335409b82b322361e847328e270bca1e443d8811705d609b4004842b0ecd00969e08605017633b40068ccf001e334c09b818b19d2104466a81a700a2015c33f820719ae0acc88d813f1cca33749d587e2801b18140128487001a339405d8cd519da0514673815309523914670820719be3ae466b41458c0a003467280bb19da00940d28ce908220b9c243800f19a605142b8820919b60bac3c6882d0aa50bae33f81c4834b003c669818b094a0692173c00f19a606ac67493c905b7062c0d2c14519cd0036012800f19a6000400681ab035206946748cdd19a212d425b8ce107b6338c20e87f10a4a0f040c082f521350096000812b05b63394007802519c2334c1ed8ce3001a334c0d581a519d2334420e88e126ed0b6e0128ce1000204c4160815319ce04cc302800f19a602ec66a8ced031633a40d585710912082466d867f038a00443c78e5b06f900960a98ce70266003c669810f19d206ac006802519c900369e082e5001e334c05a8429001a33840e9813302a6043c0e28ce90b321e3420182db1bae338c48e904a85b7003c6698133038a1e34416810f1ec633a20e9ccd3016a10a4000812b095212d46738ce90b32051420188af115638ba006c00f19a60f6c671800105b6337c02b80472546100402a80b5001a0e0c67381530256335425584a11c3e078466c400d801e334c1ed8ce305b6337c198804700fe100402a82e500ae02d400081d3001a0cb441f8ced0f1a201c20f81c5086a04cc1e5812b025217ac92183c085cb003c66980010ae6)) (q (ReplayFast.packedGroup 6 0x3352008c00f19ca000c0048cbb000200441c6838b0176339c676804104ca06ac0da8cd3199e054409440418cfe002465d804f1f3a1d3c66a8e7b0266397c2674011880e01dc0078ce500b6000c33f80091976004467580bb19da01042e687628083002465d800104ca06dc0da8cdd199e02dc094874f026601a2008c0030cfe002465d86bd01561064676885f1ee1003e02d80030cfe09840048cbb009e004467586bd0d4e02ac1fe800f053633849d08ced057a109420f820119d2338c13280771cfd003e0048cbb19d6000c33f8001008233842fa842108360dbc6768ce919c607f40fb8131001e086a020c5c507fa002465d839f00061a9c33f93a119da109420f8ce919c63a1472d87e910161d649db889500d215b4669813303a10046001801119c201042e285e319da01440048cbb0b9a014a028c6a30802002465d83870cfe1d3c3ac8e39101a18da020c01119c2000c1308cd5001232ec01b80530eae1ed48eb8ced0cfe099c34e826919b2363c02d800304c2002465d8cbd028643b46694011800619fc0048cbb009e00042f480c119aa33a401b8403002233b40ef86a30402019c155826519ce400c67180770ede02f470d40118bd2108c020400f836a333a001c05119ca336c008800f000633ac1028cd519ae017c3a78e3b215d017e0048cbb006e02d400090b91cf60e74099813b00da339a028ccdb000633ac35f8011082a02ec676805d1d2a336408c903f0796003c39683e107d2338c66f840b0c5a0ca41d687f910661a02008c00319d61d140018ceb00221afc0288ce1001232ec02f8ce3012e337c1c08ce1000633ac02880110d7e017c671809719be0c9c05d809919d9025e1ef844280bf33840018011017633b467586bf00a2002465d832b00be02c466980970133389466a4097801232ec1c584470b22339a02fc0770006004405d8ced19c2103c67586bf00a2003c0048cbb00021d041c5844719ce3c142c88ce919a606ac44c90df05563c42008c05119c2002465d8ce5016a0e1c02f8cd900fa3a440088cd680bf017c6718ce119ca000c6758745001e002465d8e850fce389c3cd405f99c23394200800919760e1c05a8051001e01fc748874119ad0046007800919763a5402c8ccf19aa0acc008405199c2003c00180a9014e028c67580091976081466a8cd7006e014467690af0f4a38ec3f4874f221a334c0298ce51d46104c6748ce31112414c04c8cce80a70e1c85c4051801232ec01b8001017610946728ce9016a3a6c1c38f1105560042007c003001232ec0078cd719aa014467085d319da02ec7bc8ce5046a014a028c051000633ac2e2809719ca40fc6dc900300bd025e02880091976000c6758cd5006e003c66b85c5016a025c1fe84210836108c6748ce319da02e466f832f06ea158c061839d19ce12a406640c380ee02d40048cbb00021d8c0da81b1036e333c6688cdd097212c40c082f51ec902e62148393079a3b6c19490b90ce61d3c3ec83ac812f002465d8cd5006e003c66b85c51b6e337c1c990b90e9e38ec9748cdd04a20102028c0091976000c6758cd5001e335c05c80a900a233940618277046a025c6708053870e014a04bcce5016a002465d8037084233a40878ce7012e03547158cce821f0e7402940d58836338c03b842119d20ff40048cbb009e000404b84a90b5a386a061c0b507fa002465d8cd5006e171402780010d3a1adc67685d319c2400c2108ce319d201dc0338ce7012e386c71580bd826601b60368cce8173003c66b85c5000633ac05c86b704e633b402085d319c102e605c8ce50e56002465d8cd5006e003c66b85c5017a338402e8db71d2a337c124839304ee42e4128838e817b02e4672872b001232ec0018ceb19aa00dc0078cd70b8a174c1c383ab19da42e46748f790e9e092471c8e95269e01646718ccf092a23e205cc00319d61afc08c4097835606d46698ccf0b1a429a033c39d0ade3cd485c40638c5a10a4205803907260f34048405f8cd60fe2029c1d5006e1d4485c404180ba010405540518b8a02ec67685d319c2105443c804180560dca007c2e90007002465d86bd000617140078cd700b63a4466a804119c2172467687a900a501061278009197605c42f8400f80061af42e585cf19da33841298c748007000c0048cbb00ba33841c689470006017402d80590c0a44e4774800e80234dd401b8e28801f000c02e805b001232ec670838d19ae01644768cce8007003c67686bd0c0a002465d80110006335c2fe80411d2a02ac66c80bd04a201d43cd8cdd0f42399471d87d310621d3c028806902660354667903903660ad424b81ae80a3002465d83990742337c6738ee7092e412467440038022003c67686bd001232ec0008e9100a233841c6809719ca104c671832b00c61fa43ac81fd19aa00dc02f80670006026e0998128812f02d402f8cd480a3093c35e800110f20dac6728051006a37640ff81f280a3002465d824f0d7a21e4672839f0d3e02e485c40118d7a002465d805119ae3a441278cd50022017c670887902e2339202fc009197600dc6978ce30826014e16c8ce480a3003c67686bd001232ec0208e950156336405e879b1c761d3c0288ce1081e0092028c00919763c940048cbb03760192020c6bd001232ec05483fd00220094670887919ca1a7c18b81d519a9) (q (ReplayFast.packedGroup 6 0x4d82013c01119ca004c0038ce10006003c66b8009197619fc027807521ae41543f185c510661d4c0128cdf065e400c7a18ce319da18b477c402580720e4c85c40118026001c670805d0006003c66b8009197619fc0278415002202ec35e80ab04b2336403a80250fc6435c3a985c51f1e047a012c011000e338402e841501761af4055825f004900460038ce1082a01740048cbb0006003c66b867f006e00948178cd900a217146dc8cdf007200443fa87531cca01840208e208023001c670841500a217141b9832506ee00446718ced00ba00dc012902f19b218b40138ceb00260eb41e584431dd61aec0298ce90356163c6694053896a16247f440518022338c676800719c2105402e8037004a40bc66c862d001e335c0ec801300021e6c3ce87a51c861fcc3eb821d0cf60b7434e844307960ebc288816b016500de0088ce300ee001c670841500260174001800f19ae19fc01b90d7006a0ec201bc003001e335c33f801119c601dc0048cbb009e004c0038ce1082a06fc2e28db906ee05bc66f8ce7007212a470d8ccf026604d472f8cd2806b004c001800f19ae002465d867f009e00046618899000a0aac15a8e1b0136333a013c01119c633b40038ce1082a004c001800f19ae002465d867f009e1a842e583951a52009666e81b3036e06a46678ce919a63bdc70c8dbe8023001c67090030b8a003c0038ce10006004466e8337082a004c66b867f1bae37842439181199e12d439f4011800e338419b8415002601740048cbb0006003c66b867f205e33646d690030b8a00443cd90d719be38ec01c874f261a0e5c67384a926ce333c0da8ce88027001c670801319ca00d401b8ced0816452a009c02719d2000c0078cd70cfe002465d8025002605d466e800719c2017420283ff19da338c03f8efc806f001c670805d006a33b42058ce31c9e0ff4001800f19ae19fc0048cbb004a004c0ba8cdd205e1a446eb4035804e33a4001800f19ae19fc0048cbb004a004c0ba8cdd000e338402e809f1df9009e001800f19ae19fc0048cbb004a004c0ba8cdd000e338402e8403082210246728ced19c6097c7274013804a333c1fe800719c201740048cbb092e33b40138ce9080610246728ce31c9e400c00986891d62334a013c49719da0094667800719c2000c33f80090946009c42c9040804b001c670805d001232ec001800f19ae0004012812902560aac25884a9096a339c6748403082210246728ced19c602ec04f83371c9e0e8412c8cd91c4238ec3a7930d1f1e00d466f8c05244236e2012c00719c201740048cbb0006003c66b867f000204cc3108131095212d46738ce9080610442048ce519da338c05d809f1c9e0e840348f0b04b20e3a003c001004a02740288007090e04ac3108130804b003c66b803719ca014c0018009197619fc00087410716339c02f8025055601946678131025212940a882bf19d10196012800f033501061558001026604449e7402580be00dc67280091976000c33f800f19ae014c01280bb19da1d041c08cdf03e21e943eb806500824b9467184131eaa025c3148f2c808304cc000848702260102032c00f19ae002465d80030cfe3d1466a406382a204aa02fc00f19ae00dc67280530006002465d867f000201440038487026204ac155813326e5014e2e98052800f014402c805f080e1034671800719d1017e01b8ce50006003c66b867f21be0b8c029c5cf017633b2003c03719ca105c0048cbb1c9e001c1c08f051d1a1102003c03719ca000c0078cd7001232ec33f8d5119da02ec12c85cf19b21e6c3d28e3b0fd21d3c1b2800726190146001800f19ae00240b6403786b6000c0078cd7001232ec33f9101059a0e1c2008ced006e336403e82590156016466780511136013c41f87e30ec63b8c3a78e65000a01a408a81ec80a306cc0298cdc806f003c66b80091976000c8808ced06b60b3401b8cdd04be01440298ccf1e4601ec66881b127a9014e0da93d480a3003c66b81d900ea10040048cbb070e000c33f804f000220fc3f18ee30e9e3994243806903da04cc08a8040806f003c66b81d900ea10040048cbb070e000c33f804f000200dc41f87e31dc61d3c732848700d207b409982b5008304ac66740378802002465d83870006003c66b867f000206cc667803703da1e9471d874f261a01a400381330256121c7ab4037801e0abc66b400f801232ec001867f001e095466c804119ca01446708387006d01460208ce5001e095466c825d19da02a40048cbb00a24c042f48cdf2006018c6714051801e000c0208ce504aa336433f8009197633ac1cf803799aa00dc11b8e7900c90106007825519b2097467680030cfe002465d804119d61a8466a8f6704d218a431687b119c61d4c7aa8f8f19bd0106007825519b209746768003008233842f4900319c618b40284041801e095412e804100a6338c4678f5480a7003c12a8cd904ba33b4316800300a319fc3d34041801e095466c8003001232ec66f8039070219fc0048cbb00ca33543ab82372681004604b86831ea9003e02d800f19ca393c671804100223382020c00f19ca016c20a80ab00561af467585e91e9d00460078ce500b6000c0088ce9082e32f40558cd90d7a02ec676862d00821af405d8ced082e000c0048cbb088e3c140678cd48083336433f869d1ece) (ReplayFast.packedGroup 6 0x1cea1d0c5451b490e7e11181e4823b0474301439da5ba1b847ee439b89a211442a38e9887330a3475343978b6207921cac707065e0c941b941638ca6047a085c453006e13d41608315065e11f200bc0170042015c02c81cf02ba058c27a810a849b187c12643938e222b3a1c7c68f1f190e362d08012871736bc322438985fe0e161f5824a86fb0df450143838e0e157c08842459f0e09121c0c12701ad0dfe94c904e86fb03845c3437b9bd628821b8c453201903760e4859481b70dc49b780dd01b62bc21b8c9cf12ee03844c7436f99f620e43758345085a137408f857d031a41ea1b5c9f112e20b5c50b4369887e1b1a1b3c55723d50d9622d856522421c1c7c084be86c73fcc1b0d325177d0d767c3820a86b7363c100825d119d0d2636f84c086770bac0d343358bd6149a0bac46d0f7205d2196d081094a3e0480443298d0a3b4a193c6df0dca1a92192c56920690c6e0bd852c863311444138cf4862f02a40519251180a0c8a18ac0e901ee00ca17fc665240d0bae29891c085d32574678424d849a3862173c66f1bf10b962c083ec85c708d455942df8a7e450216dc5310ab10b661838930859b16a49ad42c189ea4d5215fc65d11390af62998fbe8333066406042a18cbe3caa14dc70726e109ce229935284e3189c8f7426d9bd649aa135c6f1247909a618f82fe84cf1bac52842658dd61b6212dc28d252109563348270832f031c0cb42518dda1bea126cf1d20ad08de1868fac843b228c49c421b8dd21bb457f41ffa0b22f8a04bc413012d07ce36e9130817f1b6c37180be83e303e401b41ef968a02ca0f6c5770a2a079e21483a507a5077e2b28533224647247df41d98a6e40020ebc66d1ebd075642b843310720c4c59d857683a7045469341cb868641f20e2c5671e8d06264fa81890af1029e32b80a683871bac7e341c1a6723c3c23f41bf81e605920ddc4ff1bf906de8ca82fc836b1c249268289063a465a0d9c0dd20c506c62718e3e835f13e425e41ad8a7647fa0d4c4d71cdd069e2218592834b2b240cdcb2905a62fda0c5c62526b9060e26080c5241905e611481e482eb09f418282a082e3096c100416f875220a4318416d8aca480a0a9c65f02350546391827f10e1053e2b285352105051e2b2814588b63f520a1ca4b152a402c549413f842e353209ec6b30e5904ee26885471ccd04e6335811a826f1c142b086970e6d04d64f4830713f904a602e9292823f1bac7fa411d86760dc208cc01d005a041208bc25b0645044e4b9811301ba03844c441139396036c57541119daa1cea087c2170049032e06591a681ab15742cc84150979033e26b835f24163832066c53901f24a6c23f40a18c66028417640c39eea004a060c049011d02fe19d8374806b1cac01a80bd9fee0a9a05dcbf924b630e205cc64b0492107c85240b78cc23e2205ac031045608c412c91088167137c73740b18cc6089412440a788621aa204fc3490e590276334921a81371a1439c409984e64daa03bd28b054d01d62df806d8dc60a9a034c35321fd018e5ed80631cea1bcc37a8b490de2495c63040658da21b3c7e3406380ca018a033c66f0495019634b86991236246405540638de22f72030c02f003e040a02fc07f083a02aa029c5471f9d014636e86e50591013e6458c8d1fa1010631283348073114c96e403789ea3f7a01ac34f06ae11ec9404027861e196c8f140258ca248d200ac6730c121aa2009c66d0b8100462a09088801f198c112864a801b0eec799400b82020a9a004c6e30db60b1a003c66d2621001605f82b50029000e26984df178100060048cbb0002000c0038ce10022339400580050842108c6748ced035606d46698ccf001a003c0318ce7073a15bc4e4400f8016001c6708005084233a40da8ccf06de009a006c00b000e3384002842119d206d46678009197600040998147025612a46734005800e33840078cd70016001466781b319ba01748178cd9004a1d3c71d8f2e800b00340088ce50026001c670805d001e335c0048cbb000204c415580250e9e38ec71081ed03e2336400285c500fa4cd476f80ab19c6337c12c80b919d90096006801119ca001c6708009197600941e7400d802233940038ce100ba002465d8003001e335c33f800d19ba40bc66c80350b8a1e6c71d874f006e12a467381471dc900de0048cbb001e335c0088ce5000e338402e800d19ba40bc66c80350b8a1e6c71d874f004a337c0058ccf035a06d46688ce900f612b425180ab269a04f201ac00d19ba002c0088ce5000e33840048cbb0006009c66781b519d2128c6738db702f1009e0088ce50026001c670800f19ae000c33f8009197612a425a8ce719d20e742b790030396338c405843503ae0f42006c00b000e33840d981b70019002e0088ce50026001c670805d0006003c66b8009197619fc0138cd9006a337c01c8393004a1d8c3a78077001638ec67181ed083640bc1578cdc806b001c670832f004e336403e801119ca001c670805d000600d41b9902f01560dc466e8259206d00d60088ce50026001c6708003001e335c33f8423083633b467186a300ee00dc1ba85c5006a3a0c66e4037890e000c33f80091976013c009800719c2106c67180770ed21f5c41a801119ca108c67686a304d608d42108ce90152009c66c90450cfa339c314849f094e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106a085c01702150c5600b8314862f005c18b460f802e47da03bc01700ed030e00b80c28083005c020405f802e017a065c0170195180600b9114806b005c01a45f7802e393a2fac0170f5117c600b8ecc8bdf005c7ba45e9802e18622f3c0171149179600b8e4c8bc7005c6ad45df802e499a2ebc0172519175600b92a28ba7005c93e45cf802e45922e6c0172515172e00b8c3c8b93005c94045c7802e30122e2c01724a116b600b8fc88b03005c81e4579802e3ed22bbc0171f6515d600b8ea28ae7005c6e840ab802e02aa019c017006515c600b8d908adf0c7479b4563802e0a0c383829b1e6e464c81e45598b5e2eda2a9d24d12de0b222a8c289063a3f6a2a7ca05061e2982291c55b1fa914762ad93271b8214aa1b2c30914090cb6383832d06c912de7de82d0879f3da429541a1802e022c1fd8f7f1c9a06820d3c5310ab613040d386dd05d50bbe18882ee867b08cc69682570e7102361e7808d003e37520f1c25703c60cf499f42bf9e5212dc15f451b892a12d436044cf802e197434286c1092a23643df86451e321b6c04d44b5802e1c248508f190e6d123e338854521190fa63388e74867b1b7419e84371e610cee1838a60865716a4347864c85f31c143478738856b41bc0a9413181c2418a039d2a704ed0016660800480ab14d41dd800d268e14aa01ec5310e0e1302002c4cf0a460fa4002803d0a4a0ca4148403d800a131c2d1852307d212d419d829108b61c1c2b291230aa2400c75d938f001e123a002c3e9000a1c143478fd70aa215946eb9190800b168c32f852307d212d42a782b50aca4074656805505f2329497e81530a6e14d428e851b1bd62d5c9268c9d225e32c4203813106b601cc1958c971942326c651803d000912e632f85c085f3197c39a93651fad0ad62a785a307d212d415a845b2246471c80182f90a5d0ad62a98523096a12e48e6873b0e7a450c6c791832082408415a454f8aa6148c1f485050e0e15942a74553802e34dc1f4855b09721cf434a8d3e8aa31c1434784b90e7d153e25c873a867714c42ad84c10dba3f5419d45498a62156c37086db0a4e18f416845258a6219743964523899e0fa429992fc8a2b0c7495b45138dfa14cc27e84c089ab005c761448f844e123a17cc2f91d75133e38f8bac8983005c2ad8d0508120b4225cc4b5063a12e439884b5163213044348bb0897312d418e8b1909722ec4260c2d31bba2ae225cc71f175a47cc7eb871f175a0fa428d92fc896f16bc98b43e98e422e9a1e9c3e907a5125632e889e856b0a442828cb7194a328c6568c9b092a0ad459744b58e462d82259c55b0b2912c629b92fc895b14d475f44ab8e42368a254c34b1c29129e8cc860d2076118a078cbb116320b5416989a101e22ae224fd28f02550d262cf91a885a3156c39b42c58d9e1b5c83142b1889a070a157c66d1a6506ee3358d9a814b1b941a440a18ca633da02ec05d054d00ee01d875c80cf14cc7f5405d8dca120a02dc673158d0166390889080af022c03340218caa418200bc0a100422344483805b00b2015c3028627126a1f2c98482c503e60c4400b805d122a1bcc26b871510fa1f1440890c311f60bbc0b39327123205a445a81c70376057448880d911e9017602c805b03e601742af8fe6802f008446887cb25ea016402d81f3058a24d49848907002e24bc02e891f05a23f9c2a287351c2e470c378892280433d0447382a305521b9406c802104e224d2010cddd11f61c8c0508605120e005c49780210dea0b5445092791a7222d40bd89110612138c8318e6f089e194432b891912524ca448640a180b6015c10740238a72164a00bc01711ce127c25389230e221f2c4688ddd11f609fc0528323094a016c02c80230e72026c33889290466167c72e88c1042e0c1c32a80a105620abc68f4017894e248c2528907093e016c02c82cb058a07cc68e92f504f20a2498488fb09521cdc00b8929057e062c99f40178e46016402d82c506221ba402e859f09564bdc2af82c11232247c00b8911153224344a58da9118112ae2a286e9122a0b4426b8e990ab6114448c44a980b6016425282cb051223ec39182c51a3a2344188827903e6127c25389230de2241c30586e900ba19c43428735125213142cf891505a20d7c2eb8f97108611443e2891905de059c99344a7894a017402d861f2175129636d92d889431134132449f926a4c2c7d544978ca219cc35444938b52124634791a2891f1b9c17c9348891b0c1c18489ea84b3191432582592691122e12b8326891319ac1a8853f21c9121e2a0848488c7195c7a6443b8106000221cc66b218d10de290841d067910d638784c1209e1b94211caab230d106e18a8480882b05fc06b441188a22f0a207c6e7081b118c23080328817167c3398e0288131cec7628592880f28842e044058e06419a201c00f083e3e9a200cabb061a281a08dc66302350ffe184830513ed0ff65fb83f793620b5c56443f59eb61cf21f8c6630b62088c32342f585ea41fa1f6c0a9202900968ce8fa100490fae8a782bc86ff0dfc6e343e9890e26e461284d513810f7e39591d287b714ec21f83ce87a726e44e98c1709d631921e8c523021a49a423f43cf87ee441c1f843cd88a205a40b743c9899637b43f583a28763167c13243af8cae222a1d6c2230b624ad21d5c7090ab6) (ReplayFast.packedGroup 6 0x1ee61a1811e8f6f151c18c47b381c233e220bc417259d1ec679b8faf1ce91eae562830d14211e8e8b4820c8f3f117c262409d810e02723c8d16322d91e3e07a8e048c7f167c1d4863e8ebb1bc43d9474f964a0b4c562467d88b640242938f81239212f217ac2f50c1b043415245b7a4f216b415380fb0196060a2d6c6e5050e4832171c2a3055203ec2e642af96260c1c52141cb97220b8c51b40758c0a072c15780750f6e18342db81cb0e2216b493c874e8b5b1edc306879d00ea1e7c3ae86070f221edc30681cb0b5a2ff430681cb00ea1edc30282a30f621b8c33e8c110f551d7603a860d17551d3e16a878e8c1b072c30282af0f6e01d4306860b03961d3c25a8b5b24f20b544ef474f8c1a1edc305807503961d3c3d88c588e9f18343db860b00ea2a7c51881cb0eba16b4620830f09c60d143a745ad8f4616b23dbc1cb0c0a4c7231fc27f0c7d1ed672e8275260d1ece37986f516991e8e14382a28f430b544d643358a620cd21c4c66904ea0e24916479f9432181c50d43358db60cd22dbc4b51666181c59a41cb839616dc55c467d980e181c60545b783960b4c25a8b188397182c03a8ac500ea182c25a82d3164903c604c820080eb001c2db81cb096a1c44078867d00e91e5e0b381908f2b1bec7f845b78f2a072e00381ca845f29c41858ac883ef16dc59441cb8f2e072c11781f68b93156c3cf45b785aa26c2117cddd0f4507de07887a100eb168435e860500ea0d5c1a785c90b9a1a9c0fb81e51b3e16dc11747a18f2e1e8c0e5c0f1096a18343cb81cb019a1c440d2479f85ea1cea0e5c0070f2e18345f487110f2e183425a81cb1bba06920e5c60501e216843b787970c1a1af43cf87a10396172c03a41cb8c1a1ba45388bbd142a01d421681ca8f631af403a87a785520a8c3d2c34f050a1a9a3d1c60d096a1e8c169898c8f472abc16b899a8cf713d4229853f0952123618a803681e3001c0788ba301e21e5c3068bca81e312343d387a3096a1c44078448d8f4e153c3cb879d000a1e8c3028ae3218e1cac3358b571bd6123437488911026181457190c70e560d0c35e82a901b2047c235844f0f4912361a18ddd05460aa437280d9009a175436c867b091a1ec452c467b800a1ba4448811f10262b8433d47b1891a0c3c4ff47ab98520014374830f004e1d3c1d283a9099a308c60e8f7318291e9e30287970f4618343d384e315c60d0c3d547af83021eb62ad81108f571d3c6ee87a994e20c1c5b847a78c9e431a3a7cddd05521e7c3a747a5898e1c1435984c1181d1e8e3ca87a18f2e12d4388860d03491e7e391871f17351e763ce8c290caa29ea3cec6510cb229e23cdd0fd15f91e6636b84668b6f02a42db431b8a620c6a3cbc6bd0bd11e5625a86128f270db42e647918c16181c53d43358dc2156c19a82d08f1f26f44df41a38086068a122c24504251e3615f877fa63e02aa170c2e11e7a1cda3b1c34d271512d63bf84b50ec51e163788c4e896b199425a868b057e1e0635e80aa8eff1af43bec69f24ad1a6634c80aa8ef7233c75d87798d260f023b4c0c9020912d635e86050d8212d4361475d8ed21d72167c7090c620b3c39c47778e461c7c5b742cf84ba0b3a3bac5650a6642020d7c125035d1dce22f87508b5b19ac2d64771853602ac15fc321057d1dbe1a8938a8edb157c2cb476b8aca3e0a2f1d0850b4e178a3b4c6510cb22a723b3c605226d1d9619780168ec71d8c303860d17551d8e5d7860b17dd1d862b887568ebf19b412540758d7a18142df80750b4a169c353475d98f6195454f4689869a1a223acd1b115791d5e18a92d68eab168c93f475396fe134c5c0400380062f442668bc48ea31c3c963447588ea1cb23a7c0d9023d16b635e86050b860d342d6403989ea00e23a3c5a506fd10f621e80aa8e8b4b144d647438e46417a3a0ca6d060e2db228dc6bd0c0a197428d4733861a03840e1451b8d0a146a38ec29b015504d609a8309061e295a389c8b1083a1bee22a85330db30c6c063852c8d8b115437346bf864202aa15dc6e50576131235dc2cb050204ac06282a48d4f0404353434b8a7e1ae423f847d06960c5235cc53f08ae15c418a83530909154e14485528d6f199c8fc45fd8bf617f42d58ef48d6b25bc8ae41bf838e06fa359c55f08111a9e0778032898314c426046a5851a4b0a351c65700b11a8618e90b48d3f1a6434bc69701551a4632b8fca84b7096c59846898b8e108a341c5c70dcd1a06502830d157119fe8f68ab88367139c0d941a18a86068233ecdfb0c5919ee60c8c02819b13fc06643698cce0da21b8c4f106e119e63338df88cef0efc322464381fe10d466640f181e20aa2178c27f042e0bc2320d195059d013e041804e83c71a1432e81e3013518ae847862b1c3118fe10b885285e30ea4228816905e21462029c3a900a518f634286c0857f1a3485041e383c60afa31bc325097518c66a787388813102439b462f8a7211547f893270ab646e2316d2a5176118ae9368322865b1594196462184de02aa1b2c36516c118663098bb08c2f15a4055457b8a8e15ea2cdc0f30a82071c27f81a30b363a1c24346158dfa10248f9461396320b4c55c46119c8a083a19dc33b16c110d607f929a823b1b84372811c802f005c21a440f802e103a206c0170819102600b84088847005c211441b802e)) (q (ReplayFast.packedGroup 6 0x3e8c30c87cb000e1ff2095c12b054a0b54273899509c6264a273c2a505aa04ac273899309d205244cc44e7854a0b544cb812a85ab04ac2778b19054b0a94273812a854b0b5409589a109d21f740a489aa80d301a415242df96ee10c45c04151869e1732076c0fd01da17ba095c15102562c9a159c0070cda08f2095c15100ea04ac16f82b28d771994312843f1a1e0f6c35b8a230baf107c05542df80ea054416f899101fe19b42d6cb25165246743288673004a220c10a874b20da091a159c99101fe1c7c521870d164a1954923412b8256264411c899101fe1c7c0a880750566175c2d6819d14a60abc5918b1d164a1bc405945ad932204ac38885ac8baf05444c8871f00ea0b7c0ce82af0c4a199496c86e30bae22f447b87d685bf264407f862c82a31f5435d86f51012054438f87e905be20a632a865114e11aee4198991025601d437a880901fe08e438a88830e9621f440888290d764302419c66d132234343d3800a90631954416c65314c51db673a87b1083207243b642398e0e08e23d4c42f07b9054603a86f510121c54441874b10fa04ac4c880ff1f4620b40a847418ca239ba0a8c70702a208e62af8ddd02210546428871f0dea01d40ce815104721d0432880b314d62f940878b6a8e831c7c03a8a7117d2172e32a80b2847329945e58bc7021e2d920a8c6f50dd21c9c3d485cb0e82167c33991bd004a1aac1d28239250e295c534844f02a120b6388882c8b5b19b46868fa30a1e42fc17182a3065e1b7c2d6482d8cda34347d187071dae143c85f82e305460cbc2d64829978a2f2c5e38ba3103710cc24b480d8ca2202e3298bbc901319943128d331321201e4bd82d7146d1f9e5b2821714c91ed635980a30f611e8633980a6825704ac593812b0fa918b631287b48c2319a413a823c84f3194c59e424f8caa194c52341f7849e0802095c9d903ee01d438a887d13b21c7c37489910256184458e8b1f164a11342cf887104f20a8a308c6e90f420b542cf89a5134e11340a88ddd1339175e43685d6893b19549c041f783ee0ace7d18990855b19cc231423d848e092c6c78ec683ef08f43ae80750e2a220c423887d0dd20ab40fb8a43164e1c3438f865510ad07de4c887110c5a1ba415182a9050604045928b27163e136c1a4938903ee2c6c13a8610855b1c44316875d00ea1c5443d881b1106211c43e86e905aa1e844d789a70b3e1c7c1a4835f03ee176c15682b310ba1274228854513520af4299812f1bae434c69287e70a1a4e247db89a28ffb2afc562834915911fe61af8d56801741dc06180130dc6002a3e5c7cb23cd1efe68287be8e8f16843a347f78dda4bc20dfc4ff037d0aee36f82ba8d671c1c3594395872a47423fac4d31bdd16de36f85b68ec719b491643258e0e0c92364c71f158d122e2d2876285e70bcc245460b8e3e32fa0f7c4df03dd02e605c864682771c8409d40cf8c16033a032c6c900c91fce328918a84cf0d14133416f8ca605ba00ac65100291fc633193848fd71bc499647e38dda48223edc74f17e1179e32d8c448b7f41a401a40c3a0d2030a2a7d0bd0bcd0d2637b834886770c2c521423d81fe26420fdc2a9009a3c4a07fc0ff03f6001c6ee9279026903fe0fd87110256001c2a7823d098e0cec09a80ff250a172c18384df16d503fe07f90e686770a0c27685a1244908f60fd80070a9e1f6c0ce80751f461c44287833b0c3a168421c8ad30b7e352c5ab87a9089208c46bd8d5d086610bc11e8a828fb7001c0fd8f410fd5153e09587f10a9e381c273c7db09ce138c4d047db934a13bc5d1454f8fe2001c09581fb026a240c14187db0a9e25f427187e28fe307ec0038ddd025604d470385cb00ea3d0415786f50e2a21f4408861d0b4216fc35dc3431a6211b22e5ca65060e2d92140c61d15c504ae0fd8075000e0a0409a812b0b96131c609843581fe10d46cb42818502001c0ce81fb0d761fae38687e985aa1f9e4b8830f12f51c364fc830f1485136e589830913f10b2e5f38bc920222f52140c1fb00ea001c6ee81350256136c2e5412b8e1a0a040fe8e01059603ac09545cb826a276438a887d102218742d085bf0686172c3f3830716ca22a45b347e794ca22a453345cb92ba172a3eec4ef0fb910e630e84388fcb19ac2de47e3861e282235dc2830e1a07f435d464394de0c3c50944db8e22131c26d864314e9136e3f1830921b2136c4b847e3933a136c5b347e196de0c24509411d8dba04720fdc00703f51f4e04487138496092434bc26f0465184675b91691b62082a2e4c6fb0786043438945b78dca172499341fb8c3a16842df90c70cd616dc69c931305524b6c015832f0c3a42ec0fd8697232116de382861d218e3d04335864f0b4216fc03a8711054637741548285050e1ddc026861103f61f8408292db00560cbc2db8a750fa516de2db850f06463cda3f0d0c70cd61f82239c6e71cee11cc96d47e1a0ee0d3c1ab80331032257445b47df9b1239ba3eec4d7134d1f6e2298d2b04e603bc30042df80ea39ba034c6e505be01a23ecc36d0b591f5e73786f511d501a614286a700d217323eac2d5135d160618f85808fa72764737441188222f020d9c0750e461b3c36b871f14022e0c0d9899e87ab18bc1ea47d1a4822b123e5c19d03951f068da8ac88f7f156c34cc1370d3242323ddc5cd0545) (q (ReplayFast.packedGroup 6 0x2f9c6ee877700d22f24059865900822fca034c0f900d112ce06780030312190c37a807514de2f9c95484b31bba030a259c7771cde13a45d640cf8256033c03b80c2876714c425940cf8312000c0958bbb0766030c69c8bc9019e2f5427c867d17be158c32b838917e5158e69c8bc9218237745d683430fc22c82067c6f500ea13343a680ce876706240018bbb0dea04ac03a8be7018634e45e484df0e2a21f440883b30f1e0a9c3bb87e10dc60a1454380130cae2fcc7ca825487d3137c2be41f1868a00120c4c12b24f2030e0019160811b10c432b80a719fa4524358932f035638c201dc6670119000e0018189025600ec0f880c300ea1c7c2b185bf0b9620a41f4853b09f203fc3da43e9826a1bd41f445cb8ac6030c2df81350256000c01d818903e21bd403a82f3159a1c7c73786550fad16fe6ee81888ac7062421fd27902550fa638892751cdd030e095803b031201de834807701ea039c061834d0f7501de33782a700ee1b8c58643b381b203d407385bf08d901de83482a700ee1b8c97543679eee18320f8c53f03e1062601d80030e3e1bd409580750e2206241b388290766479c01c83e88803138c73743b38076000c0958543235e04ac0018dff03120d9c414871f0dea01d438887cb249e02cc8ed4367831200ec001812b00ea00e40dd86f50e22493c0d28133000e186438a874f06cb10cc441874b092d0a0e27a84531c29062601d8003025601d401e803903121aec8f3871f0dea1c44169924f23b6172c51b41899e2e00ea046c4f90a7610fc1b391eb011a0eca01ec0070c5900ee01e812b000600ec0c48365106613e42af8dab0e0e12fc8ca811105063b3a01ec003007604ac27c803c86cb062441a8365150a01d43ea840086cb20d40c4807506ca20c4200d1e70e3e1bd438883e9901239ba1b2c12b00760b4c46a86b685e71c1c2af8563022106668a78f728313000c01d823903321f5438f86f500ea1c448ed93250c32138c0c441998faa000c095803b09f21bd403a8727106a0fa4200867d1bba447c1b284e30e2a01d443e888310221d2c406866d1cea157c79b86710d561aa413084290ebe091c2cc82f303320a9a33ec5310aae377433e440187d220d401d87e902550fa641a87d5000600ec37a916b08021a042718389093a0fa425348358076000c095883389f214f4832480d97962ebc5de81b117c120268ed87fd89c618623eac03b0292000a24ed189159100ee24e803b0e2249d469c812a893b00ec388924f031f13a430c41338e22493c26f91da80771c7c37a8075007620c40c781331cde377409a43db8bde2eda16ac7cb1cdd063e0959279026700ec41886f500ea1f2c38f8e6e807704ac01d8d3905aa1bd403a86e90e2a1f5443e403b8e3e1bd403a871107b61bd403a8715110a20f4441874b10fa20443ff82d5046a000c095813308021a040c7849d22d60d1401d846c893b1004340818f085a19b409584f5093a001c1c487ab2476112400a8d7107522f820c7ca0f158500ee3939231085a26141ee818f0075127633692fa85ab04ac93c82d487b739bc329836085ab04ac00182d50e220764927932520b22a6430c403b835600ea16acdff23b106263298e6e819f2024454409d8cca189404e910480071bd4001818907b6033c24e8ddd0256312c07f871f00ea1ba438a887d0faa20a416a813519f51f9e2db86e6819f033c1698abe819f01d400183db019e20a48f3871f0dea1c440d4c1a90c311ae633588cb06a24b748fd86b8819f0f6c00386f50e220b4c30c81a50e9e2afc339859f019d0f6e3f3812b03121ff41ed480999f20d0c06c806d00251ff60209217003200ac68783588fcf1f9c1ed46b78cca189491592b925621d821edc18900061c7c37a807505a62afc46a838906d2479c4188c511cdd0da6332862507b61adc1b4841f0c1d1fa633482a904ea3edc07a808f049510465e784108fcf062424ec0cd0255062600186f5025601d40c4849d1b121c7c374871510fa1f546ee81350fbe195441487d7918601023eac81120d243046ee82a305520d0c143828501b203d4019846d069a447c9c48bb2893b0624001871f0dea04ac03a80f91bf6002c24e81350fbd010602086e325b11e3e3c78e0501b2039c8bf85bf8686030a24ec00b0caa20c44618068801716fc834800b054e4aac1ab85cc8313000c37a80750e221ba46c482d3249e18644f88abf0e2a21f44418811108e127451b87d7000e476c0c487fc893b1c7c24e41898e221994312922b10fa235409586e903124ac49c4831509120d820c4c9f1110a20f443e88250312489c5604003825649e400142d58fce2f2c0128bc680070b4c0958003038e1bd403a8711157e235455c84d705aa19ac0d681a52332220c42393110ff906b63358625035a10fc2b942d585a62afc37a8ab909ae1c4499282a505aa139e3a68b4a854b14f40e380f309fe236a001c71f0dea04ac03a8711054a000c16987d50e2a21f44418811108e139c16a80b30caa49e43ebc7d7146d139e37a82a5000601d438a8883108e21f440882d302561c4416a84e724f21f5e30c8abf1bda001c1a192170ff91f56095871124f2493a273d2790f950b5693c91da854b362403a812b0dea0a94079871510fa438c38f86e910ae48e440642a58dea01d438a8883108e150438882d31f62) (ReplayFast.packedGroup 6 0x19122c2c58b0b0a0f8429343b9877229ca3c7c625220901b603692d882a30d5c0a847698c3a44da34bd1c507f1140629e92fc877f01140fb43b9860e2dca13bc61f04ed0c6e372831a8683255c2804277a4f2184205ac5af016a0ee2129c25304ed023e1df834080ef411c03b866d27060a8c1428697011d0db61b687ba83ef084c0fb820e8e9b23c446488c48e1b233410b89048d6f2e349598a948c1b35fc306459782a6197c2ea8258861f0c3c50b4377837a2faa0fdc3770b2e2b540fd437786ee1ada368c6df0fb11aee37186e50f4a0f4a35cc37525324c520e1d21903851ade52283408d631c1c34990308d571c843918b928cfb254c4ac89630992257a1e6ca2518aa2e1c61983cd18a50ee61dc8f328c9b16bc326466788623ff2022cdb1008a0aa2321c3b91d75131676084be829b053426244bba5b60a020a6c14d097504a61b481288c5b1954737461ba2aa00bc1e346199cea10643d841d38892270460b8b3703a618366168bff086230922fec9bf136a10c44dd45bf8b7e276c21789c28bc3375c8208fd687a711f439585c086770cec1e945cb8a7240022dfc42d0866271219dc9b9067516b60a985d51d7515f66bf8c4918be48fc63c45639bae17847eb451d8c8e192403f84d489d71a3c467415582aa0aa2273c04d0ed1136e2c68fb089b331741a28c4689a73024634917918b912ce3ae8e6e820b00bc00f8104891f22a4549443f8cd60d3485f44018b3e19cc7cb408f855203d403b808f0ebd0da602682a886c71084780433b867613ac26889d28677277426c8c6486371b8c1a0411598a604545a342f393a631940de8a26855f10b462442a590821ac213cc2530d35095639183090385093e4018239885e0d149ca41fba03e0d02005d0c108f2002a0d6c1fb218106262178188835318242178199868a0f220c4c34506be0f220b1d2872006448a095c5ef0b8e421a07fc7090a62030c2ad82d1079e107c1e1851d019f00bc0bd40c3863a0eaa05ec70905a1019637886f317a501060328e6e807b1c240fe908f0d0e187c2fe40158de6134c737400380060054593403b802a04ac93c9160802b00ec00a8239008100ee001803b008202f403a803d01861ba438f818914a62244409871123b60d8430c84e3068a4a0c737403d800602f403a8711007a033c8ed87fd055d00f63368ed7002900ee00a804105e600ea013c343004d00ee388812b002a010441984f9017a01d401e803b033248dc8ed836320b218941d487fd1aed01060d480bd0e3e000c0958075035a0da40b1870d008203fc737416383520da40d680bd002a1c7c001812b00ea1ba403b90c105520a8c6ee834316ae37ac06c80f50dca136c2ea831b049e058c4498e6f102e303c5708b4109ae2cb2127c08f04a906b621f81a9817a005438f800300ea1c440d48b1f23b61bcc26681ad019e0abc35d8278835b02f438891db00062c7c22684cd0de6005409581a90e3e01d40e3824f031206b413cca531cdd06b668781ac849f405c06c9062835302f400180750e222c7c8ed83610de61334273861883130cec55440bd802a04ac0668015029202f20b1c65104f102f600187110256005427f86b9017a093c0b181890e3e01d458f86f3035102f6388812b002a000c0b1818900ea2c7c05e82ae82c737fc152413384ba1ce207fcb1d099a2c7a061c015025613e429d800311d61aca05ec4d70c3101a646590e31fba03a407b85ee802b030c001812b0e2200540348aad026604ac061801500ee000c200871f00ea010473780bd0de203fc5aa40418caa294c45e8040817b19ac38f81ef1cde0d0c36881c301b202f2099c12b0186005403b8003080201a438f80751492063c32a84b31cdd005606180030e3e01d43888163249e04cc8ed8015055e123c32a8a42891f39bc0f786f106861d3c2d0861d27150abe388871f007a001c0d2874f0ca2491a00ac711249e000c3e5803d000e069458c874f233a10cc81d801482c7030c001871f025601d4388803902c6493c58f86f309a639bc32a8651034a00f4521416386a214fc0c487cb01e63dfc1fd92ab00ce186a061c0030e22030c55682af0186000c38f80750dd2123c0b1824f112639bc40b86d10ac62d0c59c857d08cd158e03a800301860abc247871f02c6093c73786f10ac615f407f8bb88afb1c7c03a8e6f09661bc41a2800301fe2cca0b1c0750006030c157848f0e3e4304154834301b215f45a18163167115f6860834320d21c7c001812b0ac6194432980411679158e03a8e6f03de12ce07f8af2891f1c7c388924f264a476c32981ef068a1862157c00302560abc200d2791bba136a157c0c3000601d43e58b23031e4c9400382af0e9e219c43f908a831f2c8c26f8b1c818704ac03a80c31a72063a1b4c0ff0eb9063e38f8711249e4c94329818f0dd2224443f88770e961c44845874f15a60694053848f1e4d0abe388803d000e06943d0874e8187000c0958075031237fc2a080c31b0e3ec433680070b59062669c80cf95520c344fc40c3833a0aba001c0c30966033c00186f5025601d44958a6f0312190c200806917920da46ee8bad17e61ddc2718b028803033c00181890c8629bc06184b30dea04ac03a92a9019a37745e48bad0eee1002034c8cb00d112ce25980cf0006062432180c30dea04ac03a892b14de)))) (q (q (ReplayFast.packedGroup 6 0x17438285a1050203bc27382a881df002c1518151050103ae382861f1c321a1c08b85fa819713f4704400b84e2002a047c45b238d01de4008893038620845a389cf18a6315c24d8c5480871944339860a8017002c11e82a3087e24e4021406d89ba047a029c4650b8101365c38b8d20222e5a022c6ab1122204c5e6921908d5010e33586e322ee173201acf5d0e79002e6ee80350016010c7a082a324f2013436f8285008a04cc105826f064618c2021c2711e82014c00582a30dc64b64036823d1f460a1436f82a901d603ec06c9279077200d4270850f02e2058c2e0872b026603bc0c08155008501b615186e325b208f4005927917ee3e8c28482a9025e200401a82a3050a03643bc83b924b211241df81d302e215f43028cb31ac60c4c26c867317e1014e7a0823d006a49640058fa3054608041c1832680871cb4021819e809b3d041518277061d00d601a800b1e82197c0a985a324f234dc15492db077a1e9c31082b28087010c121820a806b3e8c005cddd001500c66298c5b06be3032005c0310e0e00d4005856506520a8c37186e5055206b4860866d00a6162c0a6400b809a00d4018800b00a701dc0d6400b85520a8c11e8e131272002c35d404d806a0a8c3718031050e088404786631a1a0a8c37186e505521c1c0a981ad0b16185c0a6403580621c1c01a829b03c601342b2845b0e760bd49c7904d067e4a54088404d806200d411e81e31f260174383806d242e199431292d9009a48ac371880d1ea100d6138823d026a014c0658a850ef200d4080ca17177e2fac5e6836f176103be3838133041604442b482791e761ce201acf4100620ca4065823d00ba114c01a80ef020217bc40491c707a6173407c87070c360c6c2518110806b00d415381510905032e01881870e0e054c06582a8830f00c4047c5a302a634dc40440539e820e0c018c271011e00c403b8f4100a608f40479259026a00c415480f901b20a441788171054642fc372872b0db20e945df8beb179a099c5d84171a4b21de41a1812d823e2f32029cf41047a023c154805305e1023e0478663054600c415486e3050a039c07a8d0d00660ef47a093831b1e0d7204acc8319520e1c653408f9e8200c415480e701f203d42d181530a3a2d5c199835b0b2e1b7c0f240538ab614c408685290dba1eb2027c08f006500c67a082710552061c11e812d0062014c3089259009d014e11e92cd035a013e06c8095009d00c61548053025a061c22a85c901de040429986fb0062175437f412d8552014c0e483b30a16156c08688b080a73d04029405d92d222ec48288cd12a233bc4b0405380ba061c0298dd3047a06b41784053855201740c38271047a24e408080ef0bde4b64029817080bb01740d6812d00da4b7c90b412d830e01741548f41020a0f1c06c8135047a09c496687af025a045453a841080bb3d0429c8271030e08f402e80ef020224e42f782a30dca1b7c3d286bb0b9a1eec0fd405d8a7209c411e82a700ba24e40a8463b8ef60cc475d418784e20a8c142823d055224e43234185830a061c00041158dd604544e74411a4ca070c4458c5518ba30cc62d884f0bb10c9e3558a7316562fc45df8bcd16e610445f18bf50df21bac31f41158dd6315462e811518660ea464c430f84ea19a472e849501320c9a100c55b24461b9436f863a82e327944e389e113a6275c4ee89e308a2151c2054133840205c409942f1861e29cc50b8b2b177e2f645b98be305e22fd23ddc5870221013e0e6830f009d1ebe6408c4916be31ac5538a3518e60bc45cf405397ea2efc5ec837717d6014c5f147798e461c7c5ce475f9b3e388c39c464782a6203496f404f809e29ca31dc7af264d147696d8152865b18ec19641e582a6079496d8b5706621472027ca17177e0ddc02745fd803e007434a869304560f0432543698cb61964624423d86d23d040018663262208f21dec3bd0d261912024c7f1009202c2143c6632706192c323801f0ef108f61b48f410006198c68681530f760da47a080030cc6054c68682a9009a0a8c142828706b617547eb8693047a49e41aec62106ba1d7a11ec3691e82000c0a982a905460a1402682870baa3f5c34986631a1a188411e45bf8b7e17f21b4cf41000634dc0a983690f770d341aa87ba86d337741b4480d869e1a9a404c15124e1119673b84648b6f1b9436f82590b6e4d1408840cb809a168c69b8b571bd6032c2cb47a78b46197c69b82e305460cc419986df04b10da600181531a6e1e9c1b440dd81ba19de39793170c890da6001815316ae37ac1b482a7009a16b42ea851d84561a547eb43698006054c5ab8deb0b461b9436f83690b2d0f3e20f83ce88bb157c27c845c811f103404744d58a3a01f426a867700651ff698b83f48fd31c241908e6c8fc3019473746b38e121354373936303ea15c2326c4f90d6502462198090866f1b747b7932684af1c1434785a9185e1f6473a86030646375c12b832a85f31c1434785a921521f64171860300620cdc3268df305f11f663478705022e1ce23a9c753099a137c5c447d78aca1f5638381108a471c843918b68865b4cfc39c43298a660cb20f1c6850e0e0ca40f1873680ab156c2a4852300aa483a02cc65b00b10c3e1878a7286ef26cc1bb8a168f6b30ac3d0cbff0752307a0f2c5a303ca16b22c5d0031db2) (ReplayFast.packedGroup 6 0xd441a18d370016034c1514155844a02e2069c3bb016e00341118033081a3e6c7ea80d30585037622f8154811f023c26380dd0006054c02a81050e22095c3eb82910a4a069a12bc00302a6015408280dd16ae002c6f582931a6e18ec11082570c2e1f5212bc1531bd6014c0a9863b0442041432f85a304ae007c33b818107e9095e0a9865f0b4634dc1ac83bd0c423e54125408f8006054c02a808f020b1fc402580b0811f041406e8003226e054c2d1800b16ae37ac149808f04ae158c3ec849084af000c2d1810501ba054c5ab800b1bd60a4c04780030b4601540c5800301ba002c3c881050e220a9c282844904cd041602a800302a618ec1128003020a002c12b4277978e2f2c291826b176505365bb88a916f1037602a800302a6168c9c387f1029a131c06e87d70c5e362206ec4c7069e000c2d193870cbe34dc3bd81050446162c2b8803301ba36240aac70724aa471a06ec539199a1d5c06e80c8829b015400185a3270e1fc413c827708aa168c9c3865f09d61a3c3ec8155029a088c26a80d3264509de03a800b0006054c1a18d1b00aa09e415385a3270e1fc41948276854f197c7dd427980aa000c2d193870fe209e4082c65f0b460412150c6850ffa3f5a13cc00b00aa000c2d193870fe2095e3c887111a361d3c0d293250a4609aa02ac003226e187400191370c4a0152073c2791869015607380550dbe1b94005800302a60d0c32f85a31a6e1c4412b834d06aa171412c8d9b077649d4151425781ce015436f86e50006197c0a985a300161c442c58257132249d4625855f233d095e073800b23ce000c0a983430e221d3c0d291db264a4674135887d0dae3fb2073c00300aa1b9436f85a30cbe054c1ab8d37069e171412c83a50e223f741a1800b00ea039c12b83290eba362438a887d034a4c9492787ff10c1095e37286df0b46197c12c877b078202a49a4405584ae01540018d370e2249d46258e751e6e1ac42f8425780aa000c2d192711b1201ce32f900e80ab095c00181530686197c2d1800b00aa0a841518073077602dc8748693088d0a8602a82570016000c0a983430b4601d415082778eba09da150d1c708b60a8a02ac2570006054c1a1800b05420154151c7110e9e06948ed81ff21f64672039c65f02a6168c3a4807307ca082c6c78eba85430a84005800304ae054c99281a723ce0d0c38881a523b649bc0ff42a18006054c12b8343001601d49928711034a0a8427c89908543195c8f387110dd21d7438a887d1022476c143c79910ad0a1608c865911522a0213cc1190cb6123a100c65f02a6168c5ab8deb04021a542fe822b0b5909de38a887d11061ffc3a580030e22493c0d29325014f21840538271874a1f3a12bc00b0006054c2d18fdd23ce197c388900f0892095c133c74f249e06949928431196a09aa12bc0030cbe11d2126cfd71ff6092a121c64105f908f684285a50bc501d6302913700e908c629885288403233c7eb822b0152428a08bc11714b6195c52e41fb844602e20f2c723196a0b7c5c240538cbe168c02941e3868a37da0e9c6f30f09070e2f7840e830f157c30c8186835b2ee45e38bab17ba2a645f24187839216620c0cd37026505c627a8fe082df2a4462e41638b524dfa0aac5a90d1e0b342ee91a2829b168c32f87050d1e4dfa09acbbf17ea0ea45f141338d2a1a4c055412f842e04a64a58d350c15046608c8c310cb62a3a08cc6590cae29fa08bc65b0cb22dea08acc81189231cc63c8c5f153230b2082c7050d1e1f641c784c30c0504060f0833c81f71c1c22d85651da61cec12f869b064a107c9b440f5874a3aea077c59f02d205ba075c16908a205ba073c6e30cbe16dc0a940cd87660cdc260405d8c0a0a8403a404d86d22a2432b8aa6808b196c32c89c480173774005913d1e82002c022870b00ba013422d87c70aca0aa407a80e7029a1e4c300404d80ba49e40058007047a03ac15486ab0016011402e80ef047a013455180f9019a10e408040ef81ea011400585a90d1e1f64854836d2345017611e8045001603ac07780fb12720b8c02e905c81f703bc1548105001610e425d40ef847a24e407740eb8706011202ec50f0da1013630f8e1905360c8c04c90cb257d0116005913d1e82002c003804d24f208f4005804d008a017429b834105c616ac07582f915461de41dc811510022f3415480d900161ee4140404d8016001c026800b00ba0aa407380f505461b94142931105021cac2ea86d8809b002c382805d047a24e402680eb038a093437085ab0e5625541b3852c809b08f40228115179a1bac53981cd100214240668bf701f619643bc8bf51122204c15480d9023201341588231042e0bcc6a0411580ba2064077405d80ba49e40058007022a03ec0058439022d045669c805c80ef060457a405d9e82002c11e805d000e0ee202ec23d008a002c3158bf700ba03ec5fa8651179a1bac3558d3100ed0176022805d0a1a10d202ec0fb001608f4003843900ba03ba07dc769001501167a080450872002a022c00b000e0112066ca1706122dca022c00b026e08f41dc825724b203ec1e280cd24f20a047d182a9025e0d0c06c8115008903ee38287ac819b002c12b80fb019a045e11e805d24b20ee4005870505460a041a181290552464406c8671008a1bac36583cd18b903ee11e800b04ae)) (q (ReplayFast.packedGroup 6 0x1c241448fef063a473485084250ad6070e22a91bb0d8a49740e185a506ae087a161c709063a154a15cc533065215943b5922f0bd6469215bc38923cd0ace69b81530eaa0cfa10fd00700ce0c542864219a55220b453741b389ea0c9a0bcc45309ea106a0b6c53920b6040a089c1f5073d01165648abb24e62b12020c1f502f1009602a800b00ea044c020804518960a9c03280250f2239bc12b80ff23e900961538065249606d410a80ff04ae45bc3d58025093903ee3c88e6e808b0e2402240418226011402a800b0082131c07d816d0eb103ee02084e305662b32020c00b02261c4402a804507120a9c10c879100ea03ec0d980410eb103ee00581130e2201540228389054e08643c8807503a603ec16142198ade492c0da8389043e159422d91a5043241e2159c113008a015400582b319950a9e153880b17e50a9e32b8651177509de374828710fa1c543678b448227044c625800b0226019402282b91a361e4403a8277030a39bc3918b6484ef002c0898065008a0ae468d879102a60d0c03a81878dd21c5443e8811050e22a415b41138e22002c02a80450cda0ae468d879102a601d40c38113054e09da089c055008a131c0898acc854f1e441a182a70dd247c4143887d0e2a1b3c0f78062850f204414342a78f221ba41538817102622148458bdd17de1a8c5dc41878eaa061c0d742a78eaa0d0c38890fd02f60b1415392f914190b1695781ae857304140a942b797ae195c5da41859796195c5d9416d82da0494336874700262d5c1bd9351036a0612159c66d0612004c2de8b5706f60d0404781859f0e1c4a089c66d1a6e054c2d181050eaa044c0c381fb0b160acc79b855f0c4212f412582b903090ace0e4855d0b3210641c541af8b460aca0c3c17b255d0616009804b08450506092856508b6162c7f241138b46054c336858b0abe06ba022c18502821c4453a800b02821c447318759008a479c03a82cb022506160a080450016479c03a8325150a1d640c284ed0227010438f89750589010673780410de2044a0c2c14100161d6416b8141001601548f38045064a2a143ac871106d6398c08380ff1e6e15bc3b691f502fe061c665872b0b1a0d140498f5d030a0c3c2da8e4504160adc60091c6864b050400580550e2208743b842d789c6332a165c4710ca6196c4c042579cde1c5438f887d158e2044509898b05950506022800b23ce015403a871102822a1412b8acd058603ec28280651cde1c5438f8ca110fa2b1c14f881105950b0e8fa8e6f0de206b60d68bec81f715948e680fa84af479c07f81d323ea01946258256840f159484141d38f62157c19281ae8283011400591e700ea1c440c781610522141403281411cde189465c4141801601d438a887d1022485c1a1814082c30a6c0b0418f80aa1c2498f81618cca1e3c312830f0032183a0a0ca3d08e222a497c8a0a811f049427c8160808b1c440c7800b03a6346c2d181530cbe479c02a80750b162d5c6f5844909c2143c022814106420c7411582010b5a448c023808f0fc1050600591e7031e074c3888d1b008a143c270865f02a6168c2c58107039a0ad402a8075040e1f8464f8c931942050464b40458e22143c2708449020e09e416b85bf008a0b0a103c7090b4634dc32f912304020a243738133040d074e0c7805500161c440e98153063a0c842d1865f0b160dec5ab8deb040208ac32588cf0b5a1cd4023872d0a3e3bfc93b8160840f191421b873e83a71c440c780550e12026c0a983430b4644dc32f800b23ce162c1bd8b571bd611241ae82910a0a081c0e986e50b2e011c0e7816483a70d0c02a870900ea3d44373804703a5081e02a8075051244fc373820703a7112c04783671cde417c0e943678232119c40b806522f50d7693d8fdb05120aec2b28200831f01540c7831d0cbe3eec100434195f213e41039350831f01540c7805502a637ac14487090ade0eac02940ed8dc203b46bc433f86ae04ae1a7812a866f1e547f8900706621722193c4531f9a0b0409292990e8e0d3c1e943238192101a004c5c10b860814004431b82ca4b2c0ae42738c3a3442081cd2b04e6114c27880610ea2040a187c213220a011c2e14309824a13e43a342f98512421217ac20702c10bce38486c4858725b468c42b38b16116c2b2907885531c3c2578fe2854f0acc161418f8756080202ac00300aa0aa415381530686197c179800b00ea1c4468d818f264a493c0d29311014e422c3ed42a780aa0a9c154c65f1ebd0a9e03a800b05e6015468d82d30552054c1a186f50e2a12c415342f380aa00ee01d850100a90bc656782a685c721f44088b63014e2e044548b88854f21f44088ae9054e029c16142df8a820d5c1a785d3006611e40b98ad8850b195c14242cd970a22a45c542c38f362bba053c8830e9621f43ff80a68567195c153427984f228fc32d8ae48553002c1c941e58e461d4c0f242a795ba43f456f42a38d0a233a13cc6570cb228e2133c3111de5095e5428e6e81cf22a4073408f811e001205dc4490e421c8c65a80bb171d023e6428cad070e32d202ac08f00aa000c12b8267028e131c001865f0b46054c988858b069a4bac1a88d3700161c4405c81fb044200cc4c89275024612f42ae80aa84cf000c0a9808f06a2312c12bc0030cbe168c0a9808f2622346c1a6805525d6) (q (ReplayFast.packedGroup 6 0x198c05c40558e0e1dd2029c0cf239d01261c7832d0655007e3f881050092006c00f806700a61b8c0be8fd880a7003c20183c0801300240038040808b138c5a840418012006402a402589c60d1413b401995a609cc12992568013009400481d70012009402a800b0e220064731821d0e8a1bc4029804502a6332c1fb80410fba129c33980768083009400487110016006410e804501da054c02a8053022e1d14378807506e203fc0204077a48a2b1a020c371245e1f2c02040458e22015401280090032002c10e805300ea332c04e804501fe04ac3ee404599960d0c3a286f10e22398c38a88830fda1d2c05d834100ee011205dc7450de20d5c388821d069e171c08b812b047a1f2c8fa8e6e813b002c004871100aa08740db4077a4e646b2029c6652572485c312922b0e120afc3b8834f0ba61dfc28640198012009400580751bfe03cc032801902a6019c24382190b3647d426382d4803300240128dff0032166c6c44019801600240128dff00ca01d400c82190b361f2c0ce80418eee39ba00cc009004a0154020854101e64aac1ab8d370b8e168c38480770dcd0026004800b02c2014c0048019004a0154625809d1599002600c8153001601d438886e900121d647318745242e1bc4153871510fa20446658345050e11b414e8ac7159219cc25340098032054c0128055017619b400985c30dc61b6c2d387e9001208cc072816d048e081435240bb8032054c0128055001601d410c80bb0f9606743bb8e6f0de201940d680d58a6e081a05dc053001600640a9805500ea0c3c05d409d838e049418484f901aa170422183de80a7485c00cc00b0032058400c802500aa312c0af8acc8033014c1a18025001601d438880190eb2398c3a28ccb013a1bc438a887d110620443a5846d01f60a9c13b829d158e0ab456440fb801600643ac8343004a014c04e80750e8a1bc438a887d102243f407d81d90e2246ac17840fb80a63724012401996ae0094029866d0686015400580750032050404e82a704521ddc07287130102021c1ac8333065e046403281850e2a1f048db887d0ffe204407d4119850a3f9a07dc7a901f50066029866d0686009402a800b00ea1c442d1914d03860504224801900ca141438a887d11061ffc408874b030e06143938118830b01940c28e6e830f1b5c23381e4830b01940c38184803319b42d1858b1a6e2d5c6f581af017208840ed801906b217541998fd70e6a3f9a00cc6b100310506012901300a7002c02982190686009402a80750282063c3e5819d159a1ddc73786f104ee2f1a0c7c18f189605840afc1c702bd02ee0e980ba831f49240e5877704320d0c15081c70fc2057e5ab84f9024a4c840af804725b600ac3b2416185ae1d620a0c053004a002c03a866523d2063c0b08acd0177072c3bb82190fc1014e15b800b1a36014c0e585a30cbe0d0c02a8075159a02ec1508141040102ee56681cb00ca1c5443e8811017639bc39182e305990ade0298d3700aa1c24100813305a10a863ac811704ed014e38882a10016346c2d1865f068601d46f5858b159a014c3ac8e630e8a045c665908b04ee21f4441822f0ffe1d2c0734053804a015414487090d420c741ae80528543140401240098026169433691fb063a3fbc2ef80870012092a142c61704d70c840fc927a84531c2418e924b260a18c200cc0190155076e0928709059249ec30b82ba80ef116438486c500ed070e2d1865f0e120afc15186850136191439b831d07c610dc800934882e714f440c8455017a0eac2ad85270642175a095c34f06ae114c27887510255039601480790e25035e144817301ca04846ca80d682db19b400985a70bde021c389414d8cb2195c5314059977a29c402c8be0808b2afc0228ab8808334dc0a9834f06ae171c2d1914d00820b7a08cc7c101f6039c8db40fb829a0c1455d40e788c6313433893028177046414280e6804b015400580750e221ba401280bb06d6398c10e80fb01fe06dc0b682a70e8a1bc4845887d036a4b5415c832516e21e443bb826a836b47d473781b50f2105b602a80250176002c388821d036e03ec07f80750c4a0e2415b87710432143465c87e081ff002c66584ef09d226aa07dc00b0e2202ec10e802500aa01d40b6806519961f740db80ff23ea4e7415382cf01f506de38481530b460d5c1a785c70d66116437341178e22398c13c8657235902ee0128055001601d438882a105e602ec15381b300ca044c3c887770fbd044e3848289063a3fbc16481c3036d02ee15082f30016009402a80750dd234dc0a985a305660d5c1a780651b12171c38a887d0f8a1c2436286e70c7611bc2b8821503b608a408982c70f2202ec1888857022e3bcc13c42f38542009402a800b00ea05b427f82f3064e0cdc1ea8791054e0194374833f10ee21543a5834109ae2ebc5d68ba1175617645d3434197aa2f5c5e98bb5055a2e9219fc3d501f50c9e17982a1061e0152179c07300490a860128055001601d40d98065064e362419f87910542489c8fa8389043239ba150c33f004a015469b815306ae0d3c2e382f3057e0a82179c5a305e50cfe012805503660c9c38882c4864f4e740124325863a0a2438485330d8a4c644b792b683870a240e142cf8e120a2418e82cf0d6a127a187c70905120c7485091fd0c610b2e479894e858b) (ReplayFast.packedGroup 6 0x4cfc20e85210ad5005600a82bf0e3a005433286252456050c92480150bd21994312829d0176019491582bf028608b43e584e9096a43243bb80410a0a35bc6ae935906be05b45ea80b316fe085c54540418c4a057c0204015817613a425a813907ee08bc00a80190aa2013c3bb828b00aa2f2c02c80b280ab0a2c1fb8125096a37fc02a81b500b31bc45f7404f825615443aa80b50081005600a804f2491005605d813917ae08bc25a804f0eee0a2c00a404f817612d4274813917ae1bcc38a887f009e2f2c022834302a5013e11783f70dd2013c034805882db2f5432a8a6682bf057c286839c82bf057c2d3876e8177070c05d8263057e1c240e280aa82871c2404d82a3063a37ca07fc4491ad103f68ba83231a29013e22a87090cbe168c07f80fd0d8a42542f0828d0512171c027833104b1049e270850f054102ee09c90c902862c443128665245617a405d8acf09a24ae49588af70066171c09340bb857e17a4332862515fe02ec578816d0536183c17f8495087a2b1c54c8ae682db2bc45858af70a0a0a742a382a6817717a458587090cca18949158aff25724ac42b880330b8e1b9c09385a315ee2b1c2a386f706be0c64573815f0175050e8648263028605bc0b68be282df0afc38e8290828743245f190c90272098c583816d055a1dc433286250bd21c2437682ab22a6141414e816f0552050c0c385452396473439b8311171a1a1411e418790c630dc0c381e70caa31a2154c54710c60a9c5508c43030e0aa40f3416f8e42316c62986f706be151c24c8d6f103a146c0b78856855b189415f871d0e4219942f482ab22a6141414e8bcd055a289c0a187330cb6195461b818718d10ab6390854710c60a9c5508a3318861ccc0c382a98caa31f2153c6f706be20dc6fb83911add0a860e680db020e0ddc689416d8cca189491585e90e124ae495885710066171c373859d024e0a84162923902d90a863768bf117b20b0c03a827d16e5049e384829b024e183c1b982c90d861cd48c24263a19204e45fb422b809a1c0462441e7889e1c848f88e6709560d0c0f341ed8a8e113c37b8e0b06be207440f8df7104a20ec1a181ec83d7187495d415f89160c542444139827208ac08c815f200a12d453580190cb22f94378855116d61c8c73781b31599057e8028d89096a29ac5e886590de639bc8cc86d50e46220c5b5884723ca057c5f281eb06be1faa115c139038743245f5414d98a6317462d813b8c12070a09cc13b045604e434e865905161d540a68263100d04e634e828b0cb2193c07f806514da12d4274871511061fb432c84e9086605345338d7d068604e2115c70909d212d4374843305421b3c36986f103961d143e880650e520c4c733855104d604ac3e686710a8a2db4115873f119e0c449ac82ec8397479492b81cb26bd0a8627484b50866385c38a854511061d2c3548671234a072c7378777055a148a024c1fd0d1e124c8468421009104ee00c90c90276196453942638aa204ac05ac0b500660d540a9413ba19204ec565416b8e421c8c3648aff156e168c17c413ba19204ec3048bf0827743245f886ed219210cc583813b02d60a2418e815f03d60adc3388673234a2fd42d182a882d71bb4583843302d61de4153831282d71bb4583843314e605ac150831282d70aac3388675119e08540b58565055905ae37686ab0e523ff43e6826316e624cc49b8be31a9a3bcc0b58e7282774324583813b24920abc153c67317e904ee86484330e122c1c2d1813b0512057c37381eb056e19c48d28fd70a420a9a15bc3130d521b5436785b2854f46947eb841d0ad504ee1578671110204ec153854505590abe21983130d521b5439186cf10ce2e34422917c855b168c38488cf016e054c39f933f1be611545ab42a78866399c150c72316e504ee2198bd902762f8a14ec0bf23a216ea145c82914de19645f942858cd60c8a139c34d06aa171a120c35708de0d3c341423d84fa1ada114c16705dd08866b589ee84331a5c22441f58ade0b0a0f0c3051595047614583ac81fb0a2c0fa81e1072d01260fe870901fe124c34786631bae047402440bb97b22fc44c3835f0a1a0cec29f80fd017607341ba83771a8503f605d85d306a603f424241e589960792103c3ff156e0c345014201840229041838ab684030c2c1828a5e8387070c40d41e5889a1bdc13241db8b5e0dfa0ecc7230e3e2e7c90e8c8083a7125c0e1c2410691057e384815e837f183463c82af185906be0f09382835b30dc1af8c428347045c0e9414f8e1e053c29a912103fa4794352817a82570a2c09540f38a72071c07981a3037d067e22f8380831f0fcc4874187857e10f431e41858cc63d7a0b6c28d024203a420a41638e1e13e40928d990abe12fa0b0c53b25920b6c055415f863a44fa0a0ca1517ae1ecc5e5402d805a0a2c0fa8b30818f022c2a19017018e067a084c56725a5017e02f9146818f031c084408d8e460c1442b4071910a20f4441874b10fa1ffc038808c81631c8425940898cc2089405880890c8601e42e2854f0b0204cc1db8648825707d470740c181821c4a08cd1bf1585045e38481330e6e42842b086be81ff1c2434781fd02c503ee22a83350fcd03b655f82d3163d039604183a91a05033e01787728177115c25440b98cae3c9a04ec7211e9101d6390839a80cf))))) (q (q (q (ReplayFast.packedGroup 6 0x30cc5c392730e461fbc44940bfa43a02ca05dc0150b96023a059c1e123662ada047c0b317ae02fc25a80b32192023c2828291002a001c01680bb17aa01945e8871511061d2c5e9881b174902ee05d8008817f02cc8648bd881771c2408e85a3023644dc9758273069a034c37380331b96034417a81f28167432404785050522005400380b3001211240df80bb1892317c63c8c7f185a48fc1af91d11ad102ee004866d000e035c2828009037e0a44224866d000e168c2f0811b226e35a41a18605006222a440a88030e962ec40d6865701cd02ce05d86f3096a02cc864808f0a0a0a4400a866d000e0aac06583430b82167437180bf17962fa45d78715068e21f44418811108e404406c87e903420504584835f1a8e07a42ed40cb896a2f2c0228bae817702cc864808f0a0a0a448b880150cda001c62f8b1118f231fc61681d9089a1bdc1af8709017632042cf80df0b8202fc0658d4681bf0d7c1a191d103ca0a5c6a340bb800e31fc616835f18be2c4433685a30bc2046c97580fd069a034c0f68c72816743240478291017612d4379871510fa20442829171002a19b4003802d0166037c5e3844d08ce33e41a180d90b82167437187e903421eac12b87250ca221c414c8ac681bf12d437987151106211c43e88110cda001c06f844d08ce33e41a180d90b821b8c05f87e9034203ec0028bad0d021d0207dc35f0692351c14f8ac681bf2e8c1a48bc88177432404780150cda001c01680bb01af2fc404fc5050522027c2e0859d017e2ec45f586f722e20d7c0a6813b195a351c2268ac701970a7c14b8d3c813f0d0c5d8860917d60d7c04f814c81771414059c11d0b46046c89b92eb069a00cc090870901920bd4352409f88660f22047d0c9005a01a40048bd9005a4324034800917ee00540168069001243240038bf1219200b400a80690012023c059809f17d502ce38480690cda433c9ae92b10b860c5437083570bde04843528399256e0c7494e80b30e26091c10181968167073c9be8244813f00b403480092192360430290c9002a00b40348009011e1c2496681bf0892001c05985b506ae0d3c8e8809f0b8e35246b4847306be346414f8ada816719b48fd85c10b4a087c3848069001219b40eb92ed02261de419e824704c20a947fe85470435027e38485b50481023e08e85a302364e1c1a785710b8e1c2437340738a8e20da035c7210af500b600a802d00124324003898700ae0ff47318bd9085e18241af806b023606dc1a183c9179901ae1fe8e630c1210bc0e98bf4805b06ec01640578e8a2fc2027c5471c0500b600a802d0012432400381bf0892143419d898717b22fdc5f58bf102760d7c5fa85e11ad100b600a866d009e022c02b8709058600b438985a3226e046c102827304b5013e0278009039a1124864850d067606fc1bb8d44809f0054003804f0a1a0cec1b58987073a049c08c806507ee46643ac843310fa2214408883d07d24ccc0de87b31305013e3818627231a1c6c1a8850680330d7c0f14015803200240dd801480930a340cf40198032012400a90c9029215bc73a807303462dcc3388bf714e62fc45e681bb1cc6261c32c8609085e0d1456589b301be13940ba88ad102a200c3a583dd047e1aba00bc309019e013c09284f9080e023c0358033002e0cbc2e04049802a0124039c7090f1901263be804921922b2a024c0b300e600548648b07009231ac6168c5f089a132c05d809f173e1c8c79f822a8177432463f8c6b06be317c26586f7089a28d48ba81bb009a31241a28df70a8a09548e68b9e809302cc039801521922c1c0248f3f009a2f3404f80bb184e319c6218b99089a132c1a287428177432405d409f838e14f4144831d24920bf406b865f013d0126039801521922f340dd804d009202ee05d8bd88093309c5508049188628cc127881481871c8c3908c3b01862df205dcbb1177e0d7c0d440b5a03a4cd41ba83390a4d02ce8648acb002a43240398bf717b22f342268bf1130e29d44d99215102a211c1a4811717e901ce00a80cb00e600f43128665257248ac14e92b10ec22f644c38bf106be29cc312866524561c2498f8143057e07d43af8bf50f022dcc10b8d5680e700540658acb0032005406585390e1201cc27f859b073a10240498561203a2ec45398bf117ee2f6450b8bbf06be020c21784431a0101ce00a80cb17ee2f6453986ed00e60b0c5b9827d037606dc39180cb17e21bdc5fb865902e62fd409a8be30b3e085c228885280e700540658bf117b21c241b581bb1cc603ec5f1807303ea2fd45b9809b8ce6167c075404f8a72042a024cc2718ce316c5a58c4280831c842a380b8802b010400a8ba88083012415f871d0092013c3e580410bd2019425a8015000a3624530862d175901260208015009200648648bab0de22ebc5308659130e09ac33f8005096a39bc56686171f9901263848041096a1ba400a809b23ca07f430e85a100921ddc2ff879d175e122c5d084310395026e00a804100ca12d40028baf1b1219fc5818a6080b31954376827d042e252c89d8632808300548648bb0802b005409c8be9057e1c7400a813917d21994312922b0286492405d801517a204e45f48ad30cca189414e8d892456050c15f822d096a432402085051ade357402ac35f26b1013e384868501360a8c39b8fd7063a) (ReplayFast.packedGroup 6 0x3f743138da90712001c005866d0302353c3838d9b039e1414895805481871ef400940bf802a002c3ed40bb88a2094204dc21501ea1462046c6ed0119008e8f58009004500a600a91da8047164c298853d0e56008c8f586710c4a3fe489b8a4d0f1e16f498891dd07123b646f580470b3a1b8c8cd886b0052305c5ff8a1d183e30ac0758b74811f00540768bd8809f1144027408b844235ac4fb408780162ae4660801516320b4c5d8400d8cda168c8a6822502a60554006810480ff01fc0058ad080ff005459782d31982305a03bc5a10c3a1f9400440658cca477a02cc00b00a9015e0b28055802a2372028c0150005011600a87da801f3f64371800e807b3ef4260402b8b0e05ec118402982fa48ca012c35122a100560058057007a009400a816301461172012c02515a6009400a84fb0056005469b807d1cba1f2c35e8029159a244c91482770686485a014d171002a34dc03e8e5d0f96238c4b48965119a1c7c2cf865510ee21547f7805911f9009600a84fb1a6e049438786bd004a07f430e9257000e3664902927b04a61f2c45989010e6a08447e6897902b2056c8b884c7117224840ea890a804b00540158d37014601e401484471fde240402289211216244c47e82d9004a193c389828a804b1af403f807903de00941a1818e808b1f2400a402b80563f3494c82c0807b014401e801500fa015c022871900a239743128d3700ca3fbc02a80a300560de435e807d12ca257c4a480870ff10196022939d00a3005401581eb002a015c022871900a224e402ac6bd00fe01e462580651216245c489871510fa220c40887ed1696243c29d866b1dde0fe421483431afa249a028c0150e3234dc35e8819119641ac0288fef00aa0194485891709ae06d202ac96b12d225944af896112a222ec04d8904808b011401e8015201634dc03e8e5d0c4a01dc7f7867d014600ac1bc86bd00fa14146b78d5d1216015448b40878e1a25a203bc015201634dc03e8e5d0f961af4465874d1fde240449c88810fc1019e37689d0808b015c00a802b03d601dc00a8d3721921af4051807f00f2111c033890b122e244c0228343068a063a03bc015005607ac00a88190d7a34dc4658051080a3fbc47f82e90f22019c6c487e080cf25944b4895f12d6258c09d894880c74e5c4b5405780160054864821c80a323cc165865312cd005600580148097151405c4049886620da016c66d0b461f4c2f740178ca21cca00ac04b009200548098049017600b402484f7002a001c336801700a20ff200bc4f90256005a028c051002a19b4003802d009213dc73184f706d600540818987020e036c5e68345085e15bc73a8fbb02fe2dcc5f181691a1634242fa838480a306ec024c015009200246d48015005a01240048051000e12d402b8551009200540168009096a001c028805703662b340318bef211621f43c18bcb025619b43898081029e2b2450a8b7100ee2f82031c049002a00b40048007096a014402b81b3159a019c5e28be70e3e19442a8812b001201443368007096a1ba43c887131cde1ca4040814f0de2018c3c58a2d16022e5403bc169046d019e0248015005a002400384b500a2015c0d98acd025619b42a8826b029e1e443bb8233048e09840338651158e2fb45ef8bc914261bc4227813080cf1ba47378ffd0de210cc5d5405782320fdc665874500ee13a41b28e0c80a304740454049802a00b4003866d00ae13ec09581b322e2012402892cd037e019c2a8826b01aa02cc38982330ef2021c123910504c218147fe811480cf001c0d9812b09f619b42a8871301823e1c0e7831a80a300b400a800700ae06cc27d804922e2049433687670b46046c05f858b037e0d0c047914d01aa019c355821501862efc32b8c7916222e7c6168c5f18e6137443190fd0a8a203c83c87c304ce0142061c343018630b462f8c7323e2137463c40c38cda0c4c7fe867104c20932047c3430cda168c2c581b306f604140478bbf0cae2fda047cbeb011e30b40ec8c49146a0dbc62f408f837e11248b8812501860c4c0478671098e4a5c7eb84372159030e391816b06fa3252047c9e7025901266d4812b0116049433680490b82170c979820503f2091c2a88232809313ec976812b0116001c0d98343069a0d5401980cf098e15440a7877902fe012406c812d17ea19445fb408b8b46046c975868880af0054016808b0cda001c387844921922fdc5f5898700ae398c0df8609011e2f34270850f247e35241368d19053e2b2a047cbf705662fd42cf86730fe60ea497d8be2811700548648e2d024e07442a1808b0cde031c10c83fa805b00b4025c0150316169c3b1866904ea092c02585a50066346c312820d1cba45a42f98514805b0054047802d1b3a002205dc1bb001100b60168015011e1c6400380bb18d62c4463f8c2d03b21bdc2e58c5f089a132c08b8c810b3e0c3c5cf827d0fee0794407834508d231246d491748177032c016808f0e3202ec00a866d000e03445f88bd90e324b348b8830f0ef202cc448888b108a213c06184c709a6069c1a487a120e5030e966917101661de444888450dee030c1a185c10b3a0cd45d8915306923684563827d1739030e05992cd22e22ec430480c281a3023c6ce80148197045c04740c3818600141ec8c0c81870d7c065844d079210bc061905e8197)) (q (ReplayFast.packedGroup 6 0x27dc0418a40807b2ffc60f8c2b009e309201cc03d0072005416988e8807b002c4694039998224da017c5471b1a114437b835f09a2209a00fc00b01a1007600a86128037167c786810c801f003c0c28038801f384c02c84530e0e00e400e801f00ae0ca403c801b002a00f427a802f0232003a03cc5b10179003e01e800b0526003c08891c6805f13d400d80150072007c331870708a600dc77881af1a6e00ba02bc01d0036005401c801f007a384c33187070d1e42a47c685a907e200cc064805909ea19ec02b80dc803b005400f8039007a384c00e868f21520fc40bc8058803b384c02c80150072384c00f803d003a49c400d86630e0e002c22984f5050605c40d78119052500762d485b100b213d40bc806f06fd006e01c8015003e002c00e801b0526114c2d191c6807b002c01e401f807234ec00f80539c2637fc02c401f803e00e2017c02f00a500e6709805103ae24e402c803909ea01e41a581df09ea1c1c22982690c2e18dc05540798e0e114c92e403980b21c1c229866d00f2007401c81ae80f313d40808f6100f219b438384530696041c0608170820f01e427a834b1f29040638384530201014e27a84530066014c1ed400f8246465401985d5001e01ba060c0c1003a06ba030c11500c2041c94c84530989045608a8106823303141bf80c8822f0ac42658086822b114c0c1411386be35a2088c5a903b503b600a80ec821b182440d410b802a4c92084c01520b103a632e863c81a714d408440d181a22c42066c01503fd030e3758286817b198c0fd40a18ca631b204fc6570ccd025e2cf80a0812b0054927405f863a0a246fa8f7d24990156376830b0cb2224a01ed38d0ab100d601e8b97001600d201ec0150c4e00f2017c5331bfe114c01780e90246105436f86b9261d014e14980f902a2120201ac015006900f658a800b156a0b4c49e8b96806b2ad41698b1480571efc0298d050aee00ac9688531007a156c01a80550dba149c221809707c2170202acd0500564b4401e80c2806b00ac968803d0db6152401a40538ab614c401592d1007a014c0118f3f2029014e015855b0e7a0b4436e932700a63d6c0bd802f0a62156c36e852725a200f41d985850e5a25541f640538ab600ac39e82d10dba14c429392d1063e17da01ec55b0a62104c20c84b6806b027c34d82d0805734142ad8531006a00ac0ca93270a561b7404f805f018500ae298855b006a38cc01e80530222033436e802a80a714c42ad80550dba149c99380530b26179418f873d01a6250c8a14053806a00f4029815700b1015601a84c102ae0722029c5310ab6341437e86150a26140c02a8110807b156c01a91cd007a0434458800b020d00f61d580bd0ab647346828531038e0f3c2f84035802a156c2988023007a40041298034807b008c2ad853100a60af47b9803d0a56149c2c886dd08c2044417081771f7606ec0e485030016056c05f81a5010e0d84014808f04260d14217835f0b723582029c0231a0a156c298810b23e639d4168873d00164cd436e93272036233c001811320e2071c9768053022a058405585e5259a0bac39684c7042616e404383610052023c1a2844d012a417a08ac1c701520c7c0bd802f03760f0a029c1c702b6164c2f2831f0376014a089c55b021647cc02c410b804614c420f8639083e027c36e93270ab6459c34a825f0046250c0dd83c3005e450c0bd81c700b1016e02d8b10820b3f7400441038cae08e207dc4491921014e0298f68804719947dd802281cb30ac1af8c6880471894011402d800604d2011c6650b7a16842d3802d01ca3edc011866501f618942de8a4d0dc61b6c0238f5101fb14e427f859481f718947228a4c81cb19943128d1b1f6e2b5407d92ad07120264868809301fa0bfc072857481fb3edc68d8ad501f64ab41c486250126158486880e50c1d03ee332857f0e5903d614482428047189426d8665004616242c186c7027a1b02011c66501ea008a072c0510d7a233445d896912a203944b040f58cca163a011c0230d8103ae2d285c081bf00541b040db951a0c0a06bc27f025103562568b5281a739f48a740d18e22032a067c0250011032e00a81a4818f289c1af8a1c818702ac04fc55b05a2097c39d4057866243ac26140559bba041a021c0150016476a016c01503ed0096336802d22a21cb41f78249042a44dc9ae86db0b3a00946d48389000e002c02a871722e202fc9768bf700862fd202ad13700a100b602b80550b46169c36d833d013e36a41c480070cda00b4318826f048d00b62d386db0cda34340168eb7040a1a9479d405780ae189c02a85a30cda1cb429a92650376002c04f806922e236a497680070db61b8c302838905f618c418e808724ea069492781d50ca22fd204fc62700b1015e02a85a300a10156336801300aa1cb41f7824a80ab19b40098da90712030c02b81bb00aa3f74003872d07ce0e540518fd704de189c003800b084e185c04f40578cda015a04fc66d002a06943ed808f0006027a02bcd0d0c41015600a8013069a08247ee92eb0c4e002c6d4866d00aa1cc439a8057018e0c5c6cd86e7039e1414287845f2512101c0ae40c780260d3488880c304de3f7497586271b520e24003869b1a6e3aec7918223037600cc3cf850480af1cc47ee800b1b5219b46cd81cf050a015a02ac20904de) (q (ReplayFast.packedGroup 6 0x6a2009c1bb00031bf4021800b0dfa1c1408e80010032005c43e80130e1245c436d801b158600c401f8657018607c442b403f8016042a018c003007e00c455d403f8c0a181c9ae87d08063029c1a28ab88037004c000800b0dfa1c1408e8019002e21f440887070036119c23492150686038402e800b0dfa1c1400b870905a6042c47280711645006e22680ec8033000438480188027000438480130033000c37e800b1a36032a009c00b0dfa1c1408e8001002e21f44088709000602dc009834321fa042200bd19d0089004e09187090002000c05b83cb0c52047400587070dde017438a887d102220940768cf9115200fc00987f51b1a10ac0484013820e000608e800b0dfa45c438287070dde1b7405f81250032000406980b7002e09ec009801b00621c7c2cf804918ca113443a8c25108e0d22024c6fd0e0a02fc33986510e3e1c1c032807f08661824024831280cb1bf438280bf04f61134024906080631a7429a80bf18ee141461580b501ca10cc2238d688037004c00c8001016e1bf438280bf0e0e2f140398c5280271bf402180190002006c05b86fd0062320438f801300930b9c0644031803219e4000401b816e1bf438280bf0b3e19e46404013824a005c13d8019000202dc08e86fd0e0e1bbc36d801318d2006c6404013824a005c13d801900021bf438280bf023a002c8b887070dde1b6c01886550cf231ac55384a10686004a018c27b20c2113433c8c6a803712841a18064802f006400080b70a22049437e811d001645c43848b4701aa005c33c8b5e802f1bf438280bf0b3e1c7c3838709169e11343778651002e348c7548b168003000437e87091655000637e801b006231e461f870718ca2f1438280bf0db600049ae860503123092000c6fd003630fc0188c790cae1c1c6328bc5089a049400c8705017e002c8b886db153603240248c770cbe431451782b501c2020c000837b0b81012613d906080631bf4383801b18ca2f1438280bf0db6019468d834318ee167c024401b8dfa2f34018801b0dfa1c1405f86db00ca346c1a180490b3e2fd2024c44d024a09ec08e86fd0dde099438f8bf48063006c37e8705017e012462f803100e7317409d8c0c80631bf40248c3318be10c408e87050e0e141401885e101fd012600d812504f6006437e8705017e047438386ef0db6113402488a9102a1fb4039830501924d740098605037e01d46be800d16e901ce00d804900e6027408e844d024a09ec37e8705017e1c2438386ef01ba09948e88505089206fc5ab8d6906b617446aa40dd823a1c1c37e8505089206fc65a409d80e6047400d8049089a049413d86fd0e0a1c1c3778075817e141422481bf23a235a465a83b101c901ce08e801b0092113437e87070db6004c026905f0a0a32aa024c01b089a049413d80190dfa1c1405f800b22e21b6c1a18013009a032401790610972311a017c345010d006e38386fd17b1006637e8705017e047438386db22a6012400c8dc518a6318c61b807f068a2a642338c69102a197c68d88030e9631ac32b860901cd006602486fd0e0a02fc08e87090dde006c5a38b5916a62cfc2a38019166d006e03980490dfa1c1c8a9811d0036315461985470dfa1c1405f87070dde3034018802f1c161edc1d2881f18ba4bbc41d914918bd006e03980490dfa1c1405f8075010e30ec216835f033218246398d1b003501d637e812500e6151c13d80490e0e454c38280bf023a002c8b886ef01ba01d42cf8c47185603940f140758a8e01d43da809c81bb01cc32f86fd0e0a02fc08e87070a0a178406e808680e7049402486fd0e0e454c38280bf023a1bbc5e28c6f187e01cc2cf8c771a3614142f08c25089206fc08940738e4209ec94f826480930124043801b8dfa1c1c0928705017e047400591710e121bbc36d801b25b2049a00dd26522a6182400d8c6516b231dc1af827b0801006e932915300e62d3c634827b003501ce219813b18ba01cc6384127990231e45af8c6b18e6167c13d807480931bf438280bf023a1c1c33080490a0a178468d8c6b18e62ebc63c80dd86be1b6c2a3802f074a03746b640498dfa1c1c382811d00922f146298c550a8e1a742828c0d006217842198d6d1b7a35a2024c6fd0e0e002c04780250dfa047438280bf024a1c1c8a985050bc2048c79f8049010e2a5c515835f0cb232b439940498a8e012404340b78db61b7405b872f1fa9049637e800b1595035606a8b5c802f2d3c5ae89fb089a005a091c6fd0243002c04a411d8e0e1bf414841198c4a397413a87a2819b1894336818b0dc61b6c08c80cd0b021cea066c30121a619b431285791ffe0b9412540998aea15ca028c00b198200a201ec66525f6346c011803d002a000c49f80990536478402886bd129225844b4896312a211041d4842d0c4a35d204cc4f30c45014601e86650c4a026438e403d8c4a199497d8665127e008c252811908821b043438f931a36014405f800b0ce200f400a80cc82331a2c08c40cd812a023c016802f019900f603f8c2b0b3e00f208cc4170d8100e601c8e4681371f0c41181690136353208ac1bb167d044622089b7110d043632a827d025d041e38881018016033206ec72f0c89032637e800b0402348c04540c180464b3205ec281017d01e6218865702a644dc1a186051fa609c4189405795ce) (ReplayFast.packedGroup 6 0x197c0104157805e3f4a04cc00b01920264390800b22e209ec0aa805d01ba01441d4844f02b2055c05f41598b3e45cc83941578e564c420aac1490016044c04d80dd0192048400986ed00f21c8439180a902a9026e29c809b02ab1cac00585a3029200141918077024a0374076800d056a10ec05a409b8016032400581490a72026401480df089e01dc070809b101e00bc57041518016053e065865701bd05262a1800b01be002c00081490cae032a0a4c00b029e05240618151028700bc0a141518a8200a20a7c53d01290536338869f026602fc04b805c82931cac010800b0165041e4818106828f011405a41458062140418e91cb07420172088c021008a197c0ce4021822200820a0c119008504460228ed7033a04447af8721001645c40008da70242032c03c80dc82230114005811c816f000400580b706160342072c1211b1a00ea066c44f008502ee07380bb01c9013e20f8110808b45346ee80cd00ba19b476b81411b52025406580df000e02fc2cf8673008a013c014800f0075050e08c91f08283030c800413d8752017204ec09d0106029a09dc0a9009104e602d80a908fd04d6054805b0a8a452426383d108fa4cc408640198102015c00c40878746021a098c35f010d04be26880868233137404341118a220f1200cc52900310436296801881e714bc00c40f1876a0062074c3bb0031035e2ab8018818714dc00c40a98a66006204cc5310031020622d8018805748740154071800e02fa036c433010d017e079805880071bb40018c8e807b038414a8028805b0c340c880810495008e0a9834300da021a000c625000200540384001819a008c0009193005a199406b80990b9d00b6011802d01d20674384831d239a017c850402d802a03c40164001807a0002016c023005a02a43469193063e1c1c39e856b0cf23c7a016c02d0bee133a016c023018610f456985770bee26dc77581110e6e473405f800119e60fac01640c39fde002c49e80c281af002c7c980c3a582041a038cf9300e2346c02e4071823201c432a80b480e303b408c8ad3017e167c314800b016600f40029171021a030c038812f01ad043601e80b515a602fc0059171000a167c08641198c520462078cad30cca189491580f080af159400c40038006015a031c00300c502ce00180b2825f000c587412d8006497a045c003011504ae00182068253000c0df412780061de2092c00313cd048e001915e823b000c58341158006463a089c00325d9042e0018d6a8213000c4a841078006238a082c0031175040e001896a8203000c49940ff800624e207ac00318d503b60018b7281cf000c59f40e5800630da06ec003177d03560018c4881a7000c51740cf800628d2064c0031595031e0018ab68187000c55840c180062caa05bc003154d02d60018a728163000c46640a780062df204ec00314bd02460018b9e80ff000c5af40778006285a03ac003140501ce0018a9480e3000c5204065800627da00bc055100a005a02ec00317e900ae18e90a100560a2438482fd04d203d46c985ed0c61016e22a8018809b051400c4003802a000a024c5270031011e4588018808b2a64043403f89ea3d2a01dccc10016023a018c02b0031002629a80188007000c00485a3020900868628018803b1824043401b885e021a00cccc10201005e08180868013168c38880091a36002c03b80950052032c02284df0c0e467400b83430971005e43e881109be346c0058711019643f405388a90212037c0a380ec8027002c06540098012005401d40098376002c06791e700561c4437480290212042c01180cb0d46204c0d8801c800b00640678019000200ac002800b0026005c02887090e0a1c1c37e80230cbe034413c80450c0e00240058ed723cd006637e800500161c140288001002602fc3838af715ce008c0688adb1ae60622004c08f021213340584005802e00047dc8009002e054c1a186fd000200ac00980230e0e454c38280bf00a2002c8b880052026003400c92ed01c211ac407881300362e4c5be86a3173d006e04d8be2800b1c243828013002e000401581530c76363c89b860516ae1c1c6f583430dfa197c0119153017e01440059171009a2c1c76b801901c211ac40a88170e9600147eb93450baa1cf40238f5d0415001637e867111261c840028c7308c630ea00cca27146a287c06381a91439005e38480030002008c028802b00161bf438487050e0e02fc8a99265002e32040688b5f18d6167c3f1880f003231245a58bae80331bf400080230e0e31ac00580d100a21c1405f870916be09ec36d866b175e07941a185c0802f000401586fd24ca002c00b8019003600846ce8a408043000437e87070056454c38280bf0e12002c0108d9d14a900862cf91710dde09ec43888431b3a2a541a48a7c80371bf40128aa480331bf45fa86fd000200ac00b870722a61c1405f800b22e21c2437780c10056499400c8b2b0b3e499413d887510aa04d483940198ce600ac0058aff14822b9c809809725da3f0200bc00100561bf49328705017e008c0059171046a005c57f805b158e06ec5738097109e2c1c1d74017800200ac37e92650e0a02fc00591710e120c2c00b8b2716a604543398097109e0eba00bc30b000200ac37e870722a61c1405f8051001645c413d80130042311c6348c2b01ca)))) (q (q (ReplayFast.packedGroup 6 0x4ec02383a502ce3f0c7d2823b0071009e098801d010d00860078007001645c402182dd016600342b68045000204a4010805d01be00a4391888b0f86224440988771006050c08c802f0d2202e408f92f91fa60f74454905f035602bc2a280e3074a0e9c2aa844b105e03cc3ad8167027e0212010c00b01be002c8b8800d008a001c16e80b30e4601e2006c0010016032c010800d0242002c06f901300ba009c038401b8b4219b416e80b30e4621dc40185c10686006c050402780620ea4005800705ba02cc39180430ce641cc42a914510ee019436680ee804300340058095016a003c02e8031000e085c021800b228a019c42a8311004218d406f40218ce219cc0ad8738801b048404d92fc800f002c0108031012a01140138021006203b4021800b000e044404580351126205c402878901ba005c00080b5011e01dc04185e7074a00ac054805b001a1e5c086402b80520494808400d912620f406c800c8043003c015807700661514076802100ba051c18581110dda001c06e8da500be0332019c0ed004200cc05f80ff02b100ce07691cd004201740a3830b0dda00cc0038017004e010c339859f10ee224442a8097017500ce015800701da005c02180010016040c05b80d501a203d406786ed08a20084088814500ba01fc6d2827b0a8a41840ac80be8057005400580070216009c0218033006a011405a8893100a00ac06e403580161bb4064403380160324060800b012a0374025803d0016001c0858043004e1bb4449882b01da005c02c8001009e14e427f81c10196023c22880ff006602ac05f831f006a1cf40b38516809f009c37680430016001c0858893102e033400380ed002e0572025c043004e001c005810b0dda037443b885501fe053201ec0270dda010c0058007021621dc42a80590146158401e8737029a037201ec00b000e042c02180270dda224c3c486dd000a4b5c07e80d9037202d40c9808301bd00d618f80350266097402787fb00b900d618f873d01b61514113840b00b900ce38281370d3e02ac18f8738805701e409e85e6804f1c8438f805d004e030c97e4027800e1c7c02e82b50056001c03a809d0002024405387210062009c01a402b8e4200c400580950e4200c40888077000e02d406e80830e4200c408880070e3e017400082b50026009e21880fa801b00cc01540078086003401380a7001602cc06386ed0002017438f803d006a21dc3a580910862001c05f801d092d00f600580c70dda0004048871f00620ea41d7884f20e601c2013c05d004e000c0058045007a023a022c001002500f600580c9008a045437680430e3e21dc42a80dd007a00c402d80a9012a012c1d280490a8a04bc05c404b8e3e3f4c8398343071a02fa01ec0450016032408a86ed0e3e224c41580030752172c07240339126201406c805b015204e424184c7068604a483d83d7031a0e94069804b009100ae2188cfd00d600ca013c0450016032408a804300ba1c7c013803101ba048401583a500a21bb40008157002500ae38f80450062048400580c9022a1bb444988170f1200ac01e807680570014022800b0192014480880770076020402b804901e61cec395816705ee475411b4027804e010c06e80450242002c0648115028600a2013c66d00020114015805d00861cb401383a9008a002c06481150dda1c7c4498877105621540308671012e01c2030c0051cea1cdc0918a4e804f000406a802701cd003600680ec808700040a8403380b602a490f4017802e00840ce883300b1005e0008013002a02d40078017006601da01bc7210e3e015c026805c8067000c021865900660a5404580370e420334029d2750e6500de14a8659012a000c02180e10dda020402b80190092059c1d2803701be013402e871f1116213c839803f887202fa01bc0830f0e179a00bc00f0066000c05a865900a2048403b869d006e002406e815500ba1c7c00b40378e4203340a0873280671a740018033004e0302019c0ff0c9a0162013c53b0131003e00580c88007384c0138003006e0162001ce13004e15047c8805902e23e5400580271c2634ac7c880010a8201640b8834301521c840078002804f0004013806900dd009e7098053004e0184019805909ea03e401f9315014a044c0a780df01960d0c1a7929908424c44003801b0cbe024c02e92630e3e000c06b83a90142110c6578e548007037c065801b029e044c224800320f601dc04180b48067384c013805909ea1d1c9384027802a009c6ff8ec0804f00cc03080151d8203dc01f834f004e34dc2d180b0804f00540198ec101ee03ac06280611c26017403e85a70bde01ec013407d80c200540198ec1007e0d3c07b807d00f602c62e2927080fb384c02e8061002a00cc76080f701d60314013828f24e1009e38f803f069e384c229848d0baa01f40848105021a0ea401380b10cda4e0a013c1070dda009a075c01500d23b02037ce1300b100ce00a806f018a03ac1ab85ef24e203ac00a806f00c20d5c1a780c51d82052c01981dd2686083a075c0611c2600fc02c4061802a114c395854108f611dc0b083d301d61b8c36d85a70b42058c03783150d4e01820b1c0151d820c040bc416188ee1d1c395847b0b81057e14a80ca82bb0144096802f08cd056e38280be823b02cc022811c82b3011434c819c8043) (ReplayFast.packedGroup 4 0x188200ac00b22e2001408980c900b2006c00f807700a60142008c05d0e3e045a006c00b22e2007c38f80050226224c40b80c9024a0144076827d002a0304003846b20c20d0c05e4007801603240288005089a113c008803a800b005400282dd000d001600780010336003c14a8029003e003c076802100ba003c3768295023a007c07687231126205c44587c300b200140a48153068600bc93a91f11152003401d402f803e00c4419812d23e100863768295023a1c8c445884f0006008405a810f007d00866d48002800f3cfc003401f8002008400f815f00430084021402b80121cb2012c3430235008601286590169007601b800280231bb4005812b000a000c000801100ba049c076801d0f9a1ca43288012803b000c004800c8037000c00080310a7613e473a87210c9a3d6433886bd00c61114081400d80ae003400c401180ae0132006c2290e75000e00580c9001a15b40008449008a037421880210006002c00382dd01661c8c02186ed011a02b441c8865105600ac04f86ad0c0a007433880bf0e0a16842fc85fb1bae3f5c02e91690022006c1d48d8d1ab2085c03940118006375c2b6805b02760d8c00881348057010c005800705ba02cc006872301ba1bb48a288030042000c022808f025e010434880b900b615142a6854b0202)) (q (ReplayFast.packedGroup 2 0x132480880bf102a1fb40a9834300da009a003c009000e198c390802b0005001e0078295000a049402881150dda002400f8893102e000c0448007004a11aa004c05d001a002c8b8801f0e3e001408987290f160324092807700a203fc00180110076005c33780150896113c004801900ae059c024802d01e2) (q (ReplayFast.packedGroup 1 0x60008013000a007c004800f022a014414a8125000e02d40058055102e054c011834302422b84018400b80061984390801d006203a401d8121071e) (ReplayFast.packedGroup 0 0x33040008e2d0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33738 : (runProg 6 (evenMask 217) (s33738,get4 s33738 0) p33738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h23 h28 h32 h46 h64 h72 h79 h82 h84 h94 h96 h100 h114 h127 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33738 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3674,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,Z4975,Z969,Z969⟩,⟨(R u7 Z1984 7),(R Z5663 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2664⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u121 Z1265 121),Z5259,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2186 u122 122),Z5869,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R Z2851 u23 23) u63 63)⟩,⟨⟨Z486,Z4408,Z486,Z486⟩,⟨(R (R Z1498 u94 94) u125 125),Z5398,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2284,Z7017,Z2284,Z2284⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z651 u79 79),Z4780,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1822,Z5544,Z1822,Z1822⟩,Z2482,Z3451⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,Z5016,Z1053,Z1053⟩,⟨(R u71 Z2021 71),(R Z5689 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u84 Z2701 84)⟩,⟨⟨(R u71 Z325 71),(R (R Z3998 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1313,Z5305,Z1313,Z1313⟩,⟨Z2219,(R Z6387 u82 82),Z2219,Z2219⟩,Z2885⟩,⟨⟨Z522,(R (R Z4444 u32 32) u96 96),Z522,Z522⟩,⟨(R u127 Z1597 127),(R (R Z5435 u32 32) u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2332,Z7221,Z2332,Z2332⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4826 u32 32) u96 96) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1838,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1838,Z1838⟩,(R u121 (R u114 Z2535 114) 121),Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1090,Z5206,Z1090,Z1090⟩,⟨(R (R Z2078 u72 72) u100 100),Z5744,(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,Z2761⟩,⟨⟨(R u1 Z398 1),(R (R Z4202 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R (R Z5344 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2239,Z6788,Z2239,Z2239⟩,(R Z2925 u128 128)⟩,⟨⟨(R u28 Z558 28),(R Z4485 u100 100),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1706,Z5464,Z1706,Z1706⟩,⟨(R u126 Z2393 126),Z7430,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3318⟩,⟨⟨(R Z779 u32 32),(R Z4847 u100 100),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1919,(R (R Z5608 u32 32) u96 96),Z1919,Z1919⟩,(R (R u114 (R Z2611 u82 82) 114) u122 122),Z3586⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3825,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1182,(R (R (R Z5235 u32 32) u96 96) u100 100),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5791,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z2806 126)⟩,⟨⟨Z459,Z4306,Z459,Z459⟩,⟨Z1450,Z5366,Z1450,Z1450⟩,⟨Z2255,Z6894,Z2255,Z2255⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z596 u92 92),Z4644,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1787,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1787,Z1787⟩,⟨(R u127 Z2435 127),Z7798,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3384⟩,⟨⟨(R u65 Z854 65),Z4896,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1953,(R (R Z5629 u32 32) u96 96),Z1953,Z1953⟩,Z2645,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1015 84),(R (R Z4981 u32 32) u96 96),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1992 7),(R Z5668 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2672⟩,⟨⟨Z292,Z3868,Z292,Z292⟩,⟨(R u121 Z1274 121),Z5266,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z6031,Z2194,Z2194⟩,Z2858⟩,⟨⟨Z490,(R (R (R Z4423 u32 32) u96 96) u100 100),Z490,Z490⟩,⟨(R u62 Z1510 62),Z5409,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2291,Z7060,Z2291,Z2291⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z655,Z4794,Z655,Z655⟩,⟨Z1826,Z5552,Z1826,Z1826⟩,Z2489,Z3456⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1067,Z5031,Z1067,Z1067⟩,⟨Z2030,(R Z5702 u100 100),Z2030,Z2030⟩,Z2719⟩,⟨⟨(R u71 Z332 71),Z4014,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R Z5314 u32 32) u96 96),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2224,Z6611,Z2224,Z2224⟩,(R Z2899 u64 64)⟩,⟨⟨(R Z540 u79 79),(R (R Z4454 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u1 Z1666 1),(R (R Z5440 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2344 u125 125),Z7295,(R Z2344 u125 125),(R Z2344 u125 125)⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨(R u7 Z713 7),(R (R Z4830 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1879,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1879,Z1879⟩,(R u121 Z2544 121),Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5212,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R Z2082 u72 72) u100 100),Z5750,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u65 Z421 65),Z4240,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1390 u92 92),(R (R Z5349 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2243,Z6874,Z2243,Z2243⟩,(R u57 Z2933 57)⟩,⟨⟨Z573,(R Z4508 u100 100),Z573,Z573⟩,⟨(R Z1735 u50 50),Z5473,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2405,(R Z7557 u82 82),Z2405,Z2405⟩,Z3328⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z4861,(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨Z1923,(R (R Z5613 u32 32) u96 96),Z1923,Z1923⟩,Z2619,Z3594⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3829,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R Z5239 u32 32) u96 96),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R Z2159 u46 46),Z5812,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u126 Z2813 126)⟩,⟨⟨Z470,(R (R Z4319 u32 32) u96 96),Z470,Z470⟩,⟨Z1461,Z5375,Z1461,Z1461⟩,⟨Z2259,Z6898,Z2259,Z2259⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z609,Z4716,Z609,Z609⟩,⟨Z1791,(R (R Z5513 u32 32) u96 96),Z1791,Z1791⟩,⟨(R u127 Z2444 127),Z7823,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3390⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z4924 u32 32) u96 96),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1962,(R (R Z5635 u32 32) u96 96),Z1962,Z1962⟩,Z2649,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z4986 u32 32) u96 96),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1997 7),(R Z5673 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z2689 u20 20) u50 50)⟩,⟨⟨(R Z296 u72 72),Z3876,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u121 Z1280 121),Z5275,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,Z6083,Z2204,Z2204⟩,Z2864⟩,⟨⟨Z499,(R (R Z4430 u32 32) u96 96),Z499,Z499⟩,⟨Z1553,Z5415,Z1553,Z1553⟩,⟨Z2295,Z7074,Z2295,Z2295⟩,Z3071⟩,⟨⟨(R Z677 u46 46),(R (R Z4800 u32 32) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1830,Z5562,Z1830,Z1830⟩,Z2498,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1074,Z5048,Z1074,Z1074⟩,⟨Z2044,Z5714,Z2044,Z2044⟩,Z2740⟩,⟨⟨(R u7 Z339 7),Z4042,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1347 28),Z5325,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2230,Z6659,Z2230,Z2230⟩,(R Z2904 u64 64)⟩,⟨⟨(R Z545 u79 79),(R (R Z4460 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u65 Z1692 65),(R Z5447 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2377 126),Z7328,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u7 Z720 7),(R (R Z4835 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,(R (R (R Z5596 u32 32) u96 96) u100 100),Z1897,Z1897⟩,(R u121 Z2551 121),Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1163 71),Z5218,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z5757,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u62 Z2774 62)⟩,⟨⟨(R u65 Z428 65),(R (R Z4262 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1397 28),(R Z5354 u100 100),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2247,Z6885,Z2247,Z2247⟩,(R u57 Z2940 57)⟩,⟨⟨Z579,Z4548,Z579,Z579⟩,⟨(R u114 Z1755 114),Z5481,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2425 u63 63),Z7621,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3352⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z4869,(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨Z1928,(R (R Z5618 u32 32) u96 96),Z1928,Z1928⟩,Z2629,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3835,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1212,(R (R Z5244 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2166,Z5833,Z2166,Z2166⟩,Z2825⟩,⟨⟨Z478,Z4332,Z478,Z478⟩,⟨Z1472,Z5380,Z1472,Z1472⟩,⟨Z2269,Z6923,Z2269,Z2269⟩,(R u57 Z3020 57)⟩,⟨⟨Z625,(R (R Z4738 u32 32) u96 96),Z625,Z625⟩,⟨(R Z1813 u100 100),(R (R Z5518 u32 32) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2461,Z7833,Z2461,Z2461⟩,Z3427⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R Z4939 u32 32) u96 96),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1971,(R (R Z5645 u32 32) u96 96),Z1971,Z1971⟩,Z2656,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1044 u23 23),(R Z4997 u100 100),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u71 Z2013 71),(R Z5680 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u114 Z2693 114)⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1291 28),Z5294,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2210,Z6209,Z2210,Z2210⟩,(R u127 Z2869 127)⟩,⟨⟨Z515,(R (R Z4438 u32 32) u96 96),Z515,Z515⟩,⟨(R (R (R Z1578 u23 23) u32 32) u63 63),(R (R (R Z5431 u32 32) u96 96) u100 100),(R (R (R Z1578 u23 23) u32 32) u63 63),(R (R (R Z1578 u23 23) u32 32) u63 63)⟩,⟨(R Z2320 u46 46),Z7163,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z689,Z4806,Z689,Z689⟩,⟨Z1834,Z5579,Z1834,Z1834⟩,(R Z2505 u128 128),Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1078,Z5197,Z1078,Z1078⟩,⟨Z2054,Z5729,Z2054,Z2054⟩,Z2748⟩,⟨⟨(R u7 Z343 7),Z4112,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1379,(R (R (R Z5340 u32 32) u96 96) u100 100),Z1379,Z1379⟩,⟨Z2235,Z6695,Z2235,Z2235⟩,Z2914⟩,⟨⟨Z553,(R (R Z4464 u32 32) u96 96),Z553,Z553⟩,⟨(R u65 Z1700 65),Z5457,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2386 126),Z7366,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z758,(R Z4840 u100 100),Z758,Z758⟩,⟨Z1903,(R (R Z5603 u32 32) u96 96),Z1903,Z1903⟩,(R u114 Z2598 114),Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5223 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5780,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z2787 62)⟩,⟨⟨Z440,Z4284,Z440,Z440⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z5360 u100 100),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2251,Z6889,Z2251,Z2251⟩,(R u57 Z2948 57)⟩,⟨⟨Z587,Z4584,Z587,Z587⟩,⟨(R Z1760 u100 100),Z5492,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2429,Z7673,Z2429,Z2429⟩,Z3359⟩,⟨⟨(R u1 Z823 1),Z4885,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1948 u46 46),(R (R Z5623 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2635,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R Z5254 u100 100),Z1235,Z1235⟩,⟨Z2177,Z5850,Z2177,Z2177⟩,(R (R Z2847 u23 23) u63 63)⟩,⟨⟨Z482,Z4362,Z482,Z482⟩,⟨Z1490,Z5390,Z1490,Z1490⟩,⟨Z2275,Z6934,Z2275,Z2275⟩,(R u57 Z3033 57)⟩,⟨⟨Z644,Z4768,Z644,Z644⟩,⟨Z1817,Z5533,Z1817,Z1817⟩,⟨(R (R Z2477 u46 46) u64 64),Z7842,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3443⟩,⟨⟨(R u84 Z948 84),(R (R Z4953 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1975,(R Z5655 u100 100),Z1975,Z1975⟩,Z2660,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3675,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1002 84),Z4977,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1986 7),(R Z5664 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2665⟩,⟨⟨Z267,Z3862,Z267,Z267⟩,⟨(R u121 Z1268 121),Z5261,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2187 u122 122),Z5999,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z2852⟩,⟨⟨Z487,Z4412,Z487,Z487⟩,⟨(R Z1499 u125 125),Z5399,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2287,Z7025,Z2287,Z2287⟩,(R u121 Z3048 121)⟩,⟨⟨Z652,(R (R Z4786 u32 32) u96 96),Z652,Z652⟩,⟨Z1823,Z5547,Z1823,Z1823⟩,Z2484,Z3452⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3733,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1056,Z5017,Z1056,Z1056⟩,⟨(R u71 Z2022 71),(R Z5690 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u114 Z2703 114)⟩,⟨⟨(R u71 Z326 71),(R (R Z4000 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z5307,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,⟨Z2220,Z6435,Z2220,Z2220⟩,Z2888⟩,⟨⟨Z523,(R (R Z4450 u32 32) u96 96),Z523,Z523⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5436 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2334,Z7259,Z2334,Z2334⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z704 u94 94),(R (R Z4827 u32 32) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1839,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1839,Z1839⟩,(R u121 (R u114 Z2538 114) 121),Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,(R (R Z5209 u32 32) u96 96),Z1118,Z1118⟩,⟨(R (R Z2079 u72 72) u100 100),Z5745,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,Z2764⟩,⟨⟨(R u1 Z401 1),(R (R Z4204 u32 32) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1387,(R (R Z5345 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2240,Z6864,Z2240,Z2240⟩,(R Z2926 u128 128)⟩,⟨⟨(R u28 Z563 28),(R Z4486 u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1712,Z5466,Z1712,Z1712⟩,⟨(R u126 Z2394 126),Z7470,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3322⟩,⟨⟨(R Z782 u32 32),Z4852,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1920,(R (R Z5609 u32 32) u96 96),Z1920,Z1920⟩,(R (R u114 (R Z2612 u82 82) 114) u122 122),Z3589⟩⟩,⟨⟨⟨Z163,Z3826,Z163,Z163⟩,⟨Z1198,(R (R Z5236 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z5794,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z2807 126)⟩,⟨⟨Z460,Z4308,Z460,Z460⟩,⟨Z1455,Z5369,Z1455,Z1455⟩,⟨Z2256,Z6895,Z2256,Z2256⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z597 u92 92),Z4668,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1788,(R (R Z5510 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2438,Z7808,Z2438,Z2438⟩,Z3385⟩,⟨⟨(R u65 Z856 65),Z4899,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1955,(R (R Z5630 u32 32) u96 96),Z1955,Z1955⟩,Z2646,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u92 92),(R (R Z4982 u32 32) u96 96),(R (R u84 (R Z1017 u82 82) 84) u92 92),(R (R u84 (R Z1017 u82 82) 84) u92 92)⟩,⟨(R u7 Z1993 7),(R Z5669 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2674⟩,⟨⟨Z293,Z3873,Z293,Z293⟩,⟨(R u121 Z1276 121),Z5268,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z6041,Z2196,Z2196⟩,(R u127 Z2859 127)⟩,⟨⟨Z491,(R (R (R Z4424 u32 32) u96 96) u100 100),Z491,Z491⟩,⟨(R u62 Z1518 62),Z5410,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2292 u100 100),Z7063,(R Z2292 u100 100),(R Z2292 u100 100)⟩,(R u121 Z3058 121)⟩,⟨⟨Z657,Z4795,Z657,Z657⟩,⟨Z1827,Z5556,Z1827,Z1827⟩,Z2491,Z3458⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,Z5034,Z1070,Z1070⟩,⟨Z2038,(R Z5703 u100 100),Z2038,Z2038⟩,Z2729⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z4021,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1341,Z5318,Z1341,Z1341⟩,⟨Z2225,Z6615,Z2225,Z2225⟩,(R Z2900 u64 64)⟩,⟨⟨(R Z541 u79 79),(R (R Z4456 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u1 Z1672 1),(R (R Z5441 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2345 u125 125),Z7298,(R Z2345 u125 125),(R Z2345 u125 125)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z714 7),(R (R Z4831 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1893,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1893,Z1893⟩,(R u121 Z2547 121),Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5213,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2083,Z5753,Z2083,Z2083⟩,(R Z2770 u125 125)⟩,⟨⟨(R u65 Z422 65),Z4244,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1391 u92 92),(R (R Z5350 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2244,Z6876,Z2244,Z2244⟩,(R u57 Z2935 57)⟩,⟨⟨Z574,Z4540,Z574,Z574⟩,⟨Z1743,Z5474,Z1743,Z1743⟩,⟨Z2406,(R Z7562 u82 82),Z2406,Z2406⟩,Z3335⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z4863,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1924,(R (R Z5614 u32 32) u96 96),Z1924,Z1924⟩,Z2620,Z3595⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3830,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R Z5240 u32 32) u96 96),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R Z2161 u46 46),Z5814,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨Z472,(R (R Z4320 u32 32) u96 96),Z472,Z472⟩,⟨Z1464,Z5377,Z1464,Z1464⟩,⟨Z2260,Z6899,Z2260,Z2260⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z615,Z4724,Z615,Z615⟩,⟨Z1803,(R (R Z5514 u32 32) u96 96),Z1803,Z1803⟩,⟨(R Z2449 u79 79),Z7825,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3422⟩,⟨⟨Z917,(R Z4925 u100 100),Z917,Z917⟩,⟨Z1963,(R (R Z5636 u32 32) u96 96),Z1963,Z1963⟩,Z2651,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u92 92),(R (R Z4987 u32 32) u96 96),(R (R u84 (R Z1022 u82 82) 84) u92 92),(R (R u84 (R Z1022 u82 82) 84) u92 92)⟩,⟨(R u71 Z2007 71),(R Z5676 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2690 u20 20) u50 50)⟩,⟨⟨(R Z297 u72 72),Z3877,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1282,Z5282,Z1282,Z1282⟩,⟨Z2206,Z6087,Z2206,Z2206⟩,(R u127 Z2865 127)⟩,⟨⟨Z500,(R (R Z4432 u32 32) u96 96),Z500,Z500⟩,⟨Z1565,(R (R Z5418 u32 32) u96 96),Z1565,Z1565⟩,⟨Z2310,Z7078,Z2310,Z2310⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z678 u46 46),(R Z4801 u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1831,Z5564,Z1831,Z1831⟩,(R Z2501 u128 128),Z3473⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,Z5049,Z1075,Z1075⟩,⟨Z2047,Z5715,Z2047,Z2047⟩,Z2741⟩,⟨⟨(R u7 Z340 7),Z4064,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1349 28),(R (R Z5327 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2232,Z6673,Z2232,Z2232⟩,Z2908⟩,⟨⟨Z546,(R (R Z4461 u32 32) u96 96),Z546,Z546⟩,⟨(R u65 Z1694 65),(R Z5449 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2380 126),Z7339,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u7 Z722 7),(R (R Z4836 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1898,(R (R Z5598 u32 32) u96 96),Z1898,Z1898⟩,(R u114 Z2587 114),Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1165 71),Z5219,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z5759,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 Z2780 62)⟩,⟨⟨(R u65 Z430 65),(R (R Z4263 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1398 28),(R Z5355 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2248,Z6886,Z2248,Z2248⟩,(R u57 Z2941 57)⟩,⟨⟨Z581,Z4556,Z581,Z581⟩,⟨Z1756,Z5486,Z1756,Z1756⟩,⟨(R Z2426 u63 63),Z7622,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3353⟩,⟨⟨Z811,Z4874,Z811,Z811⟩,⟨Z1931,(R (R Z5620 u32 32) u96 96),Z1931,Z1931⟩,Z2632,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3837,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1215 84),(R (R Z5245 u32 32) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2171,Z5835,Z2171,Z2171⟩,Z2826⟩,⟨⟨Z479,Z4340,Z479,Z479⟩,⟨Z1484,Z5383,Z1484,Z1484⟩,⟨Z2271,Z6924,Z2271,Z2271⟩,(R u57 Z3021 57)⟩,⟨⟨Z631,Z4746,Z631,Z631⟩,⟨(R Z1814 u100 100),(R (R Z5519 u32 32) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2463,Z7834,Z2463,Z2463⟩,Z3428⟩,⟨⟨(R Z943 u23 23),Z4947,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1972,(R (R Z5647 u32 32) u96 96),Z1972,Z1972⟩,Z2657,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1046 u23 23),(R Z4999 u100 100),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u71 Z2016 71),(R Z5682 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u114 Z2694 114)⟩,⟨⟨(R u7 Z310 7),(R Z3927 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u28 Z1299 28),Z5296,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2212,Z6219,Z2212,Z2212⟩,Z2874⟩,⟨⟨Z517,(R (R Z4440 u32 32) u96 96),Z517,Z517⟩,⟨(R (R Z1579 u23 23) u63 63),(R (R Z5432 u32 32) u96 96),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2323,Z7172,Z2323,Z2323⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R Z699 u94 94),Z4810,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1835,Z5581,Z1835,Z1835⟩,(R Z2506 u128 128),Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z5198,Z1079,Z1079⟩,⟨Z2055,Z5730,Z2055,Z2055⟩,Z2749⟩,⟨⟨(R u7 Z344 7),Z4116,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1381,(R (R Z5341 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2236,Z6713,Z2236,Z2236⟩,Z2916⟩,⟨⟨(R u28 Z554 28),(R Z4469 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1701 65),Z5460,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2388 126),Z7379,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z769,(R Z4842 u100 100),Z769,Z769⟩,⟨Z1905,(R (R Z5604 u32 32) u96 96),Z1905,Z1905⟩,(R (R u114 Z2607 114) u122 122),Z3581⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3822,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1172 71),Z5224,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2121 121),Z5781,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 Z2792 62)⟩,⟨⟨Z452,Z4286,Z452,Z452⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R Z5361 u100 100),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2252,Z6890,Z2252,Z2252⟩,(R u121 Z2955 121)⟩,⟨⟨Z590,Z4594,Z590,Z590⟩,⟨Z1765,Z5500,Z1765,Z1765⟩,⟨(R u127 Z2430 127),Z7674,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3373⟩,⟨⟨(R u65 Z849 65),Z4886,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1949 u46 46),(R (R Z5625 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2637,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5255 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,Z5863,Z2180,Z2180⟩,(R Z2848 u23 23)⟩,⟨⟨Z483,(R (R Z4370 u32 32) u96 96),Z483,Z483⟩,⟨(R (R Z1495 u94 94) u125 125),Z5393,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2278,Z6938,Z2278,Z2278⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z646 u79 79),(R (R Z4771 u32 32) u96 96),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1819,Z5539,Z1819,Z1819⟩,⟨(R (R Z2478 u46 46) u64 64),Z7844,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3445⟩,⟨⟨(R u84 Z950 84),Z4964,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1976,(R Z5656 u100 100),Z1976,Z1976⟩,Z2661,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3677,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1003 84),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1987 7),(R Z5665 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2666⟩,⟨⟨Z268,Z3863,Z268,Z268⟩,⟨(R u121 Z1270 121),Z5264,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u122 122),Z6015,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u127 Z2853 127)⟩,⟨⟨Z488,Z4416,Z488,Z488⟩,⟨(R u62 Z1507 62),Z5400,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2289 u100 100),Z7056,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z653,Z4790,Z653,Z653⟩,⟨Z1824,Z5548,Z1824,Z1824⟩,Z2485,Z3454⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1058,Z5019,Z1058,Z1058⟩,⟨(R u71 Z2023 71),(R Z5691 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u114 (R u84 Z2705 84) 114)⟩,⟨⟨(R u71 Z328 71),(R Z4002 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5308,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2222,Z6587,Z2222,Z2222⟩,Z2890⟩,⟨⟨Z529,(R (R Z4451 u32 32) u96 96),Z529,Z529⟩,⟨Z1659,(R (R Z5438 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2336,Z7274,Z2336,Z2336⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z707 7),(R (R Z4828 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1871,Z1871⟩,(R u121 (R u114 Z2541 114) 121),Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5210 u100 100),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R Z2080 u72 72),Z5747,(R Z2080 u72 72),(R Z2080 u72 72)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u65 Z415 65),Z4212,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1388 u92 92),(R (R Z5347 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2241,Z6865,Z2241,Z2241⟩,(R Z2929 u128 128)⟩,⟨⟨(R u28 Z565 28),(R Z4487 u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1723,Z5468,Z1723,Z1723⟩,⟨Z2401,Z7479,Z2401,Z2401⟩,Z3325⟩,⟨⟨(R Z783 u32 32),Z4856,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1921,(R (R Z5610 u32 32) u96 96),Z1921,Z1921⟩,Z2613,Z3591⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3827,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R Z5237 u32 32) u96 96),(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨Z2131,Z5800,Z2131,Z2131⟩,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨Z467,(R (R Z4317 u32 32) u96 96),Z467,Z467⟩,⟨Z1458,Z5370,Z1458,Z1458⟩,⟨Z2257,Z6896,Z2257,Z2257⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z598 u92 92),Z4704,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1789,(R (R Z5511 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u127 Z2439 127),Z7821,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3386⟩,⟨⟨(R Z859 u82 82),Z4901,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1957,(R (R Z5633 u32 32) u96 96),Z1957,Z1957⟩,Z2647,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u92 92),(R (R Z4983 u32 32) u96 96),(R (R u84 (R Z1018 u82 82) 84) u92 92),(R (R u84 (R Z1018 u82 82) 84) u92 92)⟩,⟨(R u7 Z1995 7),(R Z5670 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2683⟩,⟨⟨(R Z294 u72 72),Z3874,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u121 Z1277 121),Z5273,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z6043,Z2198,Z2198⟩,(R u127 Z2860 127)⟩,⟨⟨Z492,(R (R Z4426 u32 32) u96 96),Z492,Z492⟩,⟨(R u62 Z1519 62),Z5412,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2293 u100 100),Z7064,(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u121 Z3059 121)⟩,⟨⟨Z663,Z4796,Z663,Z663⟩,⟨Z1828,Z5557,Z1828,Z1828⟩,Z2493,Z3469⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,Z5037,Z1072,Z1072⟩,⟨Z2041,(R Z5705 u100 100),Z2041,Z2041⟩,Z2735⟩,⟨⟨(R u7 Z335 7),Z4022,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1343 28),Z5320,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2226,Z6639,Z2226,Z2226⟩,(R Z2902 u64 64)⟩,⟨⟨Z543,(R (R Z4457 u32 32) u96 96),Z543,Z543⟩,⟨(R u1 Z1675 1),(R Z5444 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2346 u125 125),Z7299,(R Z2346 u125 125),(R Z2346 u125 125)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z716 7),(R (R Z4833 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1894,(R (R (R Z5594 u32 32) u96 96) u100 100),Z1894,Z1894⟩,(R u121 Z2548 121),Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1158 71),Z5214,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z5754,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z424 65),Z4248,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1392 u92 92),(R Z5352 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2245,Z6879,Z2245,Z2245⟩,(R u57 Z2936 57)⟩,⟨⟨Z576,Z4541,Z576,Z576⟩,⟨(R u114 Z1744 114),Z5476,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2408,Z7599,Z2408,Z2408⟩,Z3337⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z4864,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1925,(R (R Z5615 u32 32) u96 96),Z1925,Z1925⟩,Z2621,Z3596⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3831,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R Z5242 u32 32) u96 96),(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,⟨(R Z2162 u46 46),Z5819,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨Z473,(R Z4322 u100 100),Z473,Z473⟩,⟨Z1469,Z5378,Z1469,Z1469⟩,⟨Z2261,Z6900,Z2261,Z2261⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z620,Z4734,Z620,Z620⟩,⟨Z1805,(R (R Z5516 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2454,Z7827,Z2454,Z2454⟩,Z3424⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z4927,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1965,(R (R Z5643 u32 32) u96 96),Z1965,Z1965⟩,Z2652,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z4988 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R Z5677 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2691 u20 20)⟩,⟨⟨Z298,Z3878,Z298,Z298⟩,⟨Z1288,Z5283,Z1288,Z1288⟩,⟨Z2207,Z6151,Z2207,Z2207⟩,(R u127 Z2866 127)⟩,⟨⟨Z503,(R (R Z4434 u32 32) u96 96),Z503,Z503⟩,⟨(R (R Z1574 u23 23) u32 32),Z5424,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R Z2316 u46 46),Z7154,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R Z3092 u64 64)⟩,⟨⟨Z679,Z4803,Z679,Z679⟩,⟨Z1832,Z5567,Z1832,Z1832⟩,(R Z2503 u128 128),Z3475⟩⟩,⟨⟨⟨Z35,Z3757,Z35,Z35⟩,⟨Z1076,Z5054,Z1076,Z1076⟩,⟨Z2052,Z5722,Z2052,Z2052⟩,Z2743⟩,⟨⟨(R u7 Z341 7),(R (R Z4070 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,Z5333,Z1358,Z1358⟩,⟨Z2233,Z6675,Z2233,Z2233⟩,Z2910⟩,⟨⟨Z551,(R (R Z4462 u32 32) u96 96),Z551,Z551⟩,⟨(R u65 Z1695 65),(R Z5451 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2382 126),Z7349,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z723 7),(R Z4838 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1899,(R (R Z5599 u32 32) u96 96),Z1899,Z1899⟩,(R u114 Z2589 114),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1167 71),Z5220,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5766,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z2781 62)⟩,⟨⟨(R u65 Z431 65),(R (R Z4264 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1404 28),(R Z5356 u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2249,(R Z6887 u82 82),Z2249,Z2249⟩,(R u57 Z2942 57)⟩,⟨⟨Z583,Z4562,Z583,Z583⟩,⟨(R u114 Z1757 114),Z5489,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2427 u63 63),Z7623,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3355⟩,⟨⟨(R u1 Z814 1),Z4878,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R (R Z5621 u32 32) u96 96),Z1937,Z1937⟩,Z2633,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3839,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1221 84),(R Z5248 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2173,Z5845,Z2173,Z2173⟩,Z2831⟩,⟨⟨Z480,Z4344,Z480,Z480⟩,⟨Z1485,Z5387,Z1485,Z1485⟩,⟨Z2272,Z6927,Z2272,Z2272⟩,(R u57 Z3022 57)⟩,⟨⟨Z632,Z4747,Z632,Z632⟩,⟨(R Z1815 u100 100),(R Z5530 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2472,Z7835,Z2472,Z2472⟩,Z3430⟩,⟨⟨(R u84 Z945 84),Z4948,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1973,(R (R Z5648 u32 32) u96 96),Z1973,Z1973⟩,Z2658,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1049 u23 23),(R Z5000 u100 100),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u71 Z2018 71),(R Z5684 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u114 (R u84 Z2696 84) 114)⟩,⟨⟨(R u7 Z315 7),Z3986,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1300 28),Z5303,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2214,Z6279,Z2214,Z2214⟩,Z2878⟩,⟨⟨Z518,(R (R Z4441 u32 32) u96 96),Z518,Z518⟩,⟨(R u127 Z1592 127),(R (R Z5433 u32 32) u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2325,Z7197,Z2325,Z2325⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z701 u94 94),(R (R Z4813 u32 32) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1836,Z5582,Z1836,Z1836⟩,Z2507,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1081,Z5204,Z1081,Z1081⟩,⟨Z2059,Z5734,Z2059,Z2059⟩,Z2757⟩,⟨⟨Z387,Z4196,Z387,Z387⟩,⟨Z1384,(R (R Z5342 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2237,Z6759,Z2237,Z2237⟩,Z2920⟩,⟨⟨Z555,(R Z4474 u100 100),Z555,Z555⟩,⟨(R u65 Z1703 65),Z5461,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2390 126),Z7384,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z771,(R Z4844 u100 100),Z771,Z771⟩,⟨Z1909,(R (R Z5605 u32 32) u96 96),Z1909,Z1909⟩,(R (R u114 (R Z2608 u82 82) 114) u122 122),Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),Z5232,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2123 121),Z5784,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z2800 126)⟩,⟨⟨Z453,Z4288,Z453,Z453⟩,⟨Z1447,Z5363,Z1447,Z1447⟩,⟨Z2253,Z6892,Z2253,Z2253⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z593 u92 92),Z4596,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1771,Z5504,Z1771,Z1771⟩,⟨Z2432,Z7683,Z2432,Z2432⟩,Z3376⟩,⟨⟨(R u65 Z851 65),Z4887,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1950 u46 46),(R (R Z5627 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2642,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5256 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2183 u122 122),Z5864,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R Z2849 u23 23) u63 63)⟩,⟨⟨Z484,(R (R Z4372 u32 32) u96 96),Z484,Z484⟩,⟨(R (R Z1496 u94 94) u125 125),Z5394,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2280,Z6976,Z2280,Z2280⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z647 u79 79),(R Z4772 u100 100),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1820,Z5540,Z1820,Z1820⟩,(R (R Z2480 u46 46) u64 64),Z3446⟩,⟨⟨(R u84 Z952 84),(R (R Z4966 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1977,(R Z5660 u100 100),Z1977,Z1977⟩,Z2662,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1006 84),(R (R Z4980 u32 32) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1990 7),(R Z5667 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2671⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨(R u121 Z1271 121),Z5265,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,Z6029,Z2189,Z2189⟩,(R u127 Z2856 127)⟩,⟨⟨Z489,(R (R (R Z4422 u32 32) u96 96) u100 100),Z489,Z489⟩,⟨(R u62 Z1509 62),Z5401,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2290 u100 100),Z7059,(R Z2290 u100 100),(R Z2290 u100 100)⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z654,Z4792,Z654,Z654⟩,⟨Z1825,Z5549,Z1825,Z1825⟩,Z2487,Z3455⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,Z5027,Z1064,Z1064⟩,⟨Z2024,(R Z5700 u100 100),Z2024,Z2024⟩,(R u114 (R u84 Z2707 84) 114)⟩,⟨⟨(R u71 Z329 71),Z4010,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5310,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2223,Z6603,Z2223,Z2223⟩,Z2897⟩,⟨⟨Z535,(R (R Z4452 u32 32) u96 96),Z535,Z535⟩,⟨(R u1 Z1663 1),(R (R Z5439 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2342 u125 125),Z7283,(R Z2342 u125 125),(R Z2342 u125 125)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z710 7),(R (R Z4829 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1874,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1874,Z1874⟩,(R u121 (R u114 Z2542 114) 121),Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5211,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R (R Z2081 u72 72) u100 100),Z5748,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u65 Z418 65),Z4220,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1389 u92 92),(R (R Z5348 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2242,Z6867,Z2242,Z2242⟩,(R Z2930 u128 128)⟩,⟨⟨(R u28 Z566 28),(R Z4494 u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1727,Z5471,Z1727,Z1727⟩,⟨Z2402,(R Z7548 u82 82),Z2402,Z2402⟩,Z3326⟩,⟨⟨Z797,Z4857,Z797,Z797⟩,⟨Z1922,(R (R Z5612 u32 32) u96 96),Z1922,Z1922⟩,Z2616,Z3593⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3828,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R Z5238 u32 32) u96 96),(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z1204 u20 20) u23 23) u32 32)⟩,⟨(R Z2157 u46 46),Z5809,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u126 Z2812 126)⟩,⟨⟨Z469,(R (R Z4318 u32 32) u96 96),Z469,Z469⟩,⟨Z1459,Z5371,Z1459,Z1459⟩,⟨Z2258,Z6897,Z2258,Z2258⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z599,Z4712,Z599,Z599⟩,⟨Z1790,(R (R Z5512 u32 32) u96 96),Z1790,Z1790⟩,⟨(R u127 Z2441 127),Z7822,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3388⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z4921,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1961,(R (R Z5634 u32 32) u96 96),Z1961,Z1961⟩,Z2648,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R Z4984 u32 32) u96 96),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u7 Z1996 7),(R Z5672 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2688 u20 20) u50 50)⟩,⟨⟨(R Z295 u72 72),Z3875,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u121 Z1279 121),Z5274,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,Z6081,Z2200,Z2200⟩,(R u127 Z2862 127)⟩,⟨⟨Z493,(R (R Z4428 u32 32) u96 96),Z493,Z493⟩,⟨(R u62 Z1520 62),Z5413,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2294 u100 100),Z7070,(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R u121 Z3060 121)⟩,⟨⟨Z664,Z4797,Z664,Z664⟩,⟨Z1829,Z5559,Z1829,Z1829⟩,Z2495,Z3471⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3752,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1073,Z5040,Z1073,Z1073⟩,⟨Z2042,Z5713,Z2042,Z2042⟩,Z2738⟩,⟨⟨(R u7 Z336 7),Z4023,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1346 28),Z5324,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2228,Z6653,Z2228,Z2228⟩,(R Z2903 u64 64)⟩,⟨⟨(R Z544 u79 79),(R (R Z4458 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u65 Z1689 65),(R Z5445 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2347 u125 125),Z7303,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u7 Z719 7),(R (R Z4834 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1895,(R (R (R Z5595 u32 32) u96 96) u100 100),Z1895,Z1895⟩,(R u121 Z2550 121),Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1161 71),Z5215,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5756,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2772⟩,⟨⟨(R u65 Z427 65),Z4254,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5353 u100 100),Z1393,Z1393⟩,⟨Z2246,Z6884,Z2246,Z2246⟩,(R u57 Z2938 57)⟩,⟨⟨Z577,Z4544,Z577,Z577⟩,⟨(R u114 Z1746 114),Z5479,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2423,Z7612,Z2423,Z2423⟩,Z3351⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z4866,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z1927,(R (R Z5617 u32 32) u96 96),Z1927,Z1927⟩,Z2623,Z3606⟩⟩,⟨⟨⟨Z194,Z3833,Z194,Z194⟩,⟨(R u84 Z1209 84),(R (R Z5243 u32 32) u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2164,Z5821,Z2164,Z2164⟩,(R u126 Z2818 126)⟩,⟨⟨Z476,(R Z4323 u100 100),Z476,Z476⟩,⟨Z1470,Z5379,Z1470,Z1470⟩,⟨Z2262,Z6920,Z2262,Z2262⟩,Z3018⟩,⟨⟨Z621,Z4735,Z621,Z621⟩,⟨Z1808,(R (R Z5517 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2459,Z7828,Z2459,Z2459⟩,Z3425⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z4935,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1968,(R (R Z5644 u32 32) u96 96),Z1968,Z1968⟩,Z2655,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,(R (R Z4989 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R Z5678 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z2692 u20 20) u50 50)⟩,⟨⟨(R u7 Z304 7),Z3879,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1290 28),Z5290,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2209,Z6155,Z2209,Z2209⟩,(R u127 Z2868 127)⟩,⟨⟨Z514,(R (R Z4436 u32 32) u96 96),Z514,Z514⟩,⟨(R (R Z1576 u32 32) u63 63),Z5429,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R Z2318 u46 46),Z7158,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z680,Z4804,Z680,Z680⟩,⟨Z1833,Z5570,Z1833,Z1833⟩,(R Z2504 u128 128),Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z5195 u32 32) u96 96),Z1077,Z1077⟩,⟨Z2053,Z5723,Z2053,Z2053⟩,Z2744⟩,⟨⟨(R u7 Z342 7),(R (R Z4072 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,Z5338,Z1378,Z1378⟩,⟨Z2234,Z6691,Z2234,Z2234⟩,Z2911⟩,⟨⟨(R u28 Z552 28),(R (R Z4463 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u65 Z1698 65),(R Z5452 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2384 126),Z7364,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z725 7),(R Z4839 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1900,(R (R Z5601 u32 32) u96 96),Z1900,Z1900⟩,(R u114 Z2592 114),Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3818,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5222 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5772,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z2786 62)⟩,⟨⟨Z436,(R Z4266 u100 100),Z436,Z436⟩,⟨(R u28 Z1410 28),(R Z5359 u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2250,Z6888,Z2250,Z2250⟩,(R u57 Z2943 57)⟩,⟨⟨Z585,Z4564,Z585,Z585⟩,⟨(R u114 Z1758 114),Z5490,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2428,Z7671,Z2428,Z2428⟩,Z3357⟩,⟨⟨(R u1 Z817 1),Z4881,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1945 u46 46),(R (R Z5622 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2634,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3840,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1232 u72 72) u96 96),(R Z5253 u100 100),(R (R Z1232 u72 72) u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨Z2175,Z5848,Z2175,Z2175⟩,Z2837⟩,⟨⟨Z481,Z4356,Z481,Z481⟩,⟨Z1487,Z5388,Z1487,Z1487⟩,⟨Z2274,Z6928,Z2274,Z2274⟩,(R u57 Z3032 57)⟩,⟨⟨Z635,Z4749,Z635,Z635⟩,⟨(R Z1816 u100 100),Z5532,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7838,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3441⟩,⟨⟨(R u84 Z947 84),Z4950,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1974,(R (R Z5650 u32 32) u96 96),Z1974,Z1974⟩,Z2659,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1051,Z5010,Z1051,Z1051⟩,⟨(R u71 Z2019 71),(R Z5685 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u84 Z2699 84)⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z3990,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u28 Z1302 28),Z5304,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2217,Z6335,Z2217,Z2217⟩,Z2884⟩,⟨⟨Z519,(R (R Z4442 u32 32) u96 96),Z519,Z519⟩,⟨(R u127 Z1594 127),(R (R Z5434 u32 32) u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2326,Z7215,Z2326,Z2326⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z702 u94 94),Z4822,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1837,Z5584,Z1837,Z1837⟩,(R u57 Z2518 57),Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,Z5205,Z1088,Z1088⟩,⟨Z2070,Z5736,Z2070,Z2070⟩,Z2758⟩,⟨⟨(R u1 Z389 1),(R (R Z4201 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1385,(R (R Z5343 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2238,Z6775,Z2238,Z2238⟩,Z2923⟩,⟨⟨(R u28 Z556 28),(R Z4478 u100 100),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u65 Z1704 65),Z5462,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2391 126),Z7394,(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z773,(R Z4846 u100 100),Z773,Z773⟩,⟨Z1914,(R (R Z5606 u32 32) u96 96),Z1914,Z1914⟩,(R (R u114 (R Z2610 u82 82) 114) u122 122),Z3585⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨(R u71 Z1175 71),Z5233,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2125 121),Z5786,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u114 Z2803 114) 126)⟩,⟨⟨Z456,Z4302,Z456,Z456⟩,⟨Z1449,Z5365,Z1449,Z1449⟩,⟨Z2254,Z6893,Z2254,Z2254⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z595 u92 92),Z4616,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1773,Z5506,Z1773,Z1773⟩,⟨(R u127 Z2433 127),Z7783,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3382⟩,⟨⟨(R u65 Z853 65),Z4895,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,(R (R Z5628 u32 32) u96 96),Z1951,Z1951⟩,Z2643,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z5258,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2185 u122 122),Z5866,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R (R Z2850 u23 23) u63 63)⟩,⟨⟨Z485,Z4392,Z485,Z485⟩,⟨(R (R Z1497 u94 94) u125 125),Z5395,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2281,Z6987,Z2281,Z2281⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z649 u79 79),Z4774,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1821,Z5542,Z1821,Z1821⟩,Z2481,Z3447⟩,⟨⟨Z958,(R Z4967 u100 100),Z958,Z958⟩,⟨(R u7 Z1981 7),(R Z5661 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2663,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33738 ok33738)
