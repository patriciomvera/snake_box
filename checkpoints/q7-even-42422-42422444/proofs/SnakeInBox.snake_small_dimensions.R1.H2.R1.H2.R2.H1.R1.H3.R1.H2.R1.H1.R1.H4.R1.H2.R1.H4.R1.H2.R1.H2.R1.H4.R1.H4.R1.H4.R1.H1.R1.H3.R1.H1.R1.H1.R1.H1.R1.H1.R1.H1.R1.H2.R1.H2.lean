import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s14047 : Store4 := (node (node (node (node (node (lf 155653) (lf 57729796874249) (lf 109957203165242) (lf 155653)) (node (lf 5436088337) (lf 105785658223678075989245982) (lf 76974940848136) (lf 5436088337)) (node (lf 87045020344130017658339344) (lf 3350935) (lf 122056126218266) (lf 87045020344130017658339344)) (node (lf 1450033) (lf 3449251) (lf 852048) (lf 1450033))) (node (node (lf 1409359877) (lf 112713566560397) (lf 1080990361923141690) (lf 1409359877)) (node (lf 46732801155093) (lf 61029808136231) (lf 130851011411976) (lf 46732801155093)) (node (lf 98967590576290) (lf 3277079) (lf 11006509092) (lf 98967590576290)) (node (lf 1507478) (lf 85766202163224) (lf 122052770775120) (lf 1507478))) (node (node (lf 79791760533807327459983364) (lf 16040714443) (lf 1032256) (lf 79791760533807327459983364)) (node (lf 50029725442067) (lf 110621361578709332567638062) (lf 91269397528596) (lf 50029725442067)) (node (lf 57727649128457) (lf 3473717) (lf 11409080362) (lf 57727649128457)) (node (lf 96114251527134608856825886) (lf 918820090991296540) (lf 96114251527134608856825886) (lf 96114251527134608856825886))) (node (node (lf 95118293082253) (lf 52232641470535) (lf 868442) (lf 95118293082253)) (node (lf 88521223397517) (lf 811091) (lf 111060741341206) (lf 88521223397517)) (node (lf 97318390292621) (lf 3490133) (lf 655422) (lf 97318390292621)) (node (lf 117111747322053) (lf 8456454184) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 286739) (lf 50032947060803) (lf 1080976068271767610) (lf 286739)) (node (lf 11879456909) (lf 7181475939) (lf 87970057289736) (lf 11879456909)) (node (lf 2617548835) (lf 3293449) (lf 93469226123296) (lf 2617548835)) (node (lf 91882494649641645491191824) (lf 475143) (lf 15972810856) (lf 91882494649641645491191824))) (node (node (lf 2483134469) (lf 1695823) (lf 131949851967546) (lf 2483134469)) (node (lf 10256524826167014998022) (lf 15973802150) (lf 91268860657676) (lf 10256524826167014998022)) (node (lf 10847144907794593103878) (lf 3244321) (lf 96768163708966) (lf 10847144907794593103878)) (node (lf 35737953542169) (lf 6040272920) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 109960827576454) (lf 101553901283135817486237712) (lf 8456585280) (lf 109960827576454)) (node (lf 85231410240267290920763402) (lf 16108085454) (lf 9932685332) (lf 85231410240267290920763402)) (node (lf 58827831894059) (lf 3277119) (lf 11409358890) (lf 58827831894059)) (node (lf 4362592305) (lf 10470015004) (lf 4362592305) (lf 4362592305))) (node (node (lf 112161729937549) (lf 1777753) (lf 126452293746778) (lf 112161729937549)) (node (lf 87971467575436) (lf 8523735103) (lf 130851950936086) (lf 87971467575436)) (node (lf 95119165653132) (lf 3318163) (lf 122058944790596) (lf 95119165653132)) (node (lf 98531217785703672605851654) (lf 94565114052652) (lf 98531217785703672605851654) (lf 98531217785703672605851654)))) (node (node (node (lf 1204359) (lf 99740291233317385855918090) (lf 737338) (lf 1204359)) (node (lf 1204243) (lf 1603336999258325028) (lf 96766150443016) (lf 1204243)) (node (lf 11476967587) (lf 3162383) (lf 10738073632) (lf 11476967587)) (node (lf 16107577488) (lf 524299) (lf 999873891047030792) (lf 16107577488))) (node (node (lf 319495) (lf 7449747535) (lf 14362001472) (lf 319495)) (node (lf 18143619768341) (lf 1630363545429098570) (lf 9395814412) (lf 18143619768341)) (node (lf 22542605918217) (lf 3227943) (lf 111061815083046) (lf 22542605918217)) (node (lf 34638576115739) (lf 524312) (lf 34638576115739) (lf 34638576115739))) (node (node (lf 352267) (lf 6107603027) (lf 1080976069211586636) (lf 352267)) (node (lf 1278107) (lf 7584211025) (lf 84672461881366) (lf 1278107)) (node (lf 1409195) (lf 3227975) (lf 111062486171696) (lf 1409195)) (node (lf 4765294659) (lf 1080949679992946716) (lf 4765294659) (lf 4765294659))) (node (node (lf 13825605766) (lf 136903762026697) (lf 15301853284) (lf 13825605766)) (node (lf 4228128799) (lf 1040497) (lf 93468823470106) (lf 4228128799)) (node (lf 4228259887) (lf 3539301) (lf 14898937926) (lf 4228259887)) (node (lf 44535120453701) (lf 12080463924) (lf 44535120453701) (lf 44535120453701)))) (node (node (node (lf 1597587) (lf 13826089154) (lf 131948912263226) (lf 1597587)) (node (lf 10134659219) (lf 61029942616135) (lf 111059801817096) (lf 10134659219)) (node (lf 55528894308389) (lf 3293455) (lf 96768029491236) (lf 55528894308389)) (node (lf 1387139475112755220) (lf 9060728922) (lf 999906875724660804) (lf 1387139475112755220))) (node (node (lf 1368199) (lf 6375989319) (lf 15301640256) (lf 1368199)) (node (lf 31337759285257) (lf 62129856929895) (lf 130851279847436) (lf 31337759285257)) (node (lf 26940786647049) (lf 3457325) (lf 11140923430) (lf 26940786647049)) (node (lf 1414162721943142426) (lf 1032216) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 80999653353768227677749252) (lf 1531270608053633044) (lf 125358687682646) (lf 80999653353768227677749252)) (node (lf 18143888236565) (lf 1974510) (lf 93468555034646) (lf 18143888236565)) (node (lf 26941055131661) (lf 3195211) (lf 12348538936) (lf 26941055131661)) (node (lf 55531042054213) (lf 6040272936) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 2214731785) (lf 1826911) (lf 1080990361923174502) (lf 2214731785)) (node (lf 4228112407) (lf 3187075) (lf 107762474844186) (lf 4228112407)) (node (lf 7449468971) (lf 3309935) (lf 122059347443786) (lf 7449468971)) (node (lf 44535120453641) (lf 524346) (lf 44535120453641) (lf 44535120453641))))) (node (node (node (node (lf 286725) (lf 119310502109321) (lf 112156226453562) (lf 286725)) (node (lf 5436219409) (lf 1827030) (lf 81372987424776) (lf 5436219409)) (node (lf 10625612834976808796176) (lf 3178761) (lf 10335617050) (lf 10625612834976808796176)) (node (lf 62125695672361) (lf 3187075) (lf 15972810832) (lf 62125695672361))) (node (node (lf 2483101701) (lf 13758972100) (lf 126452293746746) (lf 2483101701)) (node (lf 46732801187861) (lf 1949927) (lf 81373255860236) (lf 46732801187861)) (node (lf 10846892702916925472774) (lf 3293463) (lf 122056797306916) (lf 10846892702916925472774)) (node (lf 1360022) (lf 327704) (lf 1360022) (lf 1360022))) (node (node (lf 79791760605864921497911300) (lf 16040845519) (lf 1080990361923141696) (lf 79791760605864921497911300)) (node (lf 50031738724379) (lf 110621361578709332299202606) (lf 93468420816916) (lf 50031738724379)) (node (lf 57728185999369) (lf 3506485) (lf 111062083518506) (lf 57728185999369)) (node (lf 11732696719070832476190) (lf 954848888547180572) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 112710479126669) (lf 52232641372183) (lf 1032282) (lf 112710479126669)) (node (lf 86322065875085) (lf 1666396739890462770) (lf 10066984982) (lf 86322065875085)) (node (lf 95119232770189) (lf 3539285) (lf 14898937918) (lf 95119232770189)) (node (lf 125908377247941) (lf 868392) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 548883) (lf 58829979623499) (lf 112158642372666) (lf 548883)) (node (lf 10805715081) (lf 1603338648727339076) (lf 90169080578056) (lf 10805715081)) (node (lf 2885984291) (lf 3178765) (lf 96767761055776) (lf 2885984291)) (node (lf 91882494649641645491159056) (lf 7114014727) (lf 74773770518536) (lf 91882494649641645491159056))) (node (node (lf 4630683653) (lf 5436465227) (lf 13422362688) (lf 4630683653)) (node (lf 84023517438318590189256710) (lf 57731273498665) (lf 93467883945996) (lf 84023517438318590189256710)) (node (lf 15503515811) (lf 3277089) (lf 11140579366) (lf 15503515811)) (node (lf 31339638497305) (lf 7114014744) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 13422895238) (lf 12396716465226540220432) (lf 131949851967552) (lf 13422895238)) (node (lf 85232590831888008332066826) (lf 16040902862) (lf 111060607123476) (lf 85232590831888008332066826)) (node (lf 90067113590792198824411146) (lf 3547567) (lf 130853293113386) (lf 90067113590792198824411146)) (node (lf 4362592289) (lf 1035913683316555804) (lf 4362592289) (lf 4362592289))) (node (node (lf 81605370723245044590002182) (lf 48934106603545) (lf 131948912394330) (lf 81605370723245044590002182)) (node (lf 87971467526284) (lf 8523604031) (lf 87971265249306) (lf 87971467526284)) (node (lf 96768634421388) (lf 3514795) (lf 130855037943876) (lf 96768634421388)) (node (lf 98531217821735768226848774) (lf 963864886713696300) (lf 98531217821735768226848774) (lf 98531217821735768226848774)))) (node (node (node (lf 1335431) (lf 99740291233317385788735498) (lf 125351037190202) (lf 1335431)) (node (lf 1543675923) (lf 1876164) (lf 101164197019656) (lf 1543675923)) (node (lf 11476983971) (lf 3211535) (lf 122056528871456) (lf 11476983971)) (node (lf 3959857203) (lf 14362001419) (lf 81370840285204) (lf 3959857203))) (node (node (lf 581639) (lf 5302214727) (lf 737344) (lf 581639)) (node (lf 13745439023113) (lf 1630363545429098538) (lf 111060070252556) (lf 13745439023113)) (node (lf 26940786663433) (lf 3309863) (lf 11140726822) (lf 26940786663433)) (node (lf 34638576050203) (lf 7114063896) (lf 34638576050203) (lf 34638576050203))) (node (node (lf 614411) (lf 6107619411) (lf 14228111444) (lf 614411)) (node (lf 10470252690) (lf 7584210993) (lf 87970996813846) (lf 10470252690)) (node (lf 11544125602) (lf 3260743) (lf 11811815472) (lf 11544125602)) (node (lf 5033746499) (lf 85770363551772) (lf 5033746499) (lf 5033746499))) (node (node (lf 1140957193) (lf 52232909905947) (lf 1032298) (lf 1140957193)) (node (lf 2080595991) (lf 1040449) (lf 96767358402586) (lf 2080595991)) (node (lf 7449485359) (lf 3441003) (lf 852038) (lf 7449485359)) (node (lf 57729259987013) (lf 12080627764) (lf 57729259987013) (lf 57729259987013)))) (node (node (node (lf 1597603) (lf 1679437) (lf 8456454202) (lf 1597603)) (node (lf 10403094675) (lf 57731273252903) (lf 9127460872) (lf 10403094675)) (node (lf 55528894341157) (lf 3326223) (lf 11006361636) (lf 55528894341157)) (node (lf 12349513876) (lf 1032203) (lf 999906876395864132) (lf 12349513876))) (node (node (lf 1122313) (lf 7449731143) (lf 868416) (lf 1122313)) (node (lf 1269787) (lf 69826572574827) (lf 82473304375316) (lf 1269787)) (node (lf 31338833158153) (lf 3178801) (lf 130853024677926) (lf 31338833158153)) (node (lf 69823350956091) (lf 131948912394264) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 81000833945388945089052676) (lf 1531272257522401300) (lf 14362329174) (lf 81000833945388945089052676)) (node (lf 18143888236557) (lf 16175186096) (lf 96767089967126) (lf 18143888236557)) (node (lf 1351106279510458404) (lf 3244363) (lf 13153894462) (lf 1351106279510458404)) (node (lf 55531042086981) (lf 8456192040) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 3288473609) (lf 69825364451415) (lf 1080990362862747750) (lf 3288473609)) (node (lf 6375596055) (lf 3195139) (lf 10335338522) (lf 6375596055)) (node (lf 4228243495) (lf 3482023) (lf 13556842570) (lf 4228243495)) (node (lf 48933166964745) (lf 7114063930) (lf 48933166964745) (lf 48933166964745))))) (node (node (node (node (lf 548869) (lf 13490487432) (lf 1035940071326974010) (lf 548869)) (node (lf 9731940489) (lf 1827022) (lf 82472499068936) (lf 9731940489)) (node (lf 1319056) (lf 3211529) (lf 130852219371546) (lf 1319056)) (node (lf 91880723694654925561987088) (lf 3219847) (lf 14899019870) (lf 91880723694654925561987088))) (node (node (lf 4630585349) (lf 13758972044) (lf 131948912394298) (lf 4630585349)) (node (lf 116558702747794) (lf 15973802150) (lf 84671790792716) (lf 116558702747794)) (node (lf 88859811084653856798556166) (lf 3195163) (lf 130852890460196) (lf 88859811084653856798556166)) (node (lf 1515577) (lf 12080021528) (lf 1515577) (lf 1515577))) (node (node (lf 9664798854) (lf 130856783569098) (lf 131948912394304) (lf 9664798854)) (node (lf 50031738740763) (lf 132507192058063) (lf 96766955749396) (lf 50031738740763)) (node (lf 1400875) (lf 3522869) (lf 11409162282) (lf 1400875)) (node (lf 35738356228145) (lf 10469507100) (lf 35738356228145) (lf 35738356228145))) (node (node (lf 112711552966797) (lf 14899937495) (lf 126450951569498) (lf 112711552966797)) (node (lf 88521223348365) (lf 2040024) (lf 122055857782806) (lf 88521223348365)) (node (lf 97318390243469) (lf 3359067) (lf 852030) (lf 97318390243469)) (node (lf 56630687883331) (lf 1032232) (lf 56630687883331) (lf 56630687883331)))) (node (node (node (lf 548899) (lf 58829979607107) (lf 117653784674362) (lf 548899)) (node (lf 11879456905) (lf 1603338648727339044) (lf 91268592222216) (lf 11879456905)) (node (lf 2886000675) (lf 3195149) (lf 10737926176) (lf 2886000675)) (node (lf 132503030833297) (lf 9060728890) (lf 999873890375745544) (lf 132503030833297))) (node (node (lf 73735) (lf 5436465223) (lf 13690830912) (lf 73735)) (node (lf 10256777031044682629126) (lf 57731139051561) (lf 96766418878476) (lf 10256777031044682629126)) (node (lf 126455045701766) (lf 3178789) (lf 107763280150566) (lf 126455045701766)) (node (lf 35737953443865) (lf 8456192024) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 13422952585) (lf 12396716465226540187664) (lf 13422805064) (lf 13422952585)) (node (lf 85232590957989897477251082) (lf 1974385) (lf 9932767252) (lf 85232590957989897477251082)) (node (lf 90068884532267570048622602) (lf 3162439) (lf 11811668016) (lf 90068884532267570048622602)) (node (lf 4362477601) (lf 8855473069064303984668) (lf 4362477601) (lf 4362477601))) (node (node (lf 1695889) (lf 136903762043093) (lf 8456585306) (lf 1695889)) (node (lf 2214846491) (lf 69826438225983) (lf 90170288537626) (lf 2214846491)) (node (lf 3288719403) (lf 3424613) (lf 13556596806) (lf 3288719403)) (node (lf 98531217821735768159698950) (lf 94566456573996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)))) (node (node (node (lf 1597575) (lf 13826097355) (lf 126450683035706) (lf 1597575)) (node (lf 1812111379) (lf 1876132) (lf 9127313416) (lf 1812111379)) (node (lf 1351717) (lf 3244303) (lf 130852622024736) (lf 1351717)) (node (lf 1482805) (lf 117656200593419) (lf 87967910051872) (lf 1482805))) (node (node (lf 1122439) (lf 6375989323) (lf 126450683035712) (lf 1122439)) (node (lf 18143619768329) (lf 1630361895557480490) (lf 9395896332) (lf 18143619768329)) (node (lf 57727649128487) (lf 3195179) (lf 118758396592166) (lf 57727649128487)) (node (lf 1414164371814629418) (lf 14362001432) (lf 1414164371814629418) (lf 1414164371814629418))) (node (node (lf 1155085) (lf 1531272257522516036) (lf 117654858448982) (lf 1155085)) (node (lf 1269906) (lf 62129856716849) (lf 90170020102166) (lf 1269906)) (node (lf 1400994) (lf 3293511) (lf 122057602613296) (lf 1400994)) (node (lf 13624713411) (lf 1080949680932519964) (lf 13624713411) (lf 13624713411))) (node (node (lf 3288473613) (lf 52232909840411) (lf 16107159664) (lf 3288473613)) (node (lf 4228112411) (lf 991297) (lf 101165404979226) (lf 4228112411)) (node (lf 3154468903) (lf 3457387) (lf 15972810822) (lf 3154468903)) (node (lf 40136939708425) (lf 98964503085108) (lf 40136939708425) (lf 40136939708425)))) (node (node (node (lf 106663500726406) (lf 44535388921869) (lf 1032250) (lf 106663500726406)) (node (lf 10403111059) (lf 61029808365639) (lf 122054918258696) (lf 10403111059)) (node (lf 88253503491431971867082756) (lf 3162391) (lf 11006427172) (lf 88253503491431971867082756)) (node (lf 12148048020) (lf 126452293746699) (lf 122052099571782) (lf 12148048020))) (node (node (lf 22541666230281) (lf 7449862223) (lf 16107044928) (lf 22541666230281)) (node (lf 32437673631771) (lf 69826572574823) (lf 87970862596116) (lf 32437673631771)) (node (lf 57727112224777) (lf 3309873) (lf 96768432144426) (lf 57727112224777)) (node (lf 69823216705583) (lf 8456585240) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 81000834017446539126980612) (lf 119311307415701) (lf 1035945570495938646) (lf 81000834017446539126980612)) (node (lf 15944730714125) (lf 16175186096) (lf 10066837526) (lf 15944730714125)) (node (lf 1351104630041640972) (lf 3178833) (lf 573502) (lf 1351104630041640972)) (node (lf 112713432342723) (lf 524328) (lf 112713432342723) (lf 112713432342723))) (node (node (lf 5435957257) (lf 12913148743045081579550) (lf 131949851967594) (lf 5435957257)) (node (lf 6375858207) (lf 3252619) (lf 111061009776666) (lf 6375858207)) (node (lf 7449468967) (lf 3473779) (lf 130855440597066) (lf 7449468967)) (node (lf 57729259986953) (lf 131948912050234) (lf 57729259986953) (lf 57729259986953))))) (node (node (node (node (lf 286731) (lf 1663051) (lf 112157300195386) (lf 286731)) (node (lf 10805715085) (lf 14967029966) (lf 84671522357256) (lf 10805715085)) (node (lf 1335331) (lf 3227913) (lf 91270202834976) (lf 1335331)) (node (lf 91882494582086001678942224) (lf 3383707) (lf 130856782774366) (lf 91882494582086001678942224))) (node (node (lf 1409392645) (lf 13758922892) (lf 8456585274) (lf 1409392645)) (node (lf 116560313360530) (lf 1892518) (lf 90169349013516) (lf 116560313360530)) (node (lf 10847144907794660253702) (lf 3178785) (lf 93469628776486) (lf 10847144907794660253702)) (node (lf 35737953542185) (lf 98963160465432) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 109960827576454) (lf 12396576851988690042896) (lf 136347495776320) (lf 109960827576454)) (node (lf 50031738707987) (lf 16108085478) (lf 9932619796) (lf 50031738707987)) (node (lf 58827831877675) (lf 3359035) (lf 122057199960106) (lf 58827831877675)) (node (lf 35738356162593) (lf 85769021243420) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 94568470151309) (lf 14899929238) (lf 1080990361923141722) (lf 94568470151309)) (node (lf 87971467575444) (lf 2039992) (lf 10067181590) (lf 87971467575444)) (node (lf 96768634470540) (lf 3277151) (lf 15972810814) (lf 96768634470540)) (node (lf 98530627489893313900199942) (lf 11543248940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)))) (node (node (node (lf 77978150488493595035746308) (lf 99739700883462732043010058) (lf 117656200593466) (lf 77978150488493595035746308)) (node (lf 11879587985) (lf 13134550210374361710628) (lf 93467615510536) (lf 11879587985)) (node (lf 11208532131) (lf 3244301) (lf 111061412429856) (lf 11208532131)) (node (lf 11879678096) (lf 524295) (lf 999873890375827464) (lf 11879678096))) (node (node (lf 188423) (lf 6376005711) (lf 14227767360) (lf 188423)) (node (lf 117657878806662) (lf 61030076604459) (lf 9395748876) (lf 117657878806662)) (node (lf 26940786663461) (lf 3162407) (lf 11140644902) (lf 26940786663461)) (node (lf 16711622837) (lf 116553870213144) (lf 16711622837) (lf 16711622837))) (node (node (lf 221195) (lf 5839167571) (lf 13690945612) (lf 221195)) (node (lf 85232590957989897410068490) (lf 62129856913457) (lf 130851816718356) (lf 85232590957989897410068490)) (node (lf 90068884532267569981440010) (lf 3211591) (lf 11811733552) (lf 90068884532267569981440010)) (node (lf 1597507) (lf 1035913684658733084) (lf 1597507) (lf 1597507))) (node (node (lf 1695879) (lf 136903762043081) (lf 131949851967578) (lf 1695879)) (node (lf 2214846487) (lf 1040505) (lf 91269800181786) (lf 2214846487)) (node (lf 3288719399) (lf 3457381) (lf 655430) (lf 3288719399)) (node (lf 1646665) (lf 12080119860) (lf 1646665) (lf 1646665)))) (node (node (node (lf 1335443) (lf 13691871426) (lf 7114276922) (lf 1335443)) (node (lf 1812127763) (lf 1892455) (lf 9127378952) (lf 1812127763)) (node (lf 29140078370853) (lf 3260687) (lf 91270471270436) (lf 29140078370853)) (node (lf 1387139475112869924) (lf 126452897726554) (lf 999906875724578884) (lf 1387139475112869924))) (node (node (lf 1237127) (lf 7449731147) (lf 8456454208) (lf 1237127)) (node (lf 18143619751945) (lf 1957999) (lf 122055186694156) (lf 18143619751945)) (node (lf 57727112241161) (lf 3244331) (lf 122056931524646) (lf 57727112241161)) (node (lf 1414164371814629402) (lf 737304) (lf 1414164371814629402) (lf 1414164371814629402))) (node (node (lf 42334217805837) (lf 1531272257522515988) (lf 117656200626262) (lf 42334217805837)) (node (lf 1286173) (lf 62129454063665) (lf 91269531746326) (lf 1286173)) (node (lf 1417261) (lf 3342663) (lf 130853695766576) (lf 1417261)) (node (lf 1613893) (lf 12080021544) (lf 1613893) (lf 1613893))) (node (node (lf 5435957261) (lf 1558297154224275530) (lf 16644030584) (lf 5435957261)) (node (lf 6375596059) (lf 925761) (lf 10335272986) (lf 6375596059)) (node (lf 4228243499) (lf 3285391) (lf 13556645962) (lf 4228243499)) (node (lf 57729796874311) (lf 6040322106) (lf 57729796874311) (lf 57729796874311)))) (node (node (node (lf 872488965) (lf 42336231399437) (lf 126450951569466) (lf 872488965)) (node (lf 29139004497941) (lf 65428391780423) (lf 9127657480) (lf 29139004497941)) (node (lf 125906229502117) (lf 3227927) (lf 111061680865316) (lf 125906229502117)) (node (lf 12416508055) (lf 9060728938) (lf 122052770775110) (lf 12416508055))) (node (node (lf 79790579942186610048679940) (lf 14966972619) (lf 16643981376) (lf 79790579942186610048679940)) (node (lf 50029859676187) (lf 69826438324327) (lf 90169885884436) (lf 50029859676187)) (node (lf 31339370061833) (lf 3375413) (lf 11409014826) (lf 31339370061833)) (node (lf 69823216705567) (lf 85765799608348) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 81000834017453136398098442) (lf 1761367) (lf 15435874394) (lf 81000834017453136398098442)) (node (lf 88521223397525) (lf 1974448) (lf 10066903062) (lf 88521223397525)) (node (lf 97318390292645) (lf 3375445) (lf 13556596798) (lf 97318390292645)) (node (lf 125908377182403) (lf 14362001448) (lf 125908377182403) (lf 125908377182403))) (node (node (lf 3288604689) (lf 12913288357382577569822) (lf 136347898544234) (lf 3288604689)) (node (lf 35736342732825) (lf 3318163) (lf 10335420442) (lf 35736342732825)) (node (lf 7449600047) (lf 3252619) (lf 14898937936) (lf 7449600047)) (node (lf 57729796874309) (lf 8456241210) (lf 57729796874309) (lf 57729796874309))))))
set_option maxRecDepth 524288 in
private def p14047 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7e42e9463982e201c40aa80890a7918d6016850f0a8615dc03c81130c6705540fc8531022205ec28f862f80d604c40118615862a1854021461d8b0e098c27445f184c6103213fc2ed04fd12ee0d984ba8bd7139413a84e087570eac08985408ab70e9c29f81790acd134e10c84d303aa156a2f4c5e50bd2106c06780970c6517a60ce81b309b2151c17682630501176e10d821481b3142406c84c28b9b07e405980408b9302cc05541d1805a01ac18a837f06a20c4c1c2833503ea07440f48297025a041c2dec39f0295169605a85198c4e141227ac2af04250e9e0bb83a689a70c541bf8351039e006c01681f5064607a225fc2190a8512f62f284f109fe05dc0b444bb855e0ba4213444782ee06cc005800d019e08340a7440f84c60bb42074445828207f417ec02d05f90fd613180ac86370c6c2ba82330af90fc60b681710a7d0fb60d9841087d30fa40be817f0a550fa629d817b0acd072e17681b3039607021f1c5c902490f4615382ca877b04340d9815702950eee2a5815f0a490ece31c84f2872701442a0826304ce0e4a0b6c17702da15321d5c1770ab90e9e0bf854a8667071c0c54323852e04b2184c02d06120da419981230012000c2e64309805a0c2419185f0847b08f42de41278bd6049a1cfc157031d06de11a806a834314642ed853c833b0674282415f8222057a0cec1b30a9505860b08150833717a4035416980d609342d2831082cf14f40d9854c82bf057c0a94143805a01cc02c80410c2a0c3a09fc1b30295038e04780d50022005c04e8169034502d607180ff058a02d404e80d501c200440b34117831e022406880d5013603aa071c0ff013a068407f809d022e038c26a80b501a2037c25f80b3034a03fc06880df033a06dc1d340e381c603fc1628121028602d406880df033606bc09f42c5802e03520a1c2ef01c703fc05a80d101be050c1fa819b035e038a0a1c0ff016a035400b80e1073e045c04e819502860fb40b3c1a30226059c047816980e204b40c882c50545050e06a801701a2037c04e81570242135425f80b30779045e1f1811501fe02d406880d501c2037c00b819d07e2045c0a183ed05e60fa20a1c15502d104fe1798446816b03fc1d9809d027e02dc05a861f097504fe04e84d30166187c25e40ff87c6050c27983ab09d603fc243813f026613d4277819f09ee134405a863481ff0eac275814309e600d42e780e90c3a13fc28282dd05aa0eec1e880ff08890eae1d585b38b56121a1d5c14309e618bc1f141438b66121c1f1863d07560f8c0cf81428c7b18f426880b50c6e13aa0a1c4f50286140a31ec63509ed18ee00f8023094a18e62768165811205940c743b3877a0bcc1d94637811e04121d5c4ef026e140a0dbc3bd07560ecc0dd81b68c6b0ef41d581bb076518ce27282ed09d118c60fc85c180d61704020462f8282140a316c5ab092918ae27b809d09b918a616a842488ff0b3416344498326065a071c44905ea11fa069c01f004212bc263809b01c6034a251c0b5016612f407084a28c4f13c415784fc8b47168c24346258486186a311c243050918860e9800e8c3f026c06a461d806a0114036861b85be0b220dbc193036d02a605980a88c3301ec03a84808c2f04bc099848a8c2b0dfc1834611806204cc30840ad805e01ac2f680ac870f020c03541b7832e16dc0db4347870e0d1a23cc29908f1184e03f807b09111846010803e8c1f14c4150856c8b87170c0c3460d89de0a8427d460b857a0ae423645eb8bd60cc2304c06b00b617a6188838306150f3621182bb083d0d5e233842101860f321aac037008d0be600f82ff00860494181800d05f20d340f4431b846e08ec2b6430186ae01ac180831a85ff0cbc19982f905fe0c0c1aa85e88c0f178c0b985e509e215042a2848f04760b542338421018a0bf60358311062a0be417e830306a217a62f480428c0b01ac0f4831506fe0d42301c16302a1180601880330a5d17fe02881730bfe08c416a847908ce10840a3818706760be4188832f00d617ec06284ee8bff14cc2b785fb04760ccc17f835503d207ac0e9825f0aee08fc14345fd820e05522fdc10d024907b60e9826303d917e600b81548bef00c409185c7020e055429e45f581c2142a2f9c31f015117c601f800101510626041823103110cf619e8231093517be12f8282889716b403544438896111415f84428bdb0c7c2f5c37f062916b618b85ad01510cf60b985e30936062603582d50632062417f833c8bd300140f445e7854604b22f2c04f00a213c22f1c08300f6126a2f0c0e500cd177e01c80448b831704181411382260552132c265015d038607080d08bbb05ac2edc11102a9176616b85888baf086c11085750ad6160c0f885d30ba2161a2eac3830699174e116803301ee01ac18882f906ba091a2e8c23f0509173e04280448b9b02a401f831d07060c0a2e5c0810b051726199806b05fe0c622e3c10d0245027604e80d48b8b06142e1c06b067617061c183108b7f020c0c2833b05f20c44035822d0ae916f611c8574809700d402545bb84ba029a2dcc08b008916de2db834684e309c4172406380c6089a2dbc387067d0d961c383648b6b093c12a45b3806a16c604680448b5f00d404580468b5b0ddc19045ab811616a601a80448b4f0d342d2c38306b9168e24c82750939) (ReplayFast.packedGroup 6 0xc5c1bb834906260e1419a857f053a031c14b812d020e053c15f81c2853b073c10c806d05390b462c381790ae200b41ab85368383005402f85870ae208ec02785470382158c07a85710c5e07e42bf4057802a017c2c3857900ae01ec0398555096e158c0b08547055e06cc2b882a30b0a0a6420f42c385520826150841e80af017c2bc8563002a017c2c38057022612ec2a34057802a017c2c38237009e03d4016817f00d60c4c1c283350a6e015c2a382af036604340a7405780be14dc00a8587046e013c07a802d02fe01ac104855502660b4c0bf806b06220e0c02b420986260e1417d831107060c2c02f804f005a05840a88155096e055c083801f01830f4c02c820900c30304007405f802a018402f82e306fa0b42160c2c305aa0f2c16042d1802a08f402f806105c60b442b343cb83f2091c1d6c2b90499091e0fc824685a3013c07b81790ac21574016806b06220e0c1ae81f905a20932171c0f7009e06cc171807d0b060bb41ed803d07590b8e0bb82e2848f091c06342e3847a00b4035831706ee0d2417182ed03850646016806b062a0dfc1a8831107060d740638645039e0b3410c806d03210e3614c853886fb01f42b04357821a0a84094422783aa022411342e3847a00b40358311062a0c5c1c1837f06ee0d741a883490aea08f40e18583058700b40fc827b04e7079c123c247039e086c10b405f80be09cc14fc1130a7d09ce14f801500be159c03081c107d2055400d8217043604440a88157055208f407b804f005a01ac188838306160d741e985230442058403282dd04e60b0c1ab824b0a660a842b742c385760af41e680c307950a7e02f853e84e7089c16e8065079e030c2138423057210a20e5c02d0a7615d42ab856b026600940fa804280bf018400a81c100be044c2a08113074e09cc13a8545036201b42e941b1822615142a582ed03620a7416e81cb0a790a7616c81908363044c2a281f9047a013c07b802d074e01ac18c836906f20c441c1835d0a960bb40d882c3052e0a7414f82e306fa0dec1ba838d05ba14f416a82b508f90e3601c812d0036085c10d8191059a0922161c2d10585070603d807300fa15142a981610969017e00a83e900c20aa411e80f7009e00b4035831107060c2c0e082ed071a05440aa81570036044410b821b00be030c2138423057210a416e81610a460f4e00f805c80bf086c0ab802d00d60c441c1830b0552017c291816100ca0b741e7c3d507a60ae41e74523896a12a425884a703f20a8409882fc871b0bb400a823d009e03dc1f4802d00d60c641b483790a82149c15082c305a215120e0c04f0a9605440aa81570036044410b85250436175c011805d0971018613a857700fa00542be823d01ee013c01680610a46150c0bc806b062e0ddc1a481c083970b5421441c18abe05e407b81b305da072c1c681c10a1e01c404781c90aa1148e016811302aa14c4083811102fa147c098860f07c501861228015802a01841208215043215c410d81cf03aa15a40fa857f045a01f416482cb059a0a5c12485a7018d053603d82330889015e19d805680c300542bc857f0456053403085470a4603d42b14523802a15e41df8562817f08ac01681d3017d0efe1658297045601f4027802d02ee01ac1898315070a0dfc192833506a2111c2b880c7805a02fe0fc81e880c30b2416680150afe01f4063804f005a044c0a881550a6e055c009811100e2148c0c681310aaa05ac0b785c300c202fc1df414d802a15e42bf8563002a15c40fc81d300da08ac03e80c7009e00b407a862f0a8e05dc035831106260c541c1838506fe0d7419a835103d20a5c16382cd0492086c105821d029a12dc0ab80688c5f00b408981550a6e04440bd862f0a4518d603d80730959174e10a821b0ba5185630a806a8c430d7412444bf82660f8a02bc1c90315005625f82c900ae085400a821880af015c31c44bf80ae09d4120855e80af190c02b4015802a0754320807080af12fc0bb863504ea03dc063804f005a17ac2bb809700fa08bc035831106260c541c1838506fe0d74192833506a203243238577045e01f4037806d0ada07e40068057029512fe13a80f7009e12fc3108241002a086231ac037018e18840bb86350482085410c807105920754320c641044d18d613a80f7009e00b42bb807d045e01ac188838306ba18d4323c2c9059a15b4322c22f00fa07e41264635809e09d42bb807d01ee00b4117806b062a0dfc1a88313070a0cd4192831107060d7401b806d0ada07e4006814b00ae0324048800b0967079c191c25f015d00360168107001a04340f483230a61015e06b815700ce15dc11784b300ae091a310c27501ee013c25f863f0c6a150225fc577045e18cc2b640c7818a031c25f86210ac512fe25f86438482085410c81d5044e005432144bf897e18e613a855e897f09d40d98639002600540378155097d188602781b30a8e044c31f81550a6e15e4083811102f6148c011857f005a01f4115806b06260e1417d86210ae1190e16480710c83022416f463984ea06cc31c85410ada18fe0aa801b0482086231cc1b3018a18d631a823904ea013c3198241042a08640ea8227010e01c2319c02d0a8615dc089807d0c6518d611c8275009e18d412082150432086c00d81d5044e18e42e9863d82aa15122e9c04f00fa)) (q (ReplayFast.packedGroup 6 0x15d415482ed08d2106c2368399057206cc23783d50a810f6e016806b06220e0c181804300060f8a1eac151031a01c21d6c0af075a15721e7c4f5041e14fc10e8161095d0eb6057800d005a0eb41de428185da0a021dec00d0ae214bc2ba82ed083606cc2a0815f0a3a04c41f043ad81ea08a402782410ada14bc0bd806b06220c4c1c1838506160c9419a83590426083c002844706fb15040b081510962055c02e421382f601b4027821b043a12c40b08541077a01a20f2c0f5009e00b4002844700861504098815f0a3902be006804f005a08b40fc80af07a20fa415481e50ac614ac2b380f706f9079605783d107d208b4027802d01ea01ac016822d03f20f4418a837f06a209cc189838506b20c441c1835d055200341e681e5042a086410d81cf0492182c06341e583f208b4006804f03ca031c30783ad04250f3600683ed05c5079600681e508bd09ce0f381eb039e074c10c860f0af902be0fc822d001a013c01680af0ac614ac07b82730ace0fa4154837d854201ac234846506220aec1abc38305a30d741264273845a0034027802d0482157c0e98273017e0a6c2b24273869e0d441c2837f06b20c54107806b043a05d41ab84ae815f07e4116804f005a03d416883e9048a01ac1898385064a09cc12f83cd06fa01bc00680ae879b013c07a802d00d60c5c1bb836706260e14192800d017617a430e862f02be055413184d5020e0f4c26b4273862a0dfc1a8831107060d740fc822d005a09ca168c2d106fb01b4082430f805a0c4c18a838506fe0c941a8801503cd0b4612080f5045a0034027802d05a201ac0bb817b0c66149c0b082250952087422742d1848201bc0fc822d001a00b41898315070a0dfc1928351002a079c063825f015e036606c829b0a6e098c26b40d98b0a098c27340cb80de02be05780f5009e005c048809902aa033c06581b301b1005607a800d009e002c0e980cf036618ca006c00d06fa005202ac06b0bda02aa00ac01500aa0a1215ec1cf03a608642bb40ed81da143202ac00d0aba003402a8560853f00b42a885310c1e04cc2ff417d862a0dfc1a8811d83f200b408e4055801a005411f855f02fa003400a82430ace015415784270546107c15e82d9084905f600a823f001a157c114804f001a0054121856700aa05e401680c500d60c541bf835103f204760e9811c80ab003414f80150486015416e81f9001a159c11f822901760aa4030815102ae003c062817305420b442944173879a1082007c173009e00b400785510a6204cc16a85c282e705cc0be852880c300b401d853d0a4e04cc150860680ab003414f800d002a090c2b3823f055201842af805506ae0034257405580aa0874112840708160afc2024061801a0054114804f018a030c187813900c20d5e0b0853e80c3003400a82430ace08fc11484ab00c212a2187c00d002a090c2b3823f0452150c298806182fa018209cc01f03a6087402d830f06fe0d4409c400d802a0034142432d807201c2006c015047e0032161c5770b060abc16142fb896a05842a2400d801a01f4039807b002a06542bb8553096a058425d854485870b0c299400d802a174400a8057001907260e383fa80af08a4142400d80ae00340e484bb0ad9072600681c885d315bc16482cd049a08042b941c9802a0a1409bc2430ae9003600a828500ae05dc02780f5005a01ac1898385066a072425d813700720adc18a837f06a206cc2bb81f9001a052c0ab81fb0aa20b7416a82e9085107ee036818e826f072402b8177009e03d401684bb0a62183c08683e3026e15ea0e4c0150392188c2be41c980ae05dc02780f5005a01ac18a837f06a20c4c1c28335064a00542238139050a06561218582827300b409c4057802a174400a862306360d5c0bf80f5002a013c016806b062a0dfc1a880570226150c2a08185822600b40e98545027307e408ec5ef03cd015e1ab817f01ea0eec030805701ea013c297817f005a01ac0a8815706220e0c19d817f0a9e04cc0e4818480af05fc02780f5005a01ac18a837f0662003c298860f00ae1542007c04f005a01ac0e980c10a520c4c1c282fb06220e0c1968303009e00b40a8815502ae005c08381110a2e008c09c800f023a010c04a819503f607d426085350b7614b2060c02d00d60c541bf8351054202fc0aa8553020e12fa030c04f005a01ac0af816102a205540ab810700c215b4189838505f60c441c1830b009e00b428e84b100460302030c04f005a01ac189838505f60c441c1830b079e008c1e985310952074c03043d3805a0a8409883e2879f0c4c1c282fb06220e0c185804f005a147c25381d3003e01860308058877705fc02780f5005a01ac18a837f06a2150c2938541054202fc2a24357802a188c18d854b022614ec1f480f5009e00b4035831107060c0c1718557026615d41a4c34903f2160a1a4c02d0086007c01184b90c061492171c31506fe0cc42a581130a760fa401683bb02620424091429d853a15b4169c22b0add0a76119822d0aed07060b8817b0a51017e016852f0a82153c02bc1550266041c0924015802a017c02b81c10ac6070e14e804f01ea06cc0e1429d80fa15fa0e1c58702f215c411d81c30aaa0a742bf82d185aa0b7421482bf08490a7622285848387161c2b8823b02f200b4035831506fe0d4419882d10072) (q (ReplayFast.packedGroup 6 0x5c400ac06b002a0a5c007c2df058d002e0fc8005001a02ec00582dd05520fa400780f501ee159c00e82d50a52155400d82a1047e1194157829e803b11bc23582bf08cd006e01685290342008c150813105fd003e002800b07d2003c0a2804f005a01ac15482dd03f2003400d801d00c214dc295853b047e06cc0be860f02e50076154852902ce155c15084148037051400283e9001a006c030852b003a14ea030c04f005a01ac1898385064a0c441c18303001a02ec09983db00860a840008567033a033a00dc54d003a155a007c005017607e4005806102a20554088816b02ae006c027802d00d60c441c1830306ba02f4072800f0a7604cc1a440e583f2085c10d822104920b540e5406185520b74030854a817b14a40d0855702120f4a005c24304e6002a052c29708fd008e29481a1026217da005c24303f20014006804f001614dc2aa8563026618bc2a3801f83660f62005c24103f20014027802d014a002c0aa8111003e14ac2a6851b02de04cc0118614803f07e4002804f005a070400f40a5848207e4002804f005a05b400fc22f00d5002e120806d000a0034027802d0a7a14fc2938171026601ac1ed831106260c3c14b8383070a097c13182c706060cec19284d9059a010c0c380cb003e00840ab84ab0bc2130a002c00503ca15bc0f2822904720a142bf4005800a002c01dc0f50ac1002e00580050add00760d982ed0835002e002800b0226013c016801d0076156c035856101ca013c016800b0226001400e803b0ab601ac00680bd0366106c1768582807700b41658545052e158415e858102ee07f4302401d800a002c089804f005a00ec063855b00d61584189838506b20014063800b02260034027801d014a08fc0ca80950aed031e121857e807700140058113001a00ea05ec31706ee0d9c006827f05c500ee2b082110a8900160058039000a00ec07a839901d900ee002803b017a0a142b840bd809e00b4005803b075601ac188838306ba02f4063855c817b0014174403b800a002c089804f005a02f401d855b00d60394142856281cb0c4c1c283590016044c14280a5801a013c2c38547038602542bc403b83f2002c08982850ac6003401d8547077e06cc0528578817b0014005811300720034027802d017a156c0358313070a0d64063853f0ace0254269855e818f0c5c1bb8367001a09fc1e640bd83f200140058113001a013c01682c9059a02e60a48168814b100410a821903ba081204ac1d309e90016002855d0016044c1188005001a15d42a081b3082e106c15d82d908310016118800b02260034027802d03f2001407a80f301da09cc29f856709ba08fc2af81d3055e0f3c20b835b017a0dfc09c83c7060e12bc072819f098e156401080b90081001600581130462156c006804f005a01ac0028313070a0d6404a85630ace08fc2af81d3079d025600581130462156c027802d00d60c4c1c28335064a0014036800d003a06cc06780090b7900760898547047e0c541bf8351022606142a1400583f208c40058039001a013c016806b06220c541c1837f06060d4404a8567014a067c2ac8005052e04b4087851b004604ec0214005805a01ac18a837f06a20c441c1830303f200e417e80c70276073c002851b0082043c05c801d0132131a052c27904ce1374131845503d60afc22b4095809e00b40358313070a0c9413c824503f201b40058039001a06c40d9841b03a2100406680cf05da15ac06b8091012a0754267821703c202920d8c31706ee0d9c103800b001a0b8c1408261036108c60058113001a090c1398231057315742a082110ae109ce07a80f70ac508c6120800b02260034027802d046201ac0a4c41108c611840a481bd0a7d08c60fc822f86220e0c1ae801504270a5c16382cd0499005618a837f06a20c4c1c28325017e031c00a855e83cb08a41168285045d049e093806a8017002c2b0800d03ca08a41428229042608f42c3823b0571084e11483d083cb07940058285001a090c0ca856f0a660aa4150841508d206ec21a41e5801614cc07a804f005a07941e883e900d6003415482b904260a841cb8465082a11a40d982ed0576151c1ea846683cb07941f483bd001a0aa411885370a760bb41c68468846303d4027802d00d60c541bf8331001a08c4150841508d206cc17685470bfa04a2118c0f5009e00b40358213801a161c171821183660bac20d41e581ea002c027802d048215dc299856f03a605ec035831506fe0d4405781e903fa1602057c29b0b01002e0578057001614ac0578285001a013c121823f0aba159c2af82a103a602fc1e7834f070a0d62005c00b045208b411883d10ae9002e057800b0509047601681f904e5002e07a80af009e00b4121823f07d201ac18a837f06a2002c297811d0a61002e02780f5005a01ac189838506b20cd41888383061608fc006800b03f204dc2b682130422083c157800506f9002e02780f5005a01ac189838506b20cd4192831107060c0c12182a9047e01bc006800b0ada084c0f2820e8017013c07a802d00d60c541bf835106260e14192800d075a06cc06784150122002c04b82a103ce0c8c27443ad809e03d4016806b062a0dfc1a882e307760a840af82fd017e04c428f40af815e0eb42ae422f845e15c21d6c3ad015e00341e882b88733023c03842b98ae2) (ReplayFast.packedGroup 6 0x2b628a80e1097102562a582a10a4d00ee028803a811301f41148001016a00b4282817f0112044c2f28627047e008c0358311062a0e0c1bf835d06a20f2a044c0010a0a05fc0fc807d045202d427782a10112189c11f805e81130004016815f02c213b4252813105f1017e000850509de0a84154817f00fa08a40168023048a1404176839d007701ac188831507060dfc1ae8351048d007e0008073003e13dc2b080d101aa004404d805f000218ac27b80d50136131c05980d3005a08a412082430abe158c2ae81d30129007e000801f0112007c01d83d10592000419684fb011e063408b403b859208b40fc83d1050a00040118113059a01cc016832d011e063408b84bc803f00ec0398001045209041218023015e007c27f80c70aee027406a805309c6099c048826308ae10340de80ac815f00041218023045201cc016806109f601440bb809d01aa01ac26f809101360c54264837f016617ca00fc0010486008c120822900e6007c02b84fd0af201440bb80ae803f02ec08980010486008c114806f00e600b400f809d01aa005c048809b025a0a5c05f800d06a605dc1bb854709b2130c19080bd84c6172200fc0530176044c0fc80010486008c1148073030200b42788177003e01ac10e8311094a0e0c18185030c760ecc09e8042817700041218023048208a403980bb0a62015c27e857902f6014405740bb8002090c01182290176027406a801702aa02f40bb80d982f6149a05ec1d300a607e4039802d001a01ac18a837f06a203640f340bb8002090c011822900e613bc0bd800d01530a6c281403b80e6000401d84f70ac2034406a80110136017c000862b09ee035404d84c70166034c05a802d04520904121855f0ac602ec2ae403b80e60004054803b011313fc038c0d101aa004404d805f811201c201dc0730152000401d805f09f6034406a832d0136022202fc07301520f4201dc07301520b24166805f02ee0144000802d045a07e4142802300d600ec188838306ba191412485db0af101ce000807900e601f428884b501c213fa054c0010486008c120822900be05dc028802d00d60c541bf831f015202f427f80c7013a035427180910136039613185c9099902a6000802d09f6027406a84df0122026c05484c8817b0004016803b09fa15e404e80d509c2024404d82630b92132a057c09d01aa138404883f480bf0004057805f0226151427881e501a2035404d80bd065a0226044808f01d502f600084f1013a136406a809b098602cc01080b5005a090412180570a8e018405dc20d012b07e4131804103ce1754181403d800213dc01e853e80bf0f4405780010482090c02f806100ae008c0bd8094815f01cc03e82fa812b014c1148001005a01ac18a837f06a200ec27f80c7015e02740f684e280c3000427d803d0a81017e00084ef007a149a02bc00109fa150c01ec5f901a900ee00080b50416007a011c0f901fa139404e8500803f014c0fc802d001a01ac14b8311058e0e0c1668620801b00b40298301017d001629585670552157415084648003000403e807300f600342a9856105f606cc1ec8001001a00f41d44003838e0fda000c005000608f400080570afd00160018005002b08a430d400b855e15b2001c0010ac2000c0058001000a00340d9841b082e0b7403085828007000c08980010a89002e000803b009e00b400580050006044c1f8806b06260e1419a8325002a15840008005001a013c0d980cf019a002406b814b02ae056425a861b00da019a00ac1130a89000e00a800b0002003429980030ac1005600580010a6615142b0817b02aa03d40838022801700142a9800183ca0002001c133003d00060058001002a1574089800500060b74000800d0aea150416a81b308310056005800500060b74000800d0029008e027802d00d60c541bf83310266048a00ec2d505da11ba00ac57505520072005c0050002153a001c001000a003400181130c36090c15c4003800a0b7c000800305920014027802d048609cc297855d02f604cc035831506fe0cc40058297058e0b342e1815702a2171c2a0400b8a5e00b42fd805e800700142a740018016005401180030226156c006800505ba02ec00581f9009e00b4035831106260e0c1c2835d06b200042b3853f05aa025412485db0abd000601180030226156c027802d00d60c4c1c28335064a0c441c18303001a001416e80bb001607e405e81b3000102f62a582d508de0bb414285468007001401182dd00160034027802d07d20aa4001806b01ea159c00e854c80070aa41f482dd03f20c4418a838306fe0c0c1a88331023a097c14380bd0006007616a801c800700b429d81330086000c09140bd8552153429485570aaa0bb4150846880470014005861a802b0a14139400b800a00340058113002a0b7405d802301ea09cc2b3853f047e0b542af82af08d5008e00680050016044c00a82dd0176156c0fc804f005a01ac1888313062a0e0c1c2837f06060d74192833506a2008c00081b30ace0b541264001801a013c01680cf0832000400480430306052a05dc1670aae105c20d806185761062011c2dd0a7e14f42a582d508de11ac17682bf0a8e02fc11f8542802b090c13980148037155413184da802b0904002804f005a006c0b68014803709040058113000a013c016853f0a7a)))) (q (q (ReplayFast.packedGroup 6 0x2e06c853e8013180412182290bca01ac00582290c0201ac18a837f0662002427784fb021a02a4094400984521804035831506fe0cc41898385066a0c94300824300da063c0ab8009036614ac2ae8565021a0a6c09440098296002408680cf0a6209d429b400b862e0ddc1b38313070a0c94114853f0a8613c42a3827504fa097c065400784860f42000c001005a002c00384f70a9a18ac04e80d5003e005c00c8091013600342af8219042e15741148241047e086c01e81550ab6159c2b1805101f600fc035400d8002001c31584f701aa026c26380b30122002c00f80b500a6003429581130a7e01f41578567003a006c07d86250ac5006e016801b00d50076119855c803700b42d6400d80a60004003862b09ee035404d84c70166034406b800b003e034c2a68611060a0e14186800d01de14342b080e1095e087402d400d8016001c2a680010c5613dc06a809b098e02cc00f861106060e0c18e831102de014c048802d00d602ac114823504be0a1c2b140078016000400680070072044c03e802500361744011401b800200b400d85750a9e13ec2a0807b01aa014400c8219042e08a410d806b0ade0c4416a838306ba092a00dc02d0076007406880d5003e0064048809b0432085c114823f0436099c00d8021007e01ac02884d90726151a01fc02d06220c541c1837f06ba0c7c01f84e301ca15fa01fc1f905aa0922010c02d0a9613a4267858300a2008405986308037035c00080b50aaa136c00d84c50a7a155c2a982ed081e0084059805103f2051c0a183eb00ca12b200ec001005a13cc26885e50a0a01ec11d806b06220c5418c838306fe0da41ae835106f2007410c81cf03aa13e40fa81e704be098c143850080770004016809d09e61794282807b047601ac188831506320e0c1bf836906ba0d441bc801d043200640e781d509f207d4259401d8002141411d84f300f608fc27f82dd0a020b0400e40258482186a003c00d0002001c011823f00ad001e00581c10002001c2a784fb0a5e01ec04e80d50266026c03740078016003405f81c1004a0004016850509e613bc306823b00f604cc01d821903aa13e40fa83db05fe001c092403b800208fc02f84fe804b000401682410c7e086400c81d501aa13e427984fb09de13c401281f500f604cc021830307060cbc05485fa801b000405a800d00c2044c01d809d017601042b6800d00c2044c01d80d50136002c00f809d000202d403c83a7008200b4029803f00aa01aa01fc001016a044c057803f055e150201fc31107060c0c01684cf004202cc01f81410b11018602080bf0111015611b822b0b050106006800b000202d403981130076027400f8079017600ec06a809b013a0e9c18d802d00aa01c42a184e10996014401080b300d60c441c18303008207e4030828480e30a141d3802d00a601ac1888383064e0c0c00080b5013a02bc06a809b01a2035c030807102720abc25180ad038e040202ac03b01aa026c048809d0636000405a802d00aa014c035831506fe0c7c05780bd055e18742e484ce817b00b426180bd0a8d02be05784e880ab00b42a184e1099615e402880b304c6015203cc5510a7a0abc2ab4073801a002c1f480bf05520c6c0008505007613cc27e84ef054201cc16e84ff02e60b540df847a80e7014c00084f300f60302037c4df099202cc184405780020a14011401f80f201ec2fa8634801b0034005861a801b002c000802d0452090c0398023001a027406a80170122026c0aa807d003e15b426f84c900a603b200fc00b001a035400b815500fa026c04e80010486008c037801f025a0a5c02b407d82da0fc429e405780ae16042a285770aa601440a6407180e600b426184d90a8a00842e6401f801602fc006c0010486008c0398229005a13cc27e84ff09f605c4029800d03f201ac14b8311058e0e0c16682d08017000405a802d003e002c27b862b0ace035406980190136131c059807100a205e4157855f04321574114823f00e615842b181f901f61702038c03d0017007c005807d022601c401d82150432089c196407d80fa002c038808880fb002c142801f05520fa40058001005a008c03e82190032073c0ea80d509f21414280860d03ea08ec17681e9073a0d441bf831500e601aa03ec00b00fa01c4079407d803e000401183e9001601c403e831b0002141427784fd0542003201dc0010b49002e005803b00de007c07980d5002e179a079c00109fd00ee0058061007615ba030c001016a065411f84ff0aee035415780170c7900ee00f82a9001600042c184ff0a6615fc150809d05da138c133826308b9002e114801f000200b403e803b0016008c0308113074e022404e80d50122026c0794061800200ec0058023003e0fa407b400b800202d409b823f0016018207bc07d045200b4044809d01aa005c048809b02aa03ce2a084df09920144076c0b30895022600084fa807701bc00f8001016a022404e80d5002e026c0aa83a7017e04b414b803b047e02ec02bc1f900fa08a4016800d00ae13842658051004202cc2e0403b803e022405f806f01aa005c0968297048a0004011808901aa005c0aa83a700fa08a4016803b0112035400b8155074e01f411480010046027413382450a96151c26c82ed04c60e540c840bf813a068a05dc0f909d21384057c2af09b1) (q (ReplayFast.packedGroup 6 0x4089848f011e177a001c0050226001c001855f0a7e002c2b382af0ace153416d85650546157416784788013118c17984328007001c0028113007e00140038003022600240068039008a01b4142400d8046006c0d985550a26071c0064009800a001c00180f5022601f42f2861b00da090c0118009008200dc1898315070a0dfc192833506a2111c0078113001203d401c8297007600c40f485710ade15cc13a808305ae02e2001c1130002124400186250029001e00380290009001e0038001093200940024007800e001400e80190976172c28a401982260064284401d800a044c2f28007003a023407a855b007200840d9801f06260e1419a85e7020e0e7c09f4021811a044c2ad81130a92152c11b80390a8200cc0e98299008e01aa00fc31b00d600cc1c582af0ae900760898001094212ec2474007800e090c16482cb059a0a5c010855f003a158400f855d0aca00cc0e981f703d20d5c1a64021800a001c12182cb052e044c2f280f50092150c2bb80210ada15ec0bb8033045a07dc035831506fe0d442f781ea809303d4002800704860b2c14b81130bca009400b403184660b4a00bc001091e005c24d8497093e05dc115803303a607dc3024007800a001c014c001004a1252003c0050226001c012c08d0bbd0026019854103660e22003c001091e06cc0034005800a002400085b2800b002427e800509ee070427984eb09ee13bc012823309f500960298025005213fa012c07f01e200c4035831107060cec012833280530b5c2814025826a140a004c009004a00043164025801200142af850d0016159c2a682db054a159416781cd0885002e312850d0a9a158c13a81cd08650026000800b0012004e2d584988013013c07a80050382002400582dd009a08dc0098025009216ac000849b05aa00a4000849b0902089410e840903761142024c5ab0091004e00280090016004c16e804d0b56010a026c0010b561282024c001091a178c24d803100d60b5419e831102ae0e0c0a9833b0222185c0c540438002123c24d81b3055e18a2014c087020900960008491011600042d48490801b0fdc1fd8275055e161a005c0050012070407a804f001614c42a8857d0a1e00c40e3807f001a00a42bc8025050a08a402840298a1e15f407a804f047a0bb4035843707fe0c440618383064e040a006c5510a1e071c2be854303660fec1ff82bb05ba0ff2005c0050012002c0068049004a010c00080290911010e0e081c7009a14ec16e85330552010a026c07f038e03d4027804d046e0146018815102ae058c0c485c5025e1482026c1c701ea013c1428031032a05440ab81630b7e04bc2924049800a002401280290002128424485a3093a071c1768436801b00340124047862a0dfc1a8804903de07a2012c5dd02a1002e0028009038203d4027801305ba180415480470366009401e8313070a0cd4026810d001501360a782af0a2a071c2ec83fc808f152c2848545038e010e16a8442802b0004250848f09120abc0d981c8802714f425d855680130014004815102aa04440b58013038203d402780150c02010c2e78155022205440ab8001091a178c30b8127014a170a021c0010b9e1242020c55504ea10cc20881bb08c500260028001001212642d5803f8a8606cc2a8850f038e0fe2006c00100521242001c001091e124424485a30366000a004c00d0b56002429381b3000a14a428381c707ee09d43118536801300342d58008807b08ac1c3403b83de011a014c0350b9d0026002800d038200243118085006203d402780230366043401b8313070a0c9419a814b02ae019c01480d7019a032404b85ea806f00dc2a985110afe01fc0db4037845601ac04180810a1500a6042803500ce01a40738355044602641018264804714f42848547038e09d42194009800a08940748623004606cc00482750821008e29e84ab0a12151410e81c708590036000848f0366188c0034009896e144c2bf80db043a0f02003c0010b461042002c007000200142434007800e000424a8005800a00340aa4007809e03d4003831b0c0200140aa815102ae05840af8009001b02340064007800a0554000802300da001c0068486800f0014011806d02aa0004003800d0929008e0aa801307aa0b22003c04f000e00140a8815702c2057c300829d00120f44036800d02a90026000800909310036009804480130004246849b091612040bd8029043a01dc0cd805c800b0024003802d01ea157c295853f0ace0abc154855d000a0a84062841e800f003427b8007004500360038272801712ec29d400983460034004802d0016023401b8044805b146407f4025858615ba005c001091a125424c84a103660abc1548209092d002631b800b004a13fc275808100120f42012c3d1001a002c1218009003e008400d85130102031a010c5770102143a00fc5610102143200dc2750421005e00084890102126a006c00d0002123c01b85b8801b00342f285090a86152c11b85270062002c00b806b003302042a240178a9608dc29380310002123c046831506fe0d442a081d3012a07a40f7804c801b00dc1e885430a8a08ac29380310002123c00585e50486005c03580770019005e2a1854103a613c42a382750456000424785e506260e141ac820f043a00362e784aa8017002c0bb81750a55) (ReplayFast.packedGroup 5 0x6a41ee401980ca011c00c401d8142007202cc58b0b2a02dc2c94055885a076c217403785c20962011c03700aa0eba00ec01d0352008a008c20b0021005e0c9801680af078c1494055813e02841e1400782320664003828e802f046400b405387ba0bcc1f24051889a0bcc215404f82560482026c2cb05b101260ef8292808f03a404d80a6808b051c0ad404384f60ed200dc197000e006a01dc20b007501060d782e68077094c01d403f834a0b9a01ec3c905e60f1201dc27b04ed00e601c82f505de110201cc43f05e611da01bc0a301420e8201ac43905e611c200ac0150b6e1122016c03505ee00b201ac44105e210f2019c3f305e60fba018c41d05e60fe2017c45305e610ba016c47505e610f2014c02304b5009e08d815c803b028400e402584a20952011c363001e0662010c0a104b5004614480110561005e144828d002e0dc2003c0070681007e13682e4803b093c135825680370a24148401980ca03aa008c28b00220dca00bc00f032d00560c981b88027064c0da401187020db2007c34b068900361b5836080170dec1ba400786f60dba002c37b0671000e13782e48003002c0018001000a035400885b90932125402980d101be035c070809d0002124424286190902120c0b8802f01f2009c0038059061a0e14189803d0935001e000815702b205442474005800600040078003000200340058007022601f40018005013a00042488613090a122407c81c70c3e120c04980b100020274242802f00a6034406b810106520cac1bf8377063e0c5c055806b04be08a411a82870939003e0028494801b1264002c61f006a173c002400b8006038c00380390002002c2d884948017001c01c85b1000e000c0008499000212240788053022600e400b8297058a04b2003c0bf0005001607580d08007000c27e8005022600b427d81d3046613dc27881770002121c2f284ff0a0607dc00385ab09d5001e01980f1010201ac188831507060dfc1ae8351042607a2001c007000a000c000800d0929001e0018005007216e400581b3000e001408980010922004c00a83f7038a003c2494015800218942d140138002124424c84a105ba010a007c001092e067c31284850b46127413385f0800f000c0028039011e001c00580450002126425d84a08017001400180010226003424740078006000400980050006001c2d5800a801b00e42dc400b836600c400084970016074c00084970936127c0fb8033036605dc04781130bca063c0b2815709160a54085813f066e0dfc1a881e9052e0b2c12185a307b20aac209400b8002126c0478481044a087420185a304860cb2003c0050006))) (q (ReplayFast.packedGroup 4 0x13401c801b0096005c018801f008e09740138039008610c41ef81bb00b200940008458804f012c010c2830042009c2ce802b0b1900862d08591006e167a00dc0210b42166400d859c804300fc01080410b2d00fe2cd80450b3d001601f8004800f00fc0034029807e00a2027c03f0331005600a802c804f0104013858e8017002c016403984f6005a005c00b0071000e0018038802f00e4016800b08e2005c01283e4802f004c019802d07ca00c401c800b08e2005c239404d803e016a024c2710071007608c801c8087010c1dc401f803e00e2000c1e303be0002023c2e5007101160f88050808307dc028403783f20142015c20100a1009e0fe8050804b0ab4028402183fe014200dc1f300a1005e01f8016802b18dc16f400d83b20142005c0410016013c16f800b03f60132005c00b005e00c414a8293022a047c0eb8033008e11241a182e5001a09a40108025076d002e02480570001001600580048027010401c400b87220bcc1cd4001842e0002003c0a30232066400380370685001608d82890326051c224801500360d0419f802b000a002c1a38027008a0acc15a801300ea037410f817f046e03d43044037801a00da02dc2f30861013e14a804f054d00fe01f8038808f011c02d81ad034e0e9202dc3ef03560ec2023c3a307ae) (q (ReplayFast.packedGroup 3 0xbcc005800500260004019801f00060ee400d845b003a0f92002c01300160004179801680030004019802f006a014c08c804704d20014004800d004a001c01e4009800200bc00184310046093c12b800f06c500160008035001200b400a82df0032063c00281d700c500260088009004200040018431005e011c13485b506be0d942168441007610ea010c00100aa00d2002c04704d20012008c035005a0004017800d085a10ec16c83dd00120adc0128010800b000421d838f005e00cc1f3811b00520014018401f801600d2007c00f009d006e01780018092002400f80010b5e008400b80390099000600f8283002e) (ReplayFast.packedGroup 0 0x580130002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14047 : (runProg 5 (evenMask 217) (s14047,get4 s14047 0) p14047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h66 h69 h76 h79 h84 h87 h91 h96 h99 h104 h112 h116 h123 h125
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u125 (R u121 Z2950 121) 125)
  have u113 := (R u125 (R u121 Z2958 121) 125)
  have u105 := (R u125 (R u121 Z2959 121) 125)
  have u89 := (R u125 (R u121 Z2960 121) 125)
  have u61 := (R u125 Z3124 125)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u126 (R u125 Z3195 125) 126)
  have u118 := (R u126 (R u125 Z3197 125) 126)
  have u110 := (R u126 (R u125 Z3198 125) 126)
  have u94 := (R u126 (R u125 Z3199 125) 126)
  have u127 := (R u126 (R u125 (R u121 Z3151 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3155 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3156 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3157 121) 125) 126)
  have u95 := (R (R (R (R (R Z1603 u79 79) u87 87) u93 93) u96 96) u127 127)
  have good : Claims4 f s14047 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1837,(R (R Z5524 u93 93) u109 109),(R u1 Z5 1)⟩,⟨(R u7 Z343 7),Z2427,(R u125 Z5956 125),(R u7 Z343 7)⟩,⟨Z779,Z3328,(R u125 Z6284 125),Z779⟩,⟨Z1182,Z3861,(R u125 (R (R Z6684 u104 104) u116 116) 125),Z1182⟩⟩,⟨⟨(R u1 Z37 1),Z1957,(R Z5578 u93 93),(R u1 Z37 1)⟩,⟨Z456,Z2632,(R u125 Z6028 125),Z456⟩,⟨(R (R Z911 u66 66) u84 84),Z3427,(R u125 (R Z6384 u104 104) 125),(R (R Z911 u66 66) u84 84)⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u95 95) u123 123),(R (R Z4738 u76 76) u96 96),(R (R Z7846 u104 104) u116 116),(R (R (R u91 (R Z1390 u89 89) 91) u95 95) u123 123)⟩⟩,⟨⟨Z163,(R u71 Z2019 71),(R (R (R (R Z5637 u48 48) u96 96) u112 112) u127 127),Z163⟩,⟨Z606,Z2849,(R u125 Z6120 125),Z606⟩,⟨Z989,Z3568,(R u125 (R Z6468 u99 99) 125),Z989⟩,⟨Z1577,(R Z4968 u93 93),Z1577,Z1577⟩⟩,⟨⟨Z287,Z2200,(R (R (R (R Z5819 u48 48) u109 109) u112 112) u117 117),Z287⟩,⟨Z680,(R u57 Z2945 57),(R u125 Z6212 125),Z680⟩,⟨Z1105,Z3713,(R u125 (R (R Z6584 u95 95) u104 104) 125),Z1105⟩,⟨Z1749,(R (R (R Z5171 u84 84) u109 109) u127 127),Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1876,(R Z5539 u93 93),(R u1 Z15 1)⟩,⟨(R u71 Z363 71),(R u57 Z2512 57),(R u125 Z5972 125),(R u71 Z363 71)⟩,⟨(R u1 Z814 1),Z3357,(R u125 Z6304 125),(R u1 Z814 1)⟩,⟨Z1206,(R (R (R Z4393 u48 48) u93 93) u112 112),(R u125 (R Z6712 u116 116) 125),Z1206⟩⟩,⟨⟨(R u1 Z41 1),Z1977,(R (R Z5585 u93 93) u127 127),(R u1 Z41 1)⟩,⟨(R Z514 u27 27),(R (R (R Z2665 u99 99) u113 113) u123 123),(R u125 Z6052 125),(R Z514 u27 27)⟩,⟨(R Z943 u27 27),Z3471,(R u125 Z6408 125),(R Z943 u27 27)⟩,⟨Z1406,(R (R (R Z4818 u76 76) u93 93) u109 109),Z1406,Z1406⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z2053,(R (R (R Z5649 u96 96) u117 117) u127 127),(R (R Z190 u66 66) u84 84)⟩,⟨Z620,(R (R (R Z2875 u87 87) u117 117) u127 127),(R u125 (R Z6144 u99 99) 125),Z620⟩,⟨Z1038,Z3610,(R u125 (R Z6488 u116 116) 125),Z1038⟩,⟨(R u64 Z1615 64),(R (R (R Z5041 u48 48) u112 112) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z2242,(R (R Z5831 u109 109) u127 127),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z702 u94 94) u110 110),(R u64 Z3220 64),(R u125 Z6232 125),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1127 u94 94) u118 118),Z3756,(R u125 Z6620 125),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1788,(R (R Z5243 u96 96) u117 117),Z1788,Z1788⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1895,(R (R (R (R Z5559 u48 48) u93 93) u109 109) u112 112),(R u65 Z25 65)⟩,⟨Z387,(R (R Z2585 u54 54) u58 58),(R u125 Z5988 125),Z387⟩,⟨(R u65 Z843 65),Z3382,(R u125 (R Z6332 u104 104) 125),(R u65 Z843 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z4443 u48 48) u96 96) u112 112),(R Z6881 u116 116),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1987 7),(R (R (R Z5618 u48 48) u96 96) u112 112),(R u7 (R u1 Z100 1) 7)⟩,⟨Z547,(R (R Z2740 u54 54) u61 61),(R u125 (R Z6076 u99 99) 125),Z547⟩,⟨Z973,Z3501,(R u125 Z6428 125),Z973⟩,⟨Z1459,(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),Z1459,Z1459⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u57 Z2089 57),(R Z5751 u127 127),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R u64 Z2886 64),(R u125 Z6172 125),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z3645,(R u125 Z6512 125),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u1 Z1663 1),(R Z5051 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),Z2282,(R (R (R Z5842 u48 48) u112 112) u127 127),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨(R u7 Z713 7),(R u64 (R u62 Z3266 62) 64),(R u125 Z6248 125),(R u7 Z713 7)⟩,⟨(R u7 Z1137 7),Z3783,(R u125 (R Z6644 u99 99) 125),(R u7 Z1137 7)⟩,⟨Z1819,(R (R (R Z5399 u48 48) u112 112) u117 117),Z1819,Z1819⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R Z5563 u93 93) u109 109),(R u65 Z32 65)⟩,⟨(R u65 Z415 65),Z2619,(R u125 Z6008 125),(R u65 Z415 65)⟩,⟨Z879,Z3388,(R u125 Z6360 125),Z879⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z4646 u109 109) u127 127),(R Z7809 u104 104),(R (R Z1314 u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1995 7),(R (R (R Z5632 u48 48) u96 96) u112 112),(R u71 (R u65 Z126 65) 71)⟩,⟨Z560,Z2826,(R u125 Z6100 125),Z560⟩,⟨Z982,Z3531,(R u125 (R Z6444 u116 116) 125),Z982⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R (R Z4888 u48 48) u76 76) u112 112) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩⟩,⟨⟨Z268,(R (R Z2161 u46 46) u58 58),(R (R Z5796 u48 48) u112 112),Z268⟩,⟨Z653,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R u125 Z6188 125),Z653⟩,⟨Z1079,Z3663,(R u125 (R Z6536 u95 95) 125),Z1079⟩,⟨Z1726,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1726,Z1726⟩⟩,⟨⟨(R u7 Z339 7),Z2401,(R Z5863 u117 117),(R u7 Z339 7)⟩,⟨(R u7 Z722 7),Z3318,(R u125 Z6264 125),(R u7 Z722 7)⟩,⟨(R u7 Z1145 7),Z3824,(R u125 Z6664 125),(R u7 Z1145 7)⟩,⟨Z1825,(R (R (R (R Z5514 u48 48) u93 93) u96 96) u112 112),Z1825,Z1825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1859,(R (R Z5534 u93 93) u109 109),(R u1 Z6 1)⟩,⟨(R u7 Z344 7),(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),(R u125 Z5960 125),(R u7 Z344 7)⟩,⟨(R Z782 u48 48),Z3351,(R u125 (R Z6288 u116 116) 125),(R Z782 u48 48)⟩,⟨Z1195,Z3866,(R u125 (R Z6688 u104 104) 125),Z1195⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R Z5580 u93 93) u127 127),(R u1 Z38 1)⟩,⟨Z459,(R (R (R (R Z2660 u99 99) u113 113) u116 116) u123 123),(R u125 Z6032 125),Z459⟩,⟨(R Z938 u27 27),Z3428,(R u125 Z6392 125),(R Z938 u27 27)⟩,⟨(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123),(R (R (R u91 (R Z1393 u89 89) 91) u95 95) u123 123)⟩⟩,⟨⟨Z164,(R u71 Z2023 71),(R Z5644 u96 96),Z164⟩,⟨Z609,Z2850,(R u125 Z6124 125),Z609⟩,⟨Z990,Z3569,(R u125 Z6472 125),Z990⟩,⟨(R Z1579 u27 27),(R Z4981 u96 96),(R Z1579 u27 27),(R Z1579 u27 27)⟩⟩,⟨⟨Z288,Z2207,(R (R (R (R Z5822 u48 48) u109 109) u112 112) u127 127),Z288⟩,⟨Z683,(R (R (R u57 Z2948 57) u58 58) u61 61),(R u125 (R Z6216 u104 104) 125),Z683⟩,⟨Z1108,Z3715,(R u125 (R Z6592 u95 95) 125),Z1108⟩,⟨Z1755,(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1879,(R (R Z5541 u93 93) u127 127),(R u1 Z16 1)⟩,⟨(R u71 Z365 71),(R (R Z2581 u54 54) u58 58),(R u125 Z5976 125),(R u71 Z365 71)⟩,⟨(R u1 Z817 1),Z3372,(R u125 Z6308 125),(R u1 Z817 1)⟩,⟨Z1207,(R (R Z4405 u93 93) u117 117),(R (R Z6854 u95 95) u116 116),Z1207⟩⟩,⟨⟨(R u1 Z44 1),(R u7 Z1981 7),(R (R (R Z5591 u48 48) u96 96) u112 112),(R u1 Z44 1)⟩,⟨Z515,Z2670,(R u125 Z6056 125),Z515⟩,⟨(R u91 Z958 91),Z3472,(R u125 (R Z6416 u95 95) 125),(R u91 Z958 91)⟩,⟨Z1408,(R (R (R Z4822 u76 76) u93 93) u117 117),Z1408,Z1408⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R Z2054 u48 48),(R (R Z5651 u96 96) u127 127),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z621,(R (R (R Z2877 u87 87) u117 117) u127 127),(R u125 Z6148 125),Z621⟩,⟨Z1044,Z3620,(R u125 Z6492 125),Z1044⟩,⟨(R u64 Z1616 64),(R Z5047 u117 117),(R u64 Z1616 64),(R u64 Z1616 64)⟩⟩,⟨⟨(R u7 Z317 7),Z2246,(R (R Z5832 u109 109) u117 117),(R u7 Z317 7)⟩,⟨(R (R Z704 u94 94) u110 110),(R u64 Z3221 64),(R u125 Z6236 125),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1128 u94 94) u118 118),Z3763,(R u125 Z6628 125),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1790,(R Z5284 u127 127),Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1897,(R (R Z5560 u93 93) u109 109),(R u65 Z26 65)⟩,⟨(R u1 Z389 1),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R u125 Z5992 125),(R u1 Z389 1)⟩,⟨(R u65 Z849 65),Z3384,(R u125 Z6340 125),(R u65 Z849 65)⟩,⟨(R u57 Z1242 57),(R (R Z4595 u48 48) u112 112),(R (R Z7143 u95 95) u116 116),(R u57 Z1242 57)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1990 7),(R (R (R (R Z5625 u48 48) u96 96) u109 109) u112 112),(R u7 (R u1 Z101 1) 7)⟩,⟨Z548,(R (R Z2741 u54 54) u61 61),(R u125 Z6080 125),Z548⟩,⟨Z976,Z3505,(R u125 (R Z6432 u104 104) 125),Z976⟩,⟨Z1461,(R (R (R Z4834 u76 76) u96 96) u117 117),Z1461,Z1461⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u57 Z2095 57),(R (R (R Z5773 u48 48) u112 112) u127 127),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R u64 Z2887 64),(R u125 Z6176 125),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z3647,(R u125 (R Z6516 u104 104) 125),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u1 Z1672 1),(R (R Z5053 u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R u7 Z335 7),Z2308,(R (R (R (R Z5849 u48 48) u112 112) u117 117) u127 127),(R u7 Z335 7)⟩,⟨(R u7 Z716 7),(R u64 (R u62 Z3268 62) 64),(R u125 Z6252 125),(R u7 Z716 7)⟩,⟨(R u7 Z1139 7),Z3805,(R u125 (R (R Z6648 u99 99) u116 116) 125),(R u7 Z1139 7)⟩,⟨Z1821,(R (R (R Z5402 u48 48) u112 112) u127 127),Z1821,Z1821⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1924,(R (R (R Z5565 u93 93) u109 109) u127 127),(R u65 Z33 65)⟩,⟨(R u65 Z418 65),Z2623,(R u125 (R Z6012 u104 104) 125),(R u65 Z418 65)⟩,⟨Z882,Z3390,(R u125 (R Z6368 u95 95) 125),Z882⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z4671 u48 48) u112 112) u127 127),(R Z7815 u116 116),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z141,(R u7 Z1996 7),(R (R (R (R Z5634 u48 48) u96 96) u112 112) u117 117),Z141⟩,⟨Z599,Z2827,(R u125 Z6104 125),Z599⟩,⟨Z984,Z3545,(R u125 Z6448 125),Z984⟩,⟨Z1557,(R (R Z4898 u76 76) u117 117),Z1557,Z1557⟩⟩,⟨⟨Z269,(R (R Z2162 u46 46) u58 58),(R (R (R Z5801 u48 48) u112 112) u127 127),Z269⟩,⟨Z654,(R (R (R Z2926 u116 116) u118 118) u128 128),(R u125 Z6192 125),Z654⟩,⟨(R (R Z1098 u30 30) u54 54),Z3665,(R u125 (R Z6572 u95 95) 125),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1729,(R (R (R Z5114 u84 84) u93 93) u127 127),Z1729,Z1729⟩⟩,⟨⟨(R u7 Z340 7),Z2413,(R Z5867 u127 127),(R u7 Z340 7)⟩,⟨(R u7 Z723 7),Z3319,(R u125 (R Z6268 u99 99) 125),(R u7 Z723 7)⟩,⟨(R u7 Z1146 7),Z3830,(R u125 (R Z6668 u116 116) 125),(R u7 Z1146 7)⟩,⟨Z1827,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1827,Z1827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5537 u93 93),(R u1 Z7 1)⟩,⟨(R u71 Z361 71),(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),(R u125 Z5964 125),(R u71 Z361 71)⟩,⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z3352,(R u125 Z6292 125),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1203,Z3868,(R u125 (R Z6704 u116 116) 125),Z1203⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z5581 u93 93) u117 117),(R u1 Z39 1)⟩,⟨(R (R Z488 u66 66) u76 76),(R (R (R Z2661 u113 113) u116 116) u123 123),(R u125 Z6040 125),(R (R Z488 u66 66) u76 76)⟩,⟨Z940,Z3443,(R u125 Z6400 125),Z940⟩,⟨Z1394,(R (R (R Z4792 u48 48) u76 76) u112 112),Z1394,Z1394⟩⟩,⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R (R Z2024 u99 99) u104 104),(R (R Z5647 u96 96) u117 117),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z615,Z2857,(R u125 Z6128 125),Z615⟩,⟨Z1023,Z3570,(R u125 (R Z6476 u104 104) 125),Z1023⟩,⟨Z1611,(R (R (R Z4984 u48 48) u96 96) u112 112),Z1611,Z1611⟩⟩,⟨⟨Z293,(R (R (R Z2236 u99 99) u105 105) u123 123),(R (R Z5828 u109 109) u117 117),Z293⟩,⟨Z689,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R u125 Z6224 125),Z689⟩,⟨Z1114,Z3733,(R u125 (R (R Z6596 u95 95) u116 116) 125),Z1114⟩,⟨Z1779,(R (R (R (R Z5177 u48 48) u84 84) u112 112) u127 127),Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1888,(R (R Z5551 u93 93) u109 109),(R u1 Z17 1)⟩,⟨(R u71 Z366 71),(R (R Z2582 u54 54) u58 58),(R u125 Z5980 125),(R u71 Z366 71)⟩,⟨(R u1 Z823 1),Z3373,(R u125 (R Z6316 u95 95) 125),(R u1 Z823 1)⟩,⟨Z1224,(R (R Z4418 u93 93) u127 127),(R Z6866 u99 99),Z1224⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1984 7),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z519 u27 27),Z2682,(R u125 Z6060 125),(R Z519 u27 27)⟩,⟨(R (R Z966 u84 84) u87 87),Z3488,(R u125 Z6420 125),(R (R Z966 u84 84) u87 87)⟩,⟨Z1411,(R (R (R Z4825 u76 76) u93 93) u127 127),Z1411,Z1411⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R Z2055 u48 48),(R (R (R Z5692 u48 48) u112 112) u127 127),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨Z623,Z2878,(R u125 (R Z6152 u104 104) 125),Z623⟩,⟨Z1047,Z3642,(R u125 (R Z6500 u95 95) 125),Z1047⟩,⟨(R u64 Z1626 64),Z5048,(R u64 Z1626 64),(R u64 Z1626 64)⟩⟩,⟨⟨(R u71 Z322 71),Z2271,(R (R (R Z5834 u109 109) u117 117) u127 127),(R u71 Z322 71)⟩,⟨(R u7 Z707 7),Z3231,(R u125 Z6240 125),(R u7 Z707 7)⟩,⟨(R u7 Z1132 7),Z3778,(R u125 (R Z6632 u99 99) 125),(R u7 Z1132 7)⟩,⟨Z1791,(R (R Z5309 u117 117) u127 127),Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R Z5561 u93 93) u109 109),(R u65 Z27 65)⟩,⟨(R u1 Z392 1),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R u125 (R Z5996 u95 95) 125),(R u1 Z392 1)⟩,⟨Z864,Z3385,(R u125 Z6348 125),Z864⟩,⟨Z1288,(R Z4619 u127 127),(R (R Z7459 u95 95) u116 116),Z1288⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1992 7),(R (R Z5627 u96 96) u109 109),(R u71 (R u65 Z115 65) 71)⟩,⟨Z551,(R (R Z2744 u54 54) u61 61),(R u125 (R Z6084 u104 104) 125),Z551⟩,⟨Z977,Z3519,(R u125 Z6436 125),Z977⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z4869 u48 48) u76 76) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨Z247,(R (R Z2157 u46 46) u58 58),(R (R Z5792 u109 109) u117 117),Z247⟩,⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),Z2888,(R u125 Z6180 125),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z3649,(R u125 Z6524 125),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u65 Z1692 65),(R Z5055 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u7 Z337 7),Z2310,(R (R (R Z5851 u48 48) u112 112) u127 127),(R u7 Z337 7)⟩,⟨(R u7 Z719 7),(R u64 (R u62 Z3277 62) 64),(R u125 Z6256 125),(R u7 Z719 7)⟩,⟨(R u7 Z1141 7),Z3806,(R u125 (R Z6652 u99 99) 125),(R u7 Z1141 7)⟩,⟨Z1822,(R (R Z5414 u117 117) u127 127),Z1822,Z1822⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z1928,(R (R (R (R Z5571 u48 48) u93 93) u112 112) u127 127),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u65 Z424 65),Z2625,(R u125 Z6020 125),(R u65 Z424 65)⟩,⟨Z885,Z3422,(R u125 (R Z6376 u99 99) 125),Z885⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z4707 u127 127),(R (R Z7824 u99 99) u104 104),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩,⟨⟨Z158,(R u7 Z1997 7),(R (R (R Z5635 u48 48) u96 96) u112 112),Z158⟩,⟨Z602,Z2830,(R u125 Z6112 125),Z602⟩,⟨Z986,Z3550,(R u125 Z6452 125),Z986⟩,⟨Z1568,(R (R (R Z4900 u76 76) u117 117) u127 127),Z1568,Z1568⟩⟩,⟨⟨Z270,Z2177,(R Z5810 u127 127),Z270⟩,⟨Z657,(R (R (R Z2928 u104 104) u118 118) u128 128),(R u125 (R Z6200 u95 95) 125),Z657⟩,⟨(R (R Z1101 u30 30) u54 54),Z3689,(R u125 (R (R Z6576 u95 95) u99 99) 125),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1739,(R (R (R (R Z5120 u48 48) u84 84) u96 96) u112 112),Z1739,Z1739⟩⟩,⟨⟨(R u7 Z341 7),(R Z2423 u48 48),(R (R Z5870 u117 117) u127 127),(R u7 Z341 7)⟩,⟨(R u7 Z725 7),Z3322,(R u125 Z6272 125),(R u7 Z725 7)⟩,⟨(R u7 Z1148 7),Z3839,(R u125 Z6672 125),(R u7 Z1148 7)⟩,⟨Z1828,(R (R Z5518 u93 93) u96 96),Z1828,Z1828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z1871,(R (R Z5538 u93 93) u117 117),(R u1 Z13 1)⟩,⟨(R u71 Z362 71),(R (R (R Z2453 u79 79) u109 109) u127 127),(R u125 Z5968 125),(R u71 Z362 71)⟩,⟨Z811,Z3353,(R u125 Z6300 125),Z811⟩,⟨Z1205,Z3881,(R u125 Z6708 125),Z1205⟩⟩,⟨⟨(R u1 Z40 1),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u1 Z40 1)⟩,⟨(R (R Z490 u66 66) u76 76),(R (R (R (R Z2663 u99 99) u113 113) u116 116) u123 123),(R u125 Z6048 125),(R (R Z490 u66 66) u76 76)⟩,⟨(R Z942 u27 27),Z3469,(R u125 Z6404 125),(R Z942 u27 27)⟩,⟨Z1405,(R (R Z4795 u76 76) u117 117),Z1405,Z1405⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R Z2052 u48 48),(R (R Z5648 u96 96) u117 117),(R (R Z189 u66 66) u76 76)⟩,⟨Z618,(R (R (R Z2873 u87 87) u117 117) u127 127),(R u125 (R Z6136 u95 95) 125),Z618⟩,⟨Z1032,Z3589,(R u125 Z6484 125),Z1032⟩,⟨Z1614,(R (R Z5032 u109 109) u117 117),Z1614,Z1614⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z2241 u99 99) u105 105) u123 123),(R Z5829 u109 109),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z701 u94 94) u110 110),(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R u125 (R Z6228 u116 116) 125),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1126 u94 94) u118 118),Z3754,(R u125 (R Z6600 u95 95) 125),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1787,(R (R (R Z5240 u48 48) u96 96) u112 112),Z1787,Z1787⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1893,(R (R Z5558 u93 93) u127 127),(R u1 Z18 1)⟩,⟨(R u71 Z368 71),(R Z2584 u58 58),(R u125 Z5984 125),(R u71 Z368 71)⟩,⟨(R u65 Z840 65),Z3375,(R u125 Z6328 125),(R u65 Z840 65)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z4441 u48 48) u96 96) u112 112),(R Z6875 u104 104),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1986 7),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z541 u76 76) u79 79),Z2735,(R u125 (R Z6068 u95 95) 125),(R (R Z541 u76 76) u79 79)⟩,⟨Z971,Z3498,(R u125 (R Z6424 u99 99) 125),Z971⟩,⟨(R u91 Z1424 91),(R (R Z4828 u76 76) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u57 Z2086 57),(R (R (R Z5725 u48 48) u109 109) u112 112),(R u7 (R u1 Z205 1) 7)⟩,⟨Z625,Z2885,(R u125 Z6168 125),Z625⟩,⟨Z1049,Z3644,(R u125 (R Z6508 u99 99) 125),Z1049⟩,⟨Z1659,(R Z5050 u127 127),Z1659,Z1659⟩⟩,⟨⟨(R u71 Z329 71),Z2276,(R (R Z5836 u109 109) u127 127),(R u71 Z329 71)⟩,⟨(R u7 Z710 7),(R u64 (R u62 Z3265 62) 64),(R u125 Z6244 125),(R u7 Z710 7)⟩,⟨(R u7 Z1135 7),Z3780,(R u125 (R (R Z6636 u99 99) u104 104) 125),(R u7 Z1135 7)⟩,⟨Z1818,(R (R (R Z5345 u48 48) u96 96) u112 112),Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u65 Z31 65)⟩,⟨(R u1 Z398 1),Z2613,(R u125 (R Z6004 u99 99) 125),(R u1 Z398 1)⟩,⟨Z875,Z3386,(R u125 Z6352 125),Z875⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z4630 u109 109),(R Z7800 u99 99),(R (R Z1310 u30 30) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1993 7),(R (R (R Z5631 u96 96) u109 109) u127 127),(R u71 (R u65 Z125 65) 71)⟩,⟨Z557,Z2825,(R u125 Z6092 125),Z557⟩,⟨Z980,Z3521,(R u125 Z6440 125),Z980⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z4876 u48 48) u76 76) u109 109) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨Z267,(R (R Z2159 u46 46) u58 58),(R (R Z5795 u109 109) u127 127),Z267⟩,⟨Z652,Z2897,(R u125 Z6184 125),Z652⟩,⟨Z1076,Z3651,(R u125 Z6532 125),Z1076⟩,⟨Z1712,(R (R (R Z5081 u48 48) u84 84) u112 112),Z1712,Z1712⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z2316 u46 46) u61 61),(R (R (R Z5852 u48 48) u112 112) u127 127),(R u7 Z338 7)⟩,⟨(R u7 Z720 7),(R u64 (R u62 Z3279 62) 64),(R u125 (R Z6260 u95 95) 125),(R u7 Z720 7)⟩,⟨(R u7 Z1143 7),Z3823,(R u125 (R Z6656 u104 104) 125),(R u7 Z1143 7)⟩,⟨Z1824,(R (R (R Z5513 u93 93) u96 96) u109 109),Z1824,Z1824⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1931,(R (R Z5577 u93 93) u117 117),(R u1 Z36 1)⟩,⟨Z452,Z2630,(R u125 (R Z6024 u116 116) 125),Z452⟩,⟨Z908,Z3425,(R u125 Z6380 125),Z908⟩,⟨(R u91 Z1375 91),(R (R Z4718 u117 117) u127 127),(R (R Z7830 u99 99) u116 116),(R u91 Z1375 91)⟩⟩,⟨⟨Z162,(R u71 Z2018 71),(R (R (R Z5636 u48 48) u96 96) u112 112),Z162⟩,⟨Z603,Z2836,(R u125 Z6116 125),Z603⟩,⟨Z987,Z3563,(R u125 (R Z6460 u95 95) 125),Z987⟩,⟨Z1569,(R (R Z4907 u84 84) u93 93),Z1569,Z1569⟩⟩,⟨⟨Z271,Z2189,(R (R (R Z5818 u48 48) u109 109) u112 112),Z271⟩,⟨Z679,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R u125 (R Z6208 u99 99) 125),Z679⟩,⟨Z1103,Z3707,(R u125 (R Z6580 u95 95) 125),Z1103⟩,⟨Z1746,(R (R (R Z5158 u48 48) u84 84) u112 112),Z1746,Z1746⟩⟩,⟨⟨(R u7 Z342 7),(R Z2425 u48 48),(R (R Z5871 u117 117) u127 127),(R u7 Z342 7)⟩,⟨Z770,Z3326,(R u125 (R Z6276 u104 104) 125),Z770⟩,⟨(R u7 Z1149 7),Z3854,(R u125 (R Z6680 u104 104) 125),(R u7 Z1149 7)⟩,⟨Z1830,(R (R (R Z5520 u93 93) u96 96) u127 127),Z1830,Z1830⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p14047 ok14047)
