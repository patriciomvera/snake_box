import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s19226 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 8559982881516640485388) (lf 548899) (lf 548899)) (lf 11745452199) (lf 123159866671304) (lf 3162383)) (node (node (lf 14027202705) (lf 8560226080294565445652) (lf 14027202705) (lf 14027202705)) (lf 69823350956091) (lf 1153045214564909264) (lf 3440993)) (node (node (lf 103914654638221) (lf 7969885240535582031904) (lf 103914654638221) (lf 103914654638221)) (lf 126457663258823) (lf 128108541542600) (lf 112161729380396)) (node (node (lf 125905692565637) (lf 999900284157935664) (lf 125905692565637) (lf 125905692565637)) (lf 101553310987325458780586000) (lf 1040503) (lf 125358016593996))) (node (node (node (lf 10000375941) (lf 101164465553420) (lf 10000375941) (lf 10000375941)) (lf 105564995960976) (lf 122060489179290) (lf 3309863)) (node (node (lf 117108525670547) (lf 936849887629803542) (lf 117108525670547) (lf 117108525670547)) (lf 1581121) (lf 1876069) (lf 3375481)) (node (node (lf 10805829787) (lf 828759099465662500) (lf 10805829787) (lf 10805829787)) (lf 15638077641) (lf 7315693613) (lf 105565599039546)) (node (node (lf 162734700625956) (lf 118759604551748) (lf 162734700625956) (lf 162734700625956)) (lf 1008921229187940496) (lf 136904835801273) (lf 666609718516678668))) (node (node (node (lf 95118293049477) (lf 8559982885914686996500) (lf 95118293049477) (lf 95118293049477)) (lf 12819161239) (lf 8523620447) (lf 3440961)) (node (node (lf 1269787) (lf 7305631313796454940698) (lf 1269787) (lf 1269787)) (lf 141300197630113) (lf 131407277777123) (lf 3383707)) (node (node (lf 53330676293649) (lf 972867685371641892) (lf 53330676293649) (lf 53330676293649)) (lf 44535388921869) (lf 17114718383) (lf 1736788)) (node (node (lf 11068532859376786243596) (lf 1071978769453793374) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 134154915848402) (lf 1941693) (lf 1103509463061299236))) (node (node (node (lf 1187857) (lf 828753600833699860) (lf 1187857) (lf 1187857)) (lf 105015911211163) (lf 1843297) (lf 3211601)) (node (node (lf 981871590655615122) (lf 828753601639006240) (lf 981871590655615122) (lf 981871590655615122)) (lf 1017928978064261315) (lf 1908841) (lf 126454307012636)) (node (node (lf 2886000675) (lf 891813892429758502) (lf 2886000675) (lf 2886000675)) (lf 6375989319) (lf 2023635) (lf 123157785346106)) (node (lf 8707709976289488437388) (lf 8120967257) (lf 17249067233) (lf 6493920523659648335884)))) (node (node (node (node (lf 1335443) (lf 7674566187574735667212) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 52232909840411) (lf 3293455)) (node (node (lf 10134659219) (lf 7010456384819777716246) (lf 10134659219) (lf 10134659219)) (lf 12953575611) (lf 1153045214162190496) (lf 3424613)) (node (node (lf 846763051944411276) (lf 8560199065293870940192) (lf 846763051944411276) (lf 846763051944411276)) (lf 48933166964805) (lf 15906463915) (lf 136350985551916)) (node (node (lf 125355399856260) (lf 1044931877553078320) (lf 125355399856260) (lf 125355399856260)) (lf 12396644407632368042000) (lf 2040055) (lf 119860995244116))) (node (node (node (lf 1179780) (lf 936825693676273676) (lf 1179780) (lf 1179780)) (lf 1532083) (lf 6241869901) (lf 3260715)) (node (node (lf 116558232961156) (lf 891795194289618966) (lf 116558232961156) (lf 116558232961156)) (lf 175926222913568) (lf 107598678076773038304034852) (lf 3506553)) (node (node (lf 10671579287) (lf 7969786163542802956324) (lf 10671579287) (lf 10671579287)) (lf 1486230763086635074) (lf 1941677) (lf 1523770)) (node (node (lf 11745468587) (lf 999907981276201030) (lf 11745468587) (lf 11745468587)) (lf 745555) (lf 9187586568371679461560) (lf 1103486372243030036))) (node (node (node (lf 774704907479523460) (lf 6493974571253223391252) (lf 774704907479523460) (lf 774704907479523460)) (lf 1107989974287270038) (lf 123710025195727) (lf 3178821)) (node (node (lf 10404224882845128286226) (lf 6493992588950267789338) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9445602264933595480224) (lf 131407277777063) (lf 3539327)) (node (node (lf 123705863938193) (lf 8560181053094384680996) (lf 123705863938193) (lf 123705863938193)) (lf 129756332400842) (lf 1007735) (lf 136354072559706)) (node (node (lf 95119232770189) (lf 999913472794427460) (lf 95119232770189) (lf 95119232770189)) (lf 5973368903) (lf 14093884496544902529118) (lf 101166881923120))) (node (node (node (lf 3288604689) (lf 8560081965106489327636) (lf 3288604689) (lf 3288604689)) (lf 855787295844155546) (lf 53332689952801) (lf 3424597)) (node (node (lf 1286173) (lf 8560081971703559094304) (lf 1286173) (lf 1286173)) (lf 55531042086981) (lf 8121032807) (lf 105563585773596)) (node (node (lf 11476967587) (lf 999900283486847014) (lf 11476967587) (lf 11476967587)) (lf 14027448519) (lf 1728691) (lf 125357211287616)) (node (lf 4228259887) (lf 53332287332425) (lf 17248821441) (lf 7305577262904345001996)))) (node (node (node (node (lf 1089541) (lf 828752500785184780) (lf 1089541) (lf 1089541)) (lf 4362477613) (lf 104576584816600607743361050) (lf 3162395)) (node (node (lf 10403111059) (lf 6125057705276382412822) (lf 10403111059) (lf 10403111059)) (lf 140200686117023) (lf 1876195) (lf 3260783)) (node (node (lf 2214846487) (lf 8191327234213792120864) (lf 2214846487) (lf 2214846487)) (lf 48933703852101) (lf 15235375275) (lf 112161729380396)) (node (node (lf 11745419427) (lf 8560226095687728234544) (lf 11745419427) (lf 11745419427)) (lf 123709085556937) (lf 2039929) (lf 139652204838996))) (node (node (node (lf 1638544) (lf 8560226075896518934540) (lf 1638544) (lf 1638544)) (lf 12550824083) (lf 6510321693) (lf 3309873)) (node (node (lf 10671546515) (lf 8560181045397803286550) (lf 10671546515) (lf 10671546515)) (lf 106115691323553) (lf 1099008066820260004) (lf 3375485)) (node (node (lf 14966579351) (lf 101166076166180) (lf 14966579351) (lf 14966579351)) (lf 13758980291) (lf 1957999) (lf 139650862661696)) (node (node (lf 12550758563) (lf 999910180299456586) (lf 12550758563) (lf 12550758563)) (lf 14698569923) (lf 1007675) (lf 1103512760522489876))) (node (node (node (lf 1216014783430770704) (lf 7305631310497920057364) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16711688377) (lf 140202699612367) (lf 3211591)) (node (node (lf 102815008792731) (lf 999900282681540634) (lf 102815008792731) (lf 102815008792731)) (lf 4765294659) (lf 135805726941351) (lf 8264916049926136627228)) (node (node (lf 1008894837821505680) (lf 8191327236412815376420) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 129756332400780) (lf 1007715) (lf 139653010145376)) (node (node (lf 130304007577741) (lf 7969930299621600002122) (lf 130304007577741) (lf 130304007577741)) (lf 7986536471) (lf 141304358887647) (lf 999913474338046032))) (node (node (node (lf 10805715085) (lf 7969849205141493235732) (lf 10805715085) (lf 10805715085)) (lf 12685107373) (lf 12986944727638820388896) (lf 3359067)) (node (node (lf 18143888187405) (lf 936849888300892192) (lf 18143888187405) (lf 18143888187405)) (lf 1630279) (lf 7047258185) (lf 8265096193911231774748)) (node (node (lf 12013854883) (lf 8560226090190170095654) (lf 12013854883) (lf 12013854883)) (lf 14966972619) (lf 958549) (lf 112163608428616)) (node (lf 7449468971) (lf 8120901717) (lf 3350935) (lf 8191020978444014092300)))) (node (node (node (node (lf 4630683653) (lf 828755799320117260) (lf 4630683653) (lf 4630683653)) (lf 106114751783085) (lf 122610245001371) (lf 3326235)) (node (node (lf 14161240211) (lf 828753600967917590) (lf 14161240211) (lf 14161240211)) (lf 140200551866527) (lf 15504007363) (lf 3359091)) (node (node (lf 4228112411) (lf 7305658340891777351716) (lf 4228112411) (lf 4228112411)) (lf 14564270279) (lf 129757540335786) (lf 125355869110316)) (node (node (lf 7046750245) (lf 999903583229689918) (lf 7046750245) (lf 7046750245)) (lf 1008921229322191048) (lf 1693419988130267224) (lf 136354475212896))) (node (node (node (lf 9887797121270329483268) (lf 828747003763834900) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819308695) (lf 1826911) (lf 3277119)) (node (node (lf 5972959255) (lf 6051252716781923729434) (lf 5972959255) (lf 5972959255)) (lf 106115557105825) (lf 61029942616103) (lf 3473789)) (node (node (lf 6509830173) (lf 999900283352629284) (lf 6509830173) (lf 6509830173)) (lf 981897982156300482) (lf 17114718439) (lf 126457528238156)) (node (node (lf 26941055131661) (lf 999917876880851032) (lf 26941055131661) (lf 26941055131661)) (lf 48933972254741) (lf 2105589) (lf 972865488697360416))) (node (node (node (lf 1433759) (lf 6272631656766815633428) (lf 1433759) (lf 1433759)) (lf 11585104751532957909034) (lf 1144037465621479582) (lf 3162443)) (node (node (lf 120409073885339) (lf 7453223284083444187168) (lf 120409073885339) (lf 120409073885339)) (lf 14161600707) (lf 8781695141208057757862) (lf 112160655638556)) (node (node (lf 1008911880453062800) (lf 828759099599880230) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 6376005711) (lf 111830139851395718072385586) (lf 1884262)) (node (node (lf 8707709976289488486564) (lf 8781695132953935151192) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6510288981) (lf 1153061708850118878) (lf 5903624713299868942348))) (node (node (node (lf 1450129) (lf 7969885233938512265236) (lf 1450129) (lf 1450129)) (lf 12684992669) (lf 123710025113761) (lf 3277151)) (node (node (lf 103914654638235) (lf 891800691847757856) (lf 103914654638235) (lf 103914654638235)) (lf 127007486189767) (lf 128108608659657) (lf 9371954881531346681884)) (node (node (lf 8338730055520019054755) (lf 101166881472560) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040845519) (lf 8523817079) (lf 116561923440716)) (node (lf 11879702699) (lf 123709622493385) (lf 3178765) (lf 828747003226963980))))) (node (node (node (node (node (lf 1204357) (lf 828750301761896460) (lf 1204357) (lf 1204357)) (lf 12819226795) (lf 136354476007636) (lf 3211535)) (node (node (lf 1204243) (lf 8191327227616722354196) (lf 1204243) (lf 1204243)) (lf 11732417495893935505438) (lf 1013431976446263456) (lf 3490145)) (node (node (lf 720662262378037388) (lf 8560181050895361425440) (lf 720662262378037388) (lf 720662262378037388)) (lf 126457663250626) (lf 136355080093896) (lf 116559775957036)) (node (node (lf 94569074278532) (lf 1044936280431722544) (lf 94569074278532) (lf 94569074278532)) (lf 12396576851988690042896) (lf 974951) (lf 126457528238156))) (node (node (node (lf 11074117765) (lf 909828289194442764) (lf 11074117765) (lf 11074117765)) (lf 105564995944592) (lf 120410617757850) (lf 3375401)) (node (node (lf 117108525670533) (lf 999900282413105174) (lf 117108525670533) (lf 117108525670533)) (lf 35738356162593) (lf 57731139018789) (lf 3408249)) (node (node (lf 10805829783) (lf 792723698934480932) (lf 10805829783) (lf 10805829783)) (lf 15638143177) (lf 7315497005) (lf 116560715481146)) (node (node (lf 1400875) (lf 122058139484228) (lf 1400875) (lf 1400875)) (lf 1728595) (lf 9445854497302812360920) (lf 1103463281961631756))) (node (node (node (lf 112710479093893) (lf 6051252713483388846100) (lf 112710479093893) (lf 112710479093893)) (lf 16577454231) (lf 8523604059) (lf 3506497)) (node (node (lf 50029859676187) (lf 7674566195271317061658) (lf 50029859676187) (lf 50029859676187)) (lf 7121298999747529801888) (lf 128108608643239) (lf 3408255)) (node (node (lf 106113677910173) (lf 1044925280483311652) (lf 106113677910173) (lf 106113677910173)) (lf 42336231399437) (lf 140203773452495) (lf 136353669906516)) (node (node (lf 97318390292645) (lf 8560262132181328658494) (lf 97318390292645) (lf 97318390292645)) (lf 1098997070630109332) (lf 140753864851644) (lf 1044925281758674980))) (node (node (node (lf 2214731789) (lf 6494019607249497178132) (lf 2214731789) (lf 2214731789)) (lf 102816351084699) (lf 53332690051105) (lf 3244369)) (node (node (lf 981886983952629915) (lf 8560036935707285307424) (lf 981886983952629915) (lf 981886983952629915)) (lf 46734412161093) (lf 66527500755045) (lf 1277980)) (node (node (lf 3422871587) (lf 909828290939273254) (lf 3422871587) (lf 3422871587)) (lf 7449731143) (lf 2023603) (lf 126456320278586)) (node (lf 1433647) (lf 794713) (lf 17249067201) (lf 828743704692031500)))) (node (node (node (node (lf 1597587) (lf 8560009903114404757516) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 104576584825608357357961290) (lf 3326223)) (node (node (lf 10403094675) (lf 8559982887014198624278) (lf 10403094675) (lf 10403094675)) (lf 140200686117051) (lf 1859683) (lf 3457381)) (node (node (lf 846764701413179532) (lf 7969930276531855818784) (lf 846764701413179532) (lf 846764701413179532)) (lf 57729259987013) (lf 16040878283) (lf 139649520484396)) (node (node (lf 1026915284114751620) (lf 7674737344151785357360) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 114912858317001) (lf 17114783975) (lf 123159530176596))) (node (node (node (lf 13422952580) (lf 1044912086343778316) (lf 13422952580) (lf 13422952580)) (lf 1466531) (lf 6241869853) (lf 3391789)) (node (node (lf 954848892909928580) (lf 936831191234412566) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115691421873) (lf 1099008067021611234) (lf 3539321)) (node (node (lf 12819095707) (lf 8191147092427720228900) (lf 12819095707) (lf 12819095707)) (lf 1486237360290619458) (lf 15906676941) (lf 139650460008506)) (node (node (lf 11611234467) (lf 1071965575314260038) (lf 11611234467) (lf 11611234467)) (lf 14698586323) (lf 9445854496202495295672) (lf 1103492969312894996))) (node (node (node (lf 918820095555379332) (lf 828750302298767380) (lf 918820095555379332) (lf 918820095555379332)) (lf 1107986675349635222) (lf 140202833862875) (lf 3195205)) (node (node (lf 10404368998033204142098) (lf 7969732114849716273178) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9445602264933327044768) (lf 128108608413863) (lf 94568469331996)) (node (node (lf 123708011454621) (lf 7969930278730879074340) (lf 123708011454621) (lf 123708011454621)) (lf 114362968260748) (lf 974947) (lf 139652607492186)) (node (node (lf 103915460059277) (lf 1044957166320730180) (lf 103915460059277) (lf 103915460059277)) (lf 6376071239) (lf 14093884496544902529086) (lf 1103509463866605616))) (node (node (node (lf 5436088337) (lf 101165002424340) (lf 5436088337) (lf 5436088337)) (lf 846779546229620890) (lf 53332287299617) (lf 3490133)) (node (node (lf 18143888236565) (lf 101165807730720) (lf 18143888236565) (lf 18143888236565)) (lf 97926090784102505085681668) (lf 7047274569) (lf 9371810766343270563868)) (node (node (lf 12013838499) (lf 1044936279760633894) (lf 12013838499) (lf 12013838499)) (lf 14966989007) (lf 1108019663920054450) (lf 126456722931776)) (node (lf 7449485359) (lf 66526963769429) (lf 1157564758855778496) (lf 7453151215494289850380)))) (node (node (node (node (lf 1409392645) (lf 7969732107153134878732) (lf 1409392645) (lf 1409392645)) (lf 35737416605713) (lf 104576584825607806998102042) (lf 3195163)) (node (node (lf 12013723795) (lf 6493992586751244533782) (lf 12013723795) (lf 12013723795)) (lf 12819325103) (lf 15369789635) (lf 3285391)) (node (node (lf 4228128799) (lf 8560289137286418513952) (lf 4228128799) (lf 4228128799)) (lf 57729796874309) (lf 130857723248842) (lf 9150503889449974857772)) (node (node (lf 15503515811) (lf 104465953226814) (lf 15503515811) (lf 15503515811)) (lf 114912724066449) (lf 13872496543863466164312) (lf 123159932829786))) (node (node (node (lf 1155085) (lf 5903633724897170210836) (lf 1155085) (lf 1155085)) (lf 12819308723) (lf 6241820749) (lf 3391803)) (node (node (lf 10604437650) (lf 8560199059796312801302) (lf 10604437650) (lf 10604437650)) (lf 141300197744817) (lf 1099008067021611172) (lf 3391869)) (node (node (lf 14966841503) (lf 891813892295540772) (lf 14966841503) (lf 14966841503)) (lf 14698520779) (lf 69826438291535) (lf 1638472)) (node (node (lf 837765199746654370) (lf 1071967774337515594) (lf 837765199746654370) (lf 837765199746654370)) (lf 14698569875) (lf 1007725) (lf 101165808132128))) (node (node (node (lf 1302673) (lf 7674566191972782178324) (lf 1302673) (lf 1302673)) (lf 16644571321) (lf 140202699612319) (lf 3227975)) (node (node (lf 120407194837147) (lf 6125057710773940551712) (lf 120407194837147) (lf 120407194837147)) (lf 5033730115) (lf 131407143297191) (lf 102265050841116)) (node (node (lf 1008911880453079196) (lf 8560262117887677497380) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1695823) (lf 811091) (lf 1867876)) (node (node (lf 103915460010125) (lf 8191327257303536304202) (lf 103915460010125) (lf 103915460010125)) (lf 12618104422856315781190) (lf 141304358887615) (lf 1044949470611832912))) (node (node (node (lf 11879456909) (lf 909808493555908628) (lf 11879456909) (lf 11879456909)) (lf 12685107357) (lf 123710025179345) (lf 3391835)) (node (node (lf 10478164982626875818004) (lf 972878685319921696) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 6912811079) (lf 8121032777) (lf 8265123215508996046876)) (node (node (lf 15235080355) (lf 828759099868315690) (lf 15235080355) (lf 15235080355)) (lf 16040714443) (lf 2040053) (lf 116561655005256)) (node (lf 4228243495) (lf 66526963769417) (lf 3449251) (lf 8559955859918876213260)))) (node (node (node (node (lf 1155205) (lf 8560054939110678544396) (lf 1155205) (lf 1155205)) (lf 106114751766673) (lf 120410684874907) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 828759098526138390) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17114325167) (lf 15504007331) (lf 3391859)) (node (node (lf 6375596059) (lf 7674593222366639472676) (lf 6375596059) (lf 6375596059)) (lf 15638012103) (lf 130857051963562) (lf 9150611975841031946284)) (node (node (lf 7046832167) (lf 108863999754308) (lf 7046832167) (lf 7046832167)) (lf 941365585509941392) (lf 141303956185305) (lf 139653010145376))) (node (node (node (lf 112709673787525) (lf 693635711039127572) (lf 112709673787525) (lf 112709673787525)) (lf 12416508055) (lf 6510338139) (lf 3309887)) (node (node (lf 5972959253) (lf 828750302701420570) (lf 5972959253) (lf 5972959253)) (lf 106115288670369) (lf 57731273252903) (lf 3506557)) (node (node (lf 53328528777233) (lf 1044936279626416164) (lf 53328528777233) (lf 53328528777233)) (lf 1679437) (lf 16040911055) (lf 1671244)) (node (node (lf 24741897609229) (lf 1044953873154637912) (lf 24741897609229) (lf 24741897609229)) (lf 102762974726248130400632900) (lf 2105581) (lf 792723702625468452))) (node (node (node (lf 1695903) (lf 6493992585651732906004) (lf 1695903) (lf 1695903)) (lf 11585104751532957909018) (lf 9371954918371161129118) (lf 3195211)) (node (node (lf 120409073901723) (lf 8191093047033168429088) (lf 120409073901723) (lf 120409073901723)) (lf 15235342531) (lf 9076843046387410583718) (lf 116558702215196)) (node (node (lf 1335331) (lf 7674638259462424887334) (lf 1335331) (lf 1335331)) (lf 7449747535) (lf 2007267) (lf 139653412798566)) (node (lf 8707655931444491223180) (lf 5973385289) (lf 1153061708850118846) (lf 6051198665889813790732))) (node (node (node (lf 1712273) (lf 8560181044298291658772) (lf 1712273) (lf 1712273)) (lf 864795044787617948) (lf 141302345490593) (lf 3318163)) (node (node (lf 86322065875085) (lf 936836688792551456) (lf 86322065875085) (lf 86322065875085)) (lf 113263121064130) (lf 136904835915977) (lf 125354795368476)) (node (node (lf 1351717) (lf 891813893100847152) (lf 1351717) (lf 1351717)) (lf 8781650092566125297862) (lf 8121147495) (lf 119860458373196)) (node (lf 11879702695) (lf 136904298930389) (lf 3195149) (lf 693631312992616460))))) (node (node (node (node (node (lf 1335429) (lf 720652910756888588) (lf 1335429) (lf 1335429)) (lf 16040452267) (lf 136354006204616) (lf 3244303)) (node (node (lf 1812111379) (lf 8560289130689348747284) (lf 1812111379) (lf 1812111379)) (lf 11732696719620923834398) (lf 1153045214564909216) (lf 3514795)) (node (node (lf 846764701413228692) (lf 7969903254934091546656) (lf 846764701413228692) (lf 846764701413228692)) (lf 1646665) (lf 16040960203) (lf 123156845821996)) (node (node (lf 125355869642914) (lf 891809487940780080) (lf 125355869642914) (lf 125355869642914)) (lf 12396644407632502292496) (lf 17114800375) (lf 139651667968076))) (node (node (node (lf 11074183301) (lf 936849886958714892) (lf 11074183301) (lf 11074183301)) (lf 1466419) (lf 6510321755) (lf 3408169)) (node (node (lf 85771907383428) (lf 1044936278686892054) (lf 85771907383428) (lf 85771907383428)) (lf 175926223028272) (lf 107598678076773038304280644) (lf 3424633)) (node (node (lf 12819112095) (lf 7305703376888051138596) (lf 12819112095) (lf 12819112095)) (lf 1663051) (lf 1941733) (lf 119859250413626)) (node (node (lf 1342097980676988962) (lf 909835988728627270) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 696403) (lf 9445854497302812360888) (lf 666609718919331852))) (node (node (node (lf 112711552835717) (lf 6125039689778361270292) (lf 112711552835717) (lf 112711552835717)) (lf 855785096216887446) (lf 8523603999) (lf 3522881)) (node (node (lf 50031738724379) (lf 8560009910810986151962) (lf 50031738724379) (lf 50031738724379)) (lf 9445602264933595545776) (lf 135805726957799) (lf 3441023)) (node (node (lf 123705863954589) (lf 7674737337554715590692) (lf 123705863954589) (lf 123705863954589)) (lf 59928820162629) (lf 140203773452463) (lf 139652204838996)) (node (node (lf 97318390292621) (lf 999907975236206660) (lf 97318390292621) (lf 97318390292621)) (lf 134154714497172) (lf 2089087) (lf 1103512761596231716))) (node (node (node (lf 3288473613) (lf 828759098391920660) (lf 3288473613) (lf 3288473613)) (lf 855787295844221098) (lf 53332690018385) (lf 3342673)) (node (node (lf 981886983818403986) (lf 828759099197227040) (lf 981886983818403986) (lf 981886983818403986)) (lf 55530505183301) (lf 57731273498697) (lf 136349911810076)) (node (node (lf 6644097059) (lf 936849888703545382) (lf 6644097059) (lf 6644097059)) (lf 7449862223) (lf 1859795) (lf 123158187999296)) (node (lf 3288719403) (lf 8120901705) (lf 17249018081) (lf 7010429357724455305228)))) (node (node (node (node (lf 1597603) (lf 6125057699778824273932) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 104576584825608357357961242) (lf 3424537)) (node (node (lf 12013707411) (lf 7010483406417541988374) (lf 12013707411) (lf 12013707411)) (lf 17114341567) (lf 6913040483) (lf 3506533)) (node (node (lf 1302559) (lf 8191291205416773091360) (lf 1302559) (lf 1302559)) (lf 48933703852103) (lf 16040878251) (lf 8265006130714777223212)) (node (node (lf 125355869642884) (lf 7969885249331675054128) (lf 125355869642884) (lf 125355869642884)) (lf 123709085573325) (lf 2089207) (lf 9150593983432754987092))) (node (node (node (lf 13422952580) (lf 7674737324360576057356) (lf 13422952580) (lf 13422952580)) (lf 1466515) (lf 6510321749) (lf 3440941)) (node (node (lf 116558702747780) (lf 1044917583901917206) (lf 116558702747780) (lf 116558702747780)) (lf 106115691421857) (lf 9003074085041039229092) (lf 3187075)) (node (node (lf 14966579355) (lf 8560081973902582349860) (lf 14966579355) (lf 14966579355)) (lf 120410416455883) (lf 15906676909) (lf 125357211287616)) (node (node (lf 12550774955) (lf 936859785516154954) (lf 12550774955) (lf 12550774955)) (lf 14295916739) (lf 1040507) (lf 1103496267847827476))) (node (node (node (lf 918828892453707908) (lf 7010483405318030360596) (lf 918828892453707908) (lf 918828892453707908)) (lf 1107989974287171734) (lf 140202833862863) (lf 3227973)) (node (node (lf 10404369013426501148690) (lf 828753601236353050) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9445602263833815416992) (lf 131407143526567) (lf 7084324429206577840156)) (node (node (lf 123708011454609) (lf 8191291207615796346916) (lf 123708011454609) (lf 123708011454609)) (lf 1062963875027697804) (lf 974931) (lf 125359358771296)) (node (node (lf 103915728511141) (lf 8191291226307494019142) (lf 103915728511141) (lf 103915728511141)) (lf 5973270551) (lf 14093884496544902398014) (lf 122058139672670))) (node (node (node (lf 5436219409) (lf 891813891221798932) (lf 5436219409) (lf 5436219409)) (lf 855786745484361882) (lf 12986944728738600517712) (lf 3359063)) (node (node (lf 18143888236557) (lf 891813892027105312) (lf 18143888236557) (lf 18143888236557)) (lf 97926681079912863791333380) (lf 66527500738633) (lf 112160655638556)) (node (node (lf 15235063971) (lf 1071957877524906022) (lf 15235063971) (lf 15235063971)) (lf 16040730831) (lf 991349) (lf 139650862661696)) (node (lf 3154468903) (lf 6510288981) (lf 3187075) (lf 7674512144379207122956)))) (node (node (node (node (lf 2483134469) (lf 8560027917512914272268) (lf 2483134469) (lf 2483134469)) (lf 4362477585) (lf 122610245066955) (lf 3244315)) (node (node (lf 14161207443) (lf 828752501456273430) (lf 14161207443) (lf 14161207443)) (lf 12819325087) (lf 15369789603) (lf 3309935)) (node (node (lf 6375612447) (lf 828753601907441700) (lf 6375612447) (lf 6375612447)) (lf 128107132035271) (lf 130857723248810) (lf 8412724198492798189612)) (node (node (lf 126455515504802) (lf 891817192172601406) (lf 126455515504802) (lf 126455515504802)) (lf 123709085556881) (lf 1693419988264583272) (lf 139652607492186))) (node (node (node (lf 42334217805837) (lf 8559964871516177481748) (lf 42334217805837) (lf 42334217805837)) (lf 12416606375) (lf 6241820701) (lf 3506491)) (node (node (lf 2214780949) (lf 8560226081394077073430) (lf 2214780949) (lf 2214780949)) (lf 106115557171377) (lf 1892455) (lf 3416479)) (node (node (lf 1318945) (lf 936849888569327652) (lf 1318945) (lf 1318945)) (lf 14698537163) (lf 1648378493358686254) (lf 116561923440716)) (node (node (lf 1417261) (lf 972891881070067792) (lf 1417261) (lf 1417261)) (lf 981901281160872082) (lf 893021) (lf 936836691275677728))) (node (node (node (lf 1433745) (lf 7969714097152671875092) (lf 1433745) (lf 1433745)) (lf 1531963) (lf 1144037465621479630) (lf 3293511)) (node (node (lf 102814874558611) (lf 6493992592248802672672) (lf 102814874558611) (lf 102814874558611)) (lf 5033746499) (lf 9076870068535266394310) (lf 105563585773596)) (node (node (lf 8265006124671624773776) (lf 8560289139485441769508) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 5436465227) (lf 811059) (lf 136354743648356)) (node (node (lf 130303739076749) (lf 8560289163674697580624) (lf 130303739076749) (lf 130303739076749)) (lf 12618104422856315781142) (lf 140204310388959) (lf 5534689831825006821388))) (node (node (node (lf 14026940557) (lf 936830091722784788) (lf 14026940557) (lf 14026940557)) (lf 12953559213) (lf 123710025179297) (lf 3440987)) (node (node (lf 88521223397525) (lf 999900283084193824) (lf 88521223397525) (lf 88521223397525)) (lf 12027736546106405347394) (lf 13282196222757368004680) (lf 119857237147676)) (node (node (lf 12013887651) (lf 8560081977201117233194) (lf 12013887651) (lf 12013887651)) (lf 14966972615) (lf 2007269) (lf 123158724870216)) (node (lf 7449468967) (lf 6510288969) (lf 3514795) (lf 8781316788803793485836)))) (node (node (node (node (lf 1220741) (lf 828759097855049740) (lf 1220741) (lf 1220741)) (lf 105564995961004) (lf 122060489244874) (lf 3211559)) (node (node (lf 1220629) (lf 101165136642070) (lf 1220629) (lf 1220629)) (lf 17114325151) (lf 1859779) (lf 3424627)) (node (node (lf 4228112407) (lf 828755800930730020) (lf 4228112407) (lf 4228112407)) (lf 128107668971721) (lf 1941613) (lf 126455380754476)) (node (node (lf 7046832165) (lf 111063023042628) (lf 7046832165) (lf 7046832165)) (lf 1008921229322190992) (lf 141303956185273) (lf 126459138850916))) (node (node (node (lf 95118293082253) (lf 7305604288900155785236) (lf 95118293082253) (lf 95118293082253)) (lf 16577405095) (lf 53332690034767) (lf 3350935)) (node (node (lf 1261056276323024916) (lf 7010483408616565243930) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 141300197695665) (lf 56631493189671) (lf 3539325)) (node (node (lf 53330676293661) (lf 891802890871013412) (lf 53330676293661) (lf 53330676293661)) (lf 44535388921925) (lf 16040911023) (lf 136353133035596)) (node (node (lf 26941055082509) (lf 1071975470918910040) (lf 26941055082509) (lf 26941055082509)) (lf 102762974726248130400632852) (lf 2105533) (lf 1103486373316771876))) (node (node (node (lf 1695919) (lf 828752501322055700) (lf 1695919) (lf 1695919)) (lf 11585104751532957843482) (lf 1144037465621381278) (lf 3342667)) (node (node (lf 120409073868947) (lf 8560027928508030550048) (lf 120409073868947) (lf 120409073868947)) (lf 14161633475) (lf 9076870068535266164902) (lf 123155772080156)) (node (node (lf 2617548835) (lf 855785095410728998) (lf 2617548835) (lf 2617548835)) (lf 5302214727) (lf 2007251) (lf 2031736)) (node (lf 8707709976289488486540) (lf 8120901717) (lf 1153061708849987774) (lf 6124985642184786214924))) (node (node (node (lf 11879587985) (lf 7674755343157132083220) (lf 11879587985) (lf 11879587985)) (lf 1564735) (lf 141302345441441) (lf 3375457)) (node (node (lf 103914386186389) (lf 1044923081460056096) (lf 103914386186389) (lf 103914386186389)) (lf 1035941177416278210) (lf 136904835899593) (lf 126454307012636)) (node (node (lf 6778363941) (lf 909828291610361904) (lf 6778363941) (lf 6778363941)) (lf 1712209) (lf 991351) (lf 123158993305676)) (node (lf 12819243183) (lf 136903762026697) (lf 3244301) (lf 7305604284502109274124))))) (node (node (node (node (node (lf 1597573) (lf 7305631306099873546252) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 1794139) (lf 3260687)) (node (node (lf 1812127763) (lf 5903651740395191353366) (lf 1812127763) (lf 1812127763)) (lf 11732696719070832476190) (lf 1153045214564843680) (lf 3391845)) (node (node (lf 846764701413228684) (lf 8191264183819008819232) (lf 846764701413228684) (lf 846764701413228684)) (lf 44535120453701) (lf 16040960171) (lf 1409068)) (node (node (lf 1026915284114751620) (lf 936845484885573680) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 12396644407632502259728) (lf 16712130791) (lf 8265123246295321624660))) (node (node (node (lf 13490069637) (lf 891789696731480076) (lf 13490069637) (lf 13490069637)) (lf 3959840803) (lf 6241869909) (lf 3195179)) (node (node (lf 116558702747794) (lf 1071957876451164182) (lf 116558702747794) (lf 116558702747794)) (lf 175926223028256) (lf 107598678076773038304280612) (lf 3449251)) (node (node (lf 14966595743) (lf 7674638258362913259556) (lf 14966595743) (lf 14966595743)) (lf 12175256455500821782594) (lf 1941709) (lf 123157785346106)) (node (node (lf 1342104577880973346) (lf 972886383511928902) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 6107603027) (lf 9445854497302812229816) (lf 1103472078591655956))) (node (node (node (lf 112711552966797) (lf 6272613642368306118676) (lf 112711552966797) (lf 112711552966797)) (lf 1107989974287270054) (lf 105785658228184424664121374) (lf 3547567)) (node (node (lf 50031738740763) (lf 6125057707475405668378) (lf 50031738740763) (lf 50031738740763)) (lf 9445602264933595545760) (lf 131407277777095) (lf 3506559)) (node (node (lf 106113677893777) (lf 7969885242734605287460) (lf 106113677893777) (lf 106113677893777)) (lf 44535388872717) (lf 1144045712428351662) (lf 1785946)) (node (node (lf 103915460059301) (lf 972891874627551300) (lf 103915460059301) (lf 103915460059301)) (lf 134154915848340) (lf 69826438225983) (lf 1103509463195516966))) (node (node (node (lf 5435957261) (lf 7969786154746709934100) (lf 5435957261) (lf 5435957261)) (lf 855787295844221082) (lf 53332690018337) (lf 3391829)) (node (node (lf 981886983952621714) (lf 7969786161343779700768) (lf 981886983952621714) (lf 981886983952621714)) (lf 55531042054213) (lf 7047274597) (lf 139648446742556)) (node (node (lf 11208532131) (lf 972878685722574886) (lf 11208532131) (lf 11208532131)) (lf 14027448523) (lf 1859763) (lf 9371954901322555981888)) (node (lf 3288719399) (lf 991321) (lf 17249018049) (lf 666609715228344332)))) (node (node (node (node (lf 106663500726404) (lf 6493992581253686394892) (lf 106663500726404) (lf 106663500726404)) (lf 4362477615) (lf 104576584825608357357895706) (lf 3490073)) (node (node (lf 14161191059) (lf 7674566193072293806102) (lf 14161191059) (lf 14161191059)) (lf 140200686117039) (lf 15504023779) (lf 3309929)) (node (node (lf 2214846491) (lf 8560226086891635212320) (lf 2214846491) (lf 2214846491)) (lf 57729796874311) (lf 16040681643) (lf 8412580083304722071596)) (node (node (lf 1324114368627269666) (lf 8560181059691454447664) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 123709085573321) (lf 2023655) (lf 136353669906516))) (node (node (node (lf 1638532) (lf 8560181039900245147660) (lf 1638532) (lf 1638532)) (lf 12550824099) (lf 6510321741) (lf 3457325)) (node (node (lf 1237015) (lf 7674737329858134196246) (lf 1237015) (lf 1237015)) (lf 106115691389105) (lf 1099005867797004452) (lf 3219847)) (node (node (lf 12819095703) (lf 8781442902787499622436) (lf 12819095703) (lf 12819095703)) (lf 13893214411) (lf 15906480301) (lf 1572928)) (node (node (lf 12550791339) (lf 972888582535184458) (lf 12550791339) (lf 12550791339)) (lf 14295916691) (lf 1007707) (lf 1103503964429336596))) (node (node (node (lf 647185) (lf 720657308803399700) (lf 647185) (lf 647185)) (lf 1107989973884518550) (lf 140202833862815) (lf 3162439)) (node (node (lf 87421711769747) (lf 936849887898239002) (lf 87421711769747) (lf 87421711769747)) (lf 1597507) (lf 127008828350631) (lf 7527046286976412385308)) (node (node (lf 864779649745649808) (lf 8560226089090658467876) (lf 864779649745649808) (lf 864779649745649808)) (lf 129756131049612) (lf 974899) (lf 1835104)) (node (node (lf 130304007577765) (lf 8560289158177139441734) (lf 130304007577765) (lf 130304007577765)) (lf 6375923735) (lf 14093884496544365527102) (lf 972891876573773904))) (node (node (node (lf 1187981) (lf 936849887495585812) (lf 1187981) (lf 1187981)) (lf 12953559227) (lf 12986944728738600517664) (lf 3490135)) (node (node (lf 15944730714125) (lf 909828290536620064) (lf 15944730714125) (lf 15944730714125)) (lf 97926681115943860034904068) (lf 8121032805) (lf 8043735265026314502172)) (node (node (lf 11476983971) (lf 1044926379994939430) (lf 11476983971) (lf 11476983971)) (lf 13893198023) (lf 958565) (lf 8412634141893413404744)) (node (lf 4228243499) (lf 66526426865737) (lf 3318163) (lf 7969660049559096819724)))) (node (node (node (node (lf 4630618117) (lf 828753600296828940) (lf 4630618117) (lf 4630618117)) (lf 11215908654132681342992) (lf 122610245066907) (lf 3277083)) (node (node (lf 12013756563) (lf 8560027923010472411158) (lf 12013756563) (lf 12013756563)) (lf 17114325179) (lf 1892579) (lf 3482023)) (node (node (lf 2080595991) (lf 747687702660694052) (lf 2080595991) (lf 2080595991)) (lf 14027399367) (lf 130857723052202) (lf 123156845821996)) (node (node (lf 3288653861) (lf 972881985465417790) (lf 3288653861) (lf 3288653861)) (lf 123709085524113) (lf 1693419988264583256) (lf 126458870415456))) (node (node (node (lf 9887797112474236461060) (lf 5903651739295679725588) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12819308711) (lf 6241755165) (lf 3522875)) (node (node (lf 5972877333) (lf 8560289131788860375062) (lf 5972877333) (lf 5972877333)) (lf 106115557171361) (lf 61029942616135) (lf 3441021)) (node (node (lf 4362346525) (lf 972878685588357156) (lf 4362346525) (lf 4362346525)) (lf 14698504387) (lf 13503584176538181550126) (lf 123158993305676)) (node (node (lf 26941055131685) (lf 999913478834339920) (lf 26941055131685) (lf 26941055131685)) (lf 51133264076869) (lf 1711434936395595868) (lf 936836691678330912))) (node (node (node (lf 1695889) (lf 8560009907512451268628) (lf 1695889) (lf 1695889)) (lf 34638576050203) (lf 1008928926708908190) (lf 3342663)) (node (node (lf 120407060603027) (lf 828752502127362080) (lf 120407060603027) (lf 120407060603027)) (lf 13624729795) (lf 9076870068535266394278) (lf 109961632350236)) (node (node (lf 1008911880453079184) (lf 828755801064947750) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 5436465223) (lf 679987) (lf 139653278580836)) (node (node (lf 6936768500368374268044) (lf 8560289168072744091736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1777753) (lf 140203773386943) (lf 5682263784414951669772))) (node (node (node (lf 1319057) (lf 1044916484390289428) (lf 1319057) (lf 1319057)) (lf 12953559197) (lf 141302345490641) (lf 3490139)) (node (node (lf 88521223397517) (lf 1044936279357980704) (lf 88521223397517) (lf 88521223397517)) (lf 113812943986883) (lf 136904835916005) (lf 123155772080156)) (node (node (lf 15235113123) (lf 999900283755282474) (lf 15235113123) (lf 15235113123)) (lf 16040714439) (lf 2007253) (lf 139651399532616)) (node (lf 7449600047) (lf 8120967257) (lf 3383707) (lf 8559964867118130970636)))) (node (node (node (node (lf 1351813) (lf 8560081960708442816524) (lf 1351813) (lf 1351813)) (lf 97318457409680) (lf 122060489244826) (lf 3227943)) (node (node (lf 5704491029) (lf 891813891356016662) (lf 5704491029) (lf 5704491029)) (lf 9371810785588751483038) (lf 1859747) (lf 3252619)) (node (node (lf 6375596055) (lf 8560054952304818077732) (lf 6375596055) (lf 6375596055)) (lf 14564335817) (lf 7315693645) (lf 139649520484396)) (node (node (lf 162734700544036) (lf 114361557975108) (lf 162734700544036) (lf 162734700544036)) (lf 1008921229322158224) (lf 141303956054201) (lf 139653412798566))) (node (node (node (lf 112710479126669) (lf 7674539170375017906196) (lf 112710479126669) (lf 112710479126669)) (lf 16577405079) (lf 69825498701915) (lf 3408193)) (node (node (lf 153937533730836) (lf 720660607338283034) (lf 153937533730836) (lf 153937533730836)) (lf 141300197695649) (lf 61029808136231) (lf 3359103)) (node (node (lf 6510092321) (lf 936838887815807012) (lf 6510092321) (lf 6510092321)) (lf 59928820162635) (lf 17114718415) (lf 125358553464916)) (node (node (lf 11068532857727317475340) (lf 1044957171689521246) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 119311307530389) (lf 2007277) (lf 1103503965503078436))) (node (node (node (lf 113261375897744) (lf 8560027921910960783380) (lf 113261375897744) (lf 113261375897744)) (lf 105015911276699) (lf 1144036915530023070) (lf 3178833)) (node (node (lf 837756402579759250) (lf 6494001599448057430048) (lf 837756402579759250) (lf 837756402579759250)) (lf 15235375299) (lf 9076870067985174806694) (lf 125354795368476)) (node (node (lf 2885984291) (lf 101166210383910) (lf 2885984291) (lf 2885984291)) (lf 7449731147) (lf 2023651) (lf 2080894)) (node (lf 8707709974640019669132) (lf 729173) (lf 17249067257) (lf 6272559594774731063308))) (node (node (node (lf 14027071633) (lf 8560199058696801173524) (lf 14027071633) (lf 14027071633)) (lf 35738356244527) (lf 141302345375905) (lf 3408225)) (node (node (lf 103914654638229) (lf 7674737335355692335136) (lf 103914654638229) (lf 103914654638229)) (lf 126457260597442) (lf 136355080093924) (lf 105564659515436)) (node (node (lf 125905692565667) (lf 972878686393663536) (lf 125905692565667) (lf 125905692565667)) (lf 53331750395977) (lf 8523800679) (lf 9371954907919625748556)) (node (lf 16040468655) (lf 136904298930377) (lf 3326221) (lf 7674539165976971395084))))))
set_option maxRecDepth 524288 in
private def p19226 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136a563c37505f52a762eb8a0695330d1c01b4a0b80f6282a528c36905f50756038814e83a707540e985c2940f082c2a349e9803e00a2360c4bb03b70b4417a41d783b617040eb45d38416174c14f46bd8cbe0e0235dc5270b85062e004818a8d6b14a40ee46b38b6e191415346af8bbe281a356c6b90d0611b2353c08914e602ca34ec089016509362d08502848b09142b1824c8bef16b42fb469786b22a6234ac5ad13d1063603c818c8d2716b452844138b5e104a207c5af081d102e2d7840a877b15c41de45958ada16522e4c5ad0b9109662d88258882316bc208440d8b5e103212ec5b104b9096e2d8825a8b3315b42cc43bb8ae20eea2e5c5ad0b95173e2d685ce895315bc25444a58ade1292253c56f094d1a2e353869c8c1b1a9c30646898d4e1a22342c6b50d6518ae35a862a8c371ad430d46598d5a2a72323c6ad0cb1191632386448c6f191c31b46838d0a1a0a337c6850cdd19ae342866a8ccb1a5c34545598d82156231ec63d0cc919ee33d86948d1f19ec34746798d2619e2325c6af0c9516de35e85b68d731aec2db46b38d6616da35bc6b90b6d1a6635b85b68ab31a642ac4ac584ae04640f78282951316bc54445cd8b5a1732524c587149128a62b98a288b5715cc2d54a0f8ae6283a4fbc07b13ed12b62ba84ac8b4715cc2d144ab8aea12aa259c575096512be2ba84ae896315d425843c78aee0f1a1e1c57707850f162bb83c48b4b15cc2d245a98ae616a22d3c5730b4d285e16b8a169407007c5014a6380f6298a561c5e10b852b0629585c2957f12740074abd8bd6170a30bc47502a5069e0668617034d197623a863b824e1172314ca1b08b9185e3148616859719ec31d42c3859616f416146118c7a19722fcc5f90d5a184255dc1df00e6088255cc05300ae117a313c627034d2ade00f8a24956b007c0164ab3860a0e1a52dc01b14b52ac600f8158955f0c6c0164aad81020dac02f4601800a00a22f6c1ff0441014602885ed0c01180e028865b0c052aae16a832a95530204553465b8d5e196a553c1f900bd2a960398aa383f6017a550c05700ba087a54fc0570441182e305805093ff014c02c821e8c7311a44ff460780a2181c349863905052a763008050850f095c143469b8d6a1a6c2ac4a9b84fa093a54cc469070d2a5e059812f048d1a7e09880b28c9b1a7c3264a9582d20772549c1230165195e31e865694cf299c0284a91804607240b48182951f180c0284a8d8576094a4ffc051070e27fc3004a8b94f20aa2544c425075210ec2064a8380b22a0a537c56d14dd2a1e10882a8950b0a0415246338d6a18ca314c6930c512a0e0298220950300740ac4a7f803a289253ec07d044129ee332863d0bfd29e635286408be317c43324a778b2a29d62db86a30d6a1aca539c0530c61165e2b683a707e2109c2cb45f58bea19aa538c3a108dd29be2bc85948ce71ad433946a58d4e1a92304c60900a129b633786850d8d199e35a86668b9b160422085cc8d7f1b0435f8a4094cb0db402f4a5f80de2992313c05114be189a511c01f144529ae0b084bf031d187e34f861e8bf71abc2fd45f78bee1732534c6af0c4d299e30086ad0bf1299600d80488be301442f8860a8c0b181402846538d3e194a531c01f141518c600e80288bdf0d9c02f421780a2182410b85ef0c61298634986168c271abc309464f8d5a193a52fc6af0c052976158829e94b701bc01446218bde18820c6c01b005106160c280050319296604880e694af00840244a55840e294e0b3819494a315e42e589e70b25293e003800d030517de35f85f70d631ac42db4a4d80f2087a4f4c57913d1292e02d829e878315dc1e0417182e205cc2b54a498ae60ff427d85a28b2f0ef433585970beb17d43544a478aee170a522c431027211ba521c03f06a129062bc8a388be71a942f98641054917b62f6865f0705160e2c182f307a528fe099829f147b017422e4a3b8b1215cc2f382510b4d190e32182a682db05b40074a398b5a173251bc56d0b2d1a7634e85588cd31a9c33446778b0a176a307c5f50c1d18d633b86850c6919c636086708cdb1b043364a358ab627c2519c203036528c62958348945f149c1998348945b164c340c46d07431a94353868087330e6402b83a0945715d41e04a298bbe1692513c57107b60e941dd416b82d605a413541c782d2071c0d94a2580f200a2511c323005d27ee16b89fa8b5717942d54a2184e209aa50fc5e3143b09d42e14a1b80ae016c0a8402b80ee00aa50cc5b70d121a9c35b416d82d605b42b54a1786de0bea50ac37900bd284e04783b49423049c22b4a0f8b0e16a2506c077024605420acc0770051054e0ac805302a5282e190802c941315cc2d54a078ae616142d34a0586d60e7a501c0790059280603e82bb044127fe356865e93fb07fc2a349fb86de0ce223fc47f0b8511de23b85c288b317a42e1445588b2016c22a49f786d227da4fcc369062e0bf24fbc317073d27d613c85c293e715744f8c2770b8527be0b781b293db15b42ca84a70d461a1e35a86868c5f16dc31786970d7127ae2b48561025204ac124438f871e0e5c02f49e98b2a172c4f3c6a113cb1b0435f49e38ada15f41f3859693c3026407049df87c20f743c544f38ada13cc1f9859893bb0eb41d7800e93b710942d7843b0752102a2c9c56d0b25) (ReplayFast.packedGroup 6 0x138c5d64bbf80ee00c24e9c36b13a50a1e0f7828695e30d8c57840398a52300200ac0150071071e2e081c68237046c5df4a9980ce2a6234bc06b0d2d30961ae8aaa94d707c453546958ada1a52193c355064d300e0968c0280c704b433740138026018a500c1ff140117e604885f8968b10b45a24aaf80f22aba5a3c5e3168d2ca62928b28882f04b420b48078bbe201a57ac12d15e919de2ef867693df08044f74c2381b21082610c0d9183f107c2b4826a983b0de44f1c20500bd17d62fa89e29837052c2434c1981b22f2260bc229048d30561fd85a6982716042e44b47851a2f0a312c4e702fa14845a3419f89ce05f4290819f168e1a1c3124c118012000c0c44c0f8ace136a5b2cb650a292ef60b08bbc981b17842ee40ab804a02aa605c58f091e1352604c0790441105e04c8416942b01bc50a4bc98756107a056c12d01590c9e169833d064d131e2638bc8980f08740fc81de980b01dc5e74c0386e2106422d449d8a4e127419885128dbf1b2c0be86de980306b40ec4b1b83f60652175c35705a20c441a3801700ce0f7c1f182eb16360e023c6c3df07c60f9c3c64bff80f22f3a5fec031005e015c5fdc00705f52fe628f84a4975b15ec2468bad0b292fde21383a707752fd62e489e7146d17ce2f9859896c32d842384b1f88e62b9a337c41901c102162be83d30cde2c7a031c0f100c600da00cc01901092fce2558bf18aca0f1201cc1bd00712fbe24784aa856b0af415a43858be20e125f6c27301c12fae2be8a3691831afc53748078b0a168a3fec42716fd1566310818e82c705940b1855889bb196c30e44d989ba157c26c45578aae230407788068aaf03c407587fc8a9f155c2a783d297d315e42e44be78666144a5f2c52f008e0d425f1c28114812f862b08569049d2f7e139829e97bb0b541934bdb8cce19fc216846e945316145144b8f8a422e3a5cac58904a22e525ecc52d0b852f5e1d283ba97ab055c13b815097a726a425f89c096932d2433e4bd1854a1b2632286c8969b09e45a64bcf864600c25e6c50f0a2213525e5c229177709c413345f9825202ca042c067023603bc2048a990bf2021200dc01b17752f261bb82fc978f016c02b8156978b14ec24b84d4810b021407780ca978716342ed4417882e039a5e0c2730b852efe20480cc85bf0b7c2b54bbd83da063a5ddc06f00592ee609f81498292166207ec0fd01592ede0a68395090d2ed62938a46976700fc1ca8350976302cc1274b4f84de2d3a5d7c6df013e1cfa5d6c6a30d0e12925d5c26f0b852ea62c585d8974f15ec2c94ba18a3e2e8250ec5e914392e9600e802e9747162428085a28d6f163414686b697430b9427684a4973f04945af4b9d8af2164a334c42d0cd1071e2488acb038e144a5cdc333069d2e462478b909733109421f840a972f09e4297804703b92e562f385a4972710d404f8b7c972313e42554819837a20625c7c17d09512e365b0846e97170e442444b898a4e0d3a5c3c66b07752e162198b04970714c42e54839909620e407687e297030fe41e04b7f874e0ef25bec3a507be0ef25bdc3ab08451ade2f185dc898313042b546658d6e199425247ff81e203ac3ff4b79840205bc0ca4b7783f6294a0bac17502ee15aa4e9c45d120f014c1ce4905920e274c2348904920f1194235890696eb049402f4b7380fa2dc6093805e96df0ddc1804b6d83f2087a5b5c1f903862da60b481b28d7f1afc3504b6786820cf43f34b658a36149c19c4b63804a02a25b0c6830d712d7e101805e96bb149c28a4b5b812e039a5acc5e10bb12d5e24c8b558b1e15aa5a9c363096e0bd25a8c05d00ae0654002802c84470984519421d8446015410e4b4f851208a41324b4d808e042a5a5c75d09df13bc3a94b4993ca17225a3c48d094d2d161d283d9077919a61d28668968711042e68b4188de1b1e34186c68cd30f642e683bd0cd21b12056c08b01bd029e0568003014d2cfe1d583c0838f08140e34b3d86f2151a59dc43f1673109423743c387560f0a2a9c6670d0e12942a983ba966f0eac1e24b3585020972599c0d902112cc62bc849106661074289853108721722597c56509552cb60d68a20965710e420f4b298922144a593c14b058d2c9613e826696470ccc20e4b2181b2107a58fc6a9146d2c762bc8a369637192c3304b198aea2b0258bc0a30789124e24a8493001d2c561f583bd013a042c1a8813506fa11c2589c3ab08392c462b0841c961f09c42e14aff884e2bfa0a4ca79054d05160a4814500bd2c361ee8b04961706b428a4b0994ea164a583c1ad04c92c1653a8a3696072a2433a8b018d4a28da57fc3a708212bf6001818295f717041a44af9892e144a303c1e90546181a57bc52f069d2bd620b89e095e7015c24b8a0695e312dc29a4aef83fa087a576c067002e0d1c01c4acb8a4a2b2a575c0df01c6026420e4ae9863e00c255fc49f157d2b9e203845695cb0b6c16c856a8c4f07bc12b862685730b0415c85c282b30564091800301652b8e040822095c30d6432c4adf8012029215ac2b50b852b76293851895b7000c0144ad7892212aa53ec29f04e62b5a158c2b103fa29f256cc2570232032256bc22904d52b560fe813315592b4e0998a1495a3151c24b8518953b0de454e4acf86ea0c0a50ac20b14292b361ba83009597124428c4ac9892e)) (q (ReplayFast.packedGroup 6 0x42a680c42f177133fe1d583af01cd30d602a8c3499fb04840734cfb801e035464d46ad88821ab267bc0c119ed264e1d683c492e704944c98156923b16f4085481992e6206448e4c49989206ca67cc13304cd33de0d18b3499eb0a0412d4471885a11c2678c0d719e133ce0fc81ff0a292a6600b8a9897eb04ac0734afd80122bf25f7c2dd06712a5e54b824a87d312441f44b85840e065255ec281054d279e19b8b28932f265c4dc85c7137927662c788f30ad5275e12589c3812a15aa4c9c05500a60a7a479c22b11e50fa61f4851492ef27644e185c713ad23ce116800e91a308240ca47918af2279a3bbc57917e90dfe217837f08e1160e1d484430b051dd621c87ae8ec315a412345ed932e25fc15188f284b30a0412c459b82620912047c0d308450236046808f0ad5116e092829e87d314a424884ab0a5217b4679852904f215d41f48bef15790fa624885290a320dcc2a3818102fe33cc24885290a320dcc298805500b207fc104820b07d20cdc00780d70766117420f43e98a522e5c1ce84910a3229f419c845b00160b7407384910a5214645cb89fb04f2138453e8575170a13f42e1859b0b3a0f041f48761088226644d489b712d223444bb898106ae01b4313c1610c4d1d863ba87650efa1e2c3b082e30502264a1f4c79b0eee1e443c2837f07d133ce2488529095629f429884e10a5209e46238b8499e30ecc20f4c1f80aa00a25c2c75d0e521d7c39782810d2917b613c81df03b200f42f64b578ada0f745c24a7d84f2124429481ad0a2a33bc5ab80d9183e09a410585d7026629f2641c73b138f0dfc39943e985c60fa44e34b578aea124429481ad0a2a14641b98c8306720b745ab4c8399de124429481ad0a32145413c80470f622e5c19881df03fe05fc110807d001e035408347af8f5e2fa25abc1ad04f208a46418b57140e0992677c1ad169d33b62948a1c87cb0f9439943db87b61cca675c0d908451c4e0be87129537160454d40f7874e109c060840d15fe10e4192848301ee0d2a674c62b037d19c633886b08b971b242e54ce78b0e17941ff8ce589f6168a5c5c5e507fe2e2a14cc273053203441334ce385ca13c45c74ce1864a104266fc395071a017a5dcc56d177133762b283ad09b52a6e33689e50752110c1ea8a39015e2a6a66dc0d904cd1e1e221878694db29b41ea47878d461a8433989e50f0e103266cc0c1160530c62bc8c3099af10b43a04b0387c22c0a66ac0d918c1334e53d8380995f03046574cd1991e017a667c2e905ce1dc2666c66716f91dfe221877e998b177c6148cc508ad332e021810a96832d0451c418b804a062a5a4cb4908dd332603b810a998f081433b4cc58bbe19dc1bc8c2896f70dc422b466b81b22dea254c2e917ee19ac2544cc3820a041c01080a8998313f440349e7946e279c2e54b038afa2c0a301c603065130062b68c0098d704fc63585b6997f0c941a446718ce21032654c005195132f621c8cbb84fa313265cc23704c932de2478cb58a5612aa659c009001a0ed2658c05708b932be04e8104995b123c2574b0d8afa2c32340c681146d2d562ba848f16a932ae2958c78854b0844152432d88ba0dac1968348995300240544ca799320992652c0b304892cbe1e085bb165d328e1fb874e994309cc64a8267024a041264fc4e90eb132762b68a749937099c64cc22f0462003a64bc0d904e6321264ac105021201c40ab4c9384ca14342b54c9189ee16a2647c1470591323613e8bd197a2172a5d8c28904522ec2645c44317d1136e26d84d706ee0bea644c52b1721321e0608410990b08a414b8266990708a414b826499031a1431f82a897b70f645ed4c7f8a5612c263ec441148931a62ef8c6881e710c40794c7b8752102a24dc58f093615aa63cc04306a12c162b68b0498ef0dfc2364b098ada2c2263ac56704c931ce5388a3698a708a414982648e6f314c39b84370db9314e21784310db12c961d58a41804a0f123c3ca4101822c92378c573045216242b546ef8dde109421586f08ddf1e1c21886ee84db08a41364b878a421a12346cb870d191a2621a86888de7314c2c94689884e10b437946418d121902638c2e90aa531be0cb87dc98db11042e44c6b8c8a2a1a306c6410c1a02fa633c27301b2319a634c5850bb10136011804c984309cc61042df85ba0b7a633c41f18cb15742e14c6386e6017a630c26f04520a24133462f8c5e06fa62fc02300951ace09e86b298bb0ecc06e841e98b70a5c62cc58d0bb92f6e2208bdb1689315e1148b5698ab11045c644a79432129a629c6a30ce6276a628c9dd078113b62768732989f1b1c2364b618b5a2d82626c5df18512ee62be8bb88407080c095829e9897002c00380a8989300240734c478ae617942e14a8b951628da58ac6a30d52199c3418b148cd719ac3464c458b16137a3d7c7af0d89310e03f839e985f16b46174bef89ee2fba620c58709a930fe27688c0987b19c433e4597813e165a61dc007031130e609082c8986f086c0f04c3580b2055a619c3a10b3130c635f8a36944f0b9c51347b1830212c23d7c6a514dd1ea63d787a90b8e1ec2617c6850d4629ba616c1f9044130ae351859281e704f40794c298b0a1772613c169031130062d68579160929d653a859897730f845824bad87ee2ee2598c5271661189e08c862689c7) (q (ReplayFast.packedGroup 6 0xd541698328847b0b4403583570cc618f432982f5096a2de43ef81f10482182a0accda90faa08f43f481590fe62ac43ed84f50fda2ba41e687ee847b369c0ac87f300ee1f8c55880310fb60c640ce87e1057608f460382529b53363c6d349f9862e20f44fc4da78fba05643f98da7098b13143f04da782b21a3e0cd87f282b3369c3f481590d1e1fd26d3c31b177d369602e80590b8a171c3f8845d08f211cc6d1c7d91b4302e43f74d8b83f61f8410487f503c601b41ad8d8a8483044412049c38126270a120c7d5022609043f24d9f8fd61be43f44d9d80f2017a6cdc11303d219620f7c1ef0c092aa60f381ed0fc22aa43ef4d9984761f725a9c2f516a612d425d87f50fba18044684d7f80da0c1c3318d388c73364c6bf86390fc135fe6bf87f100f22ffc01487ef00060f3434f87d49aff0f2c5ff87ee8c730d540358d511afe1fc408a86389aff35fc088810f0faa17e43eb4d7f9aa20d540358a8f0cb6196432f8d9900d635fc3f74d998646288c3ed8c6f0fd2366423080310fce014c02b8ae7064d31be56684cb18dd35460f181e503ce07ac3ef87dd1aa21fd26ccc65f1b260d5c6cbcb67070136563ed8a8d833a1f82500c05700f21f84500831b033a1fca500c00d05f505660ac83cd079e28043f787f117fe0dac3f08d950fd91a3e3478a0102b305643ea4a01879a0f3c3f787f1064611d45088b3708011a3e02d83790fe20f2c1e787ef0faa0c8c0598003005513d60ce87e10fc628043f382d11b261fd457884b716a61f8432a8ab70d1e35bc27a8591151a1f8a1c3c06d070d36565788c050fe5364e18387e69b231f546c7c23b0fc5363611b87e29b07066c0cb87f30fb6360c53187ec9b0712fc1b1806d15e21fcc5118ab10fde1f646bf830d1b06198a6c5c6090cf614d26c4c2390fc5361e50b87ea9b0b09cc0854d838ca6360c17a4af1896e0c3c0f583571b060bd432a867b15e1360e16887e6898b066455b87da89831314260403d84f200f4085483988d6119446d47f98ff220e2510c27114411b2e365809f0e0521d65b3887490fb360c43e83430fd9360e1a3833d0fd536061688b529aff0d5c235830d070d0bf600382fc9afb0cf469c8d7b8cc2196c1944d39867a34e2181c377060529ee53d83829443288409582649af3027c3734d77812e037a687c07b1a1d35d603c803096af15f45ab4d73874a0f741de4d71837606e442d49f58a5e27d231ac6350821200e2b1856709a91ace21886b28aaf155c4014c0f8ac6303a6b7c7db09461f9a6b6c65305e935ae13782689abb162c24b8d5c9ad30ff41e3464f84f2193a118c491001606b41188b0b159628841b980dd06711ec629687b0809706b4138803903be01cc02545cb8502172c55e4a0786e6281a6b3c5730eb91d3620c8a108e0b1d340be870499a305f4381464f9a263342324c64f0c9135962948d63892e14520c3c1ad0362061a649c6b716e62d1a131c26315ea324a6b0c57713e90236046800e9abf091c125812f13ae02ca056c423015a10722a9c5531855357629c84d49ab714e45a34cf980ee05425b9c37916e52fa61d58b2295ab0ccc6114a6d825a33e2516c5c1020d260e6348ad50ced22fe21f8be8917715f421d8a2c90a30e942c085cd08820f6453647f990a222ec3fc485181e21fe23b0c5610ec1213e427893b1306065c4b5484f909e06740cc8958909f24840cd89148523178c14885dc900b17941fd85a28ff71fec07780eb10091fee3fd80f1117d200e40187e8907b001c016483b907603b4427480390a203b441e47f9900603ac3fc48bb81de22ea6acc8570fe603b442048c581e203bc4624d5782fa1d526aac195047a05c26a9c277020d05d60ba81b295d704ac1308aea9aa305bc26481949a9f101c0704d4d82ea28ca444c1131111352e029805b073535261fd8a3a84b7089412d4d47816a1f8a574c07b15d112ae00f8189030614b42554d4584f214a46234c078b4616ec2de8c070441055e03b812302ad350e2f28488895b123c27b84ac9a830074054476780ee055a37cc36f05ae0c0a375c6f90ece04e437546f9827e04dc37c49fd83fe2a7c4fe4d278a4a349a69fc3650a6d34f619984229a77112c20f4b3988762ce269cc35507052e362188b8c9a6f0cdc20e4d358ada10dc6174a758ada10dc53a4d338bca0ffc2d14cbb900e0f5c3428b8d0c7e10e465d82a69a630f7468b8b1c9a5f149c5e04a5d824a2972696c077091134ae100805e9a5306cc0bb85129a4f124428a4d258a5a2e42691c49716151b263648abc9a4310bc34242a980da0aa268fc27304cd347619285129a3703145444d198c66096a50cca1917f131ce21683eb18e5345e3518d158cce2f5a583c271160d2fc65f884b098372c2c0d68c74961714a4585428782320a1a57bc04715ed1bbe2f48c1a8d131a243774c298a5e1ec250ac133142900e61388038802b019400a4b9b8a4e2e6a5c3c5df1851181e089860682db007c0b64a398ade2e1a363c46d0d8e28e2689c21b0432017a688c4290d31342e2f08d0a985316142ec820b1851343e00e802c8a8b162c2a285da9a1b113c2434b7383fe2dca148c291051e017a685c44b090d2e7609e843108dd1afe35f8b9c986f00f461b4d098a2a27bc26f4d078ac2158c04d4d058ace157c12444d189a215aa681c2770296) (ReplayFast.packedGroup 6 0x17c3f6836b055d032600480c903c636ac58d87e083c708fc0fb8201040e07ec3ef87e503c61f820fbc0c903ed08fe04887e9021a0d4c1b183570fea1fb4104821780f6017a064cd8d0191047e2eb8ab88193047c3f980c90c0236ac3f68a0b0fc1032608f87f301221fa402787d5079a1fbc0648bff0fc104ee0f787ea8193013c3ea84b50fca047c3f984c90fea02443f48363022e046c30482cb027619ec00481e30fbe032412a81b3036a14dc04887e906c6013c3ea811702360a0410b40c981221fa402787d5022e020c08d83cd0fde0f3c3f8860905962a3c3098607050603243ec82a101d2185a0f1c0910fd2013c3ea81170106046c1e687ef079e1fc430482cb151e184c56c8257158a03a430382a10c2e1f6209dc1170402362c3ef87ed1b4a0a1a08fc7e5018202443f4804f021a138408f820902760d4c1ab81e300bd04ee02780910182138408f82090276133425a87d5022e1fa408d800b000604343d186090c160b2c32b83cf0fe20de402f81e3061e0bd416a87eb098a1714528845e823f341c40184d50aca026a048c04f0faa046c005809106a60dd41b783690fe21fac3f6811f0c02182c31e823f05fe0c1469c87e6847f024402b800305f200b20c3c3af07890246005809105f5024e0888da88123013c3ea81590632368a027c04f0006307a027c04f1b121f92027c0910fae046c08c804f0276024c1a9837706f20dcc30587e90fe21fac30884091555024e0278d8f0fba025404987a3030e13043f981f5821a066c5fd4187809e04ec04887d71b1e1f7404a80930016061c0fa82430fd507d6005804f03ea0c0c3f4813b01221f5c08d81191b1e1f740498095030e182c30882d5021a1e8c1958407062a15ac286823e862b175422f41f5809e04ec04887d7023604646c787dd0016024c04a81870c1618443f883150fd6102419582d503e90c563eb82438a1e08fe31387de830f061c3f8836103eb0c0c3f441878f460c0c3f4818706ba1faa0c3c5470a1617542b5413b821a0184300805f06da1fb2027c0910fae04646c787dd0236020c08687f5030e0184300805f0fda0da41b587e90fe212fc2e3804f0d2234fa027c6010fda0dac3f883670fd610240278a610cf2032c22380e908c204ec50d87d8830f1fd40fa80910fae046c08c8d8f0fba090c30586110c1219ec00581870fe208fc25f84b90fd21fcc37c83150fd61fb42048d7a847f171c08d8d3e830f090c0058acf0fd21f8c6c787dd097e02443eb811b0232182431080950126000c3d1823f177a063c2b587df02ba360c3ed87e10922061c5b5424386c60d7c6cf41f58b1e025404987a3092e15aa0f1c07b0fd9046e0fa87f504861fa408d810d0f4608b40f185390a7607b404a83b30faa117c157c3cf0fe1078e08d81e303ef00240ca41f583ee07d43f24243823613d408d800b03ee192c3fa41f59b1a046a0f9c19503db1334268411b8fba079c3f0810d03c636743ee81ed0fbe079c3f081f30fca07d43fa81e3021a1e8c637811b14ba0a7c11687d9055e14344eb82431a8e1f5208dc1f50fea0dcc3f583790fe22aa43f681ed0fbe07cc3f2808304aa09843eb8409023618643088d7b864e1f9a637c1f50a7e1fd2554c1f50fea04341b68aa894a30ecc4ec42d386b60df43f5887d18de0b4c6bd4315862a2942557c35b03ee181234bc10d016508f63f48305155e12fc3ee823d0d2d2abe3f482d106ae0c1417a86530cc61a5a0f7c7e70fd20b441ab83050c0204341b88aaf0fea05643ec80791b3a2a8c55381fd0fba1f7c3f284bf022635b40f74aaf86e22aba637c60106fa1fac43e83550701315e1bb8aaf821a29960ff8d9c849b12d425d87f306460932505c321010200c241ec1ff14c91dc60f881a48cb301ec01842d9958e001c3b887f31416001c55787e11aa205643ec806905ae1fac3f382d900161e8c3f6887d06aa20f43f7846b06220e04330865f0cb619646cd8327021e1f9420387d7159a315c5fa483d98de288c3ed4771958e0b5c3f3883d069621f43f683130ee120f6563807b1079364608681e303d62fee6ce87e0979b06640cd87db14061f82086cda70fb204343f4805b00a62f343ea8bfb026236643f84bcd821a1fa46c88da08c0301ac6d444c58a1e2f32086cdad098a1fb41ab8daf0faa043430087dd02461f64035812f0fca07cc302865302621fc436083cb0fdd36be26287ed06ae18043ee810d1b5e1fbc6d387d900d60f3c3f881330fca07cc30286531b5a1b0618283230fe61b043f34db3860a00c26d3c6011b4d36be30080b91b4e1f62262c6010fba36bc3f984c51b5e1fcc3008db183361f726d7c3211b5b014c0184dab80d236a60ac87d89b23016c0298bfb86322fec01646019b2218040ac87d900a636a405c803106461fba6d4c193015e1fcc00887e1033a27a43ed460180a6016430081949b331fbc0ac87d901721f543f18d990fde014c014801f0fb636a40cc87f29b5300c418d83cb0fd1301e16c83c4979b0a1c3ef41c38386087a5a9c41516c9192e269830289eb36343f2432982de363c008c07903f60654014858f0faa05643ec82410fe6004400f8d6f0fc608dc3f283290fce1fcc3f6831302b21f6403580790062368c18c87e906ae0b445a986510ca6192c0f782ed0fbe2f3443e432982b21f645748da08577)))) (q (q (ReplayFast.packedGroup 6 0x159c2af824682c317e4136415f84162dd20aec277059105660ac8975037624b20acc1bd0372247a09dc06b15c104362a383730a31032613980c8819b01cc0e28b6c8193010c67d409b865e02462938af8805b05c40ca4001827612d4000802d02be1f82016c001005a1fd404887f3021a026c3f6836d0191026e000813b096a026c3f4802d0fea02443f9810d06ae0c3c0b0820900be0dcc06687eb0cc60b546b64001827612d404d87e9005a1fd404887f300021e8c03c807b0fc21fb41ab830f02b21f740ce87db0fc6007c0b38235001e07b416782dd0fce0bd43f586531afd0566048815d0fe504ee04887f302761f740ac815d80aa015c0fa415981361fa404887f302761f7425d802d0fea05643ec810d02c205743f041618fba0244347415f81361fa401687f501221fcc0ac87d9021a057600881ff03421fb402f87eb0c020d5c187837905aa1fc417a84690ca6198c6cb413b805a1fd410488d114a600143ed802901221fcc03c8a8c813702443f9802d0fea315c3f0809b02ba02443f9802d0fea315c3f0813b00aa294c6d8415d81221fcc01687f518ae1f842698db0827700b43fa8c570fc20ddc04887f3021a032602f82091b6100b604887f30002032425a84b9096e1f743f4813b0fda18041ad815d0fb6007c0b38a53001e015416782d7005a1f9c3f583051af9057604887f3019212dc3f484b90fba12d40ae8055140206520aec0910fe6032425a84b70fd204ec3f684b90fba05643ec810d005a0c1418c87e70fde11ac169836f15462a32016c02d16a20bf209dc07b13f1032609d87ed01921fa41b180910fe61f9c18582d105ea1954310815d0fba01ec04887f3177a066c0cc87df0fc21f6c0fc81c282bb057c06487e906c602443f987e706160b4417a865702b21f645bc87df03e209043058dab0fc22ddc0ae415f81920244298800109b2057c00f8167001e12642c784d482bf14c404880c909b21fcc3ed815d06522a320aec0910fe604ec3f687db01921fa41b187e706160b4417a865114d201ec3ef8d9502be07ec10f81b50ee104ee06487e901221fcc57887e11aea03243f480910fe62bc43f0830f0c0205643ec87e702c608f432987f10cc607bc69c87ea819302443f9813b06d20dbc3f687eb01921f840ae82f914061f9c1a58b67195a35bc189876e82bb04ec04887f306d21fb40ac87d906ea1fc4234879709060c645e68b510fb9032609d820d00ae017404887f3033606743ee87db01920be455a413b81221fcc000813b0fc2066c0ce87dd0fb6007c0b3800f05b612aa09dc0910fe636440ac87d9021a01e45538d9d15461f7c0fe87dd02c21f945e68113062e1fb40c786010c3e2aba048c15d0fea02443f4831b0237131c003802e812304ec3f08d5103b61fb430081590fb202443ea811106ae02e43f783231a8e1f9c30286530236058c12687dc82bb04ec3f081590fb202443ea81e31b421fa40ed87ed02ba360c3ee41e38636078c0ed87ed0c020d6c04887d502761f846a881590fb2044418d8469070a361c0ed8b670fd907ce18d84cb16a20c0209dc1f302761fd20f9c1db0fda05643ec810d18ae06843f486390fd504ee6ba87e703b61fb40ac87d906361fa411e863902761fc20f1c2d90fe1076e190865883430dcc532416386ae0c1c0ed415d86460d5c5ff8031005e046c3f08055000a19540f581950cf612d429a411b86ae00c401780550fce001418382d1032a12d417a40cd82b21f641ab83790fe2364c234838681931f840ca8167013706743ed4093892212c2048c0010d2d013e29481e08023020441e40018f46002c04887e900021f5c04b809900220d4c1b1836106ba0d5c3fa87f10fd61fb420c83390a1615ac2ea8c0307221962008c0110fba03243f880910fd2013c3ea810d079a1fbc04986011b5603343f687e100ba11cc0ff81f908ae1fd43ef84bf177a13740b14093809e1f5404980910fd2013c3ea83cd0fde046c302865300221f7404887e90006026a008c0c90fe2004408d81fb0fc236ac02787d5040e1f9408e860b0c22058c30482cb00ba04340ae87d90546047422f85c50509058e00087d701221fa42038419184a1faa0aec011023607ec3f08dab009e1f5410387e5023a182c308805d01921fc400087d701221fa41e687ef08ea058c50887eb080e3092008c15d034200443fa41a180021f5c04c809700121e8c0f9401180021f5c04c80910fd2013c005800300121e8c0ca89d909861fcc0088af10fc1058e1b8874c82bb03243f8810d0fda0dac10b40cd821a0184300805f06d61fb2064c04f0faa02441e787e881371b04017400181921f7402787d500021f840cb87db01221fa41e6819b0fde288c3f9400180021fd408681ff1b3a00043fa804f0faa02443f48379055d000604d87e11b56000204dc09b00ba02443f480c90fba013c3ea8117010604340fc81fd0fbe1f9412b83cf079a29ac00087f10fde187430086130fda2c7c066400181221fa41b1804f0faa045c08d860b0cae182431080c90fba12fc0c78d83000205743f082f50fb60c14501409b81221fa41b180c90fba12fc02780c10faa045c08d810d0f421e94116809b0746078c304860b0c42195c1e783d11b06063c3f887e1000205740b18aad05ea188c3f6830f0341078e04887e9009e1f5408680610c02) (q (ReplayFast.packedGroup 6 0x14441354269875615dc13980d90cd60e142848268870b09cc06c8ceb17820cdc23d83851935242648482611a792426293833303de145c24b8a9c920f2c8c56a8565117923161bc845c917b0ccc0f78aeb084122de1d88d37001d22ce22585650abe10742858888914b308c6338509184122561398b32911b112c2f08c5a9117112c03f888988962d62443c539175122061998527164610844f983b301bd217e22585e1090920f667e810a80fb01f46164835938602ca40fc9a712ce12fc4de481b91ae24e42348934902b14a428a48118a52170a405c577158520262038338900716bc688480187c2184a3fbc279008e14bc0f045538a3e154a3fac51f091a28622ebc4270bad1fce24b853918891fc616c856516451fbe1d589e08fdb144c28c820502e91fae2958bf28fd313f41fe8b2f0b451f9e2b083fd14551f96085876d8b820d4238fc71f01de03b4429471f800203ac40446498b7a0412176c90f016a22020dbc1b7102107ce0f982d285a30d1c00b830705a2058c32482ec89f317ec57644cf8e3e08443b643298652242222fc9dd0789115e22f8456899b17842a244ab8ad60ec61d983b1001d006645688b50fee222c41a88b7003222ca0f9c01f00520154529816703e6132426684aa83e713e40f984ce89f3007c014805514a6059c27c8188899f007c014805514a6059c26784aa88bf117c2f085da8fc7007c0c447e189fa07e23efc489024e1202347c4910d1e14d203fc5e1181a121403f8480815702ac258479983e20dcc585478f8046062208ec79907b21e3a08cc529093e06ac28a41178232045c088811d117904663ef810f023222323efc889110d1ad613881ad0d6913e627c8c0a87070c141c147dd86360c0212fc12b04be35da3edc05300b60e7a3ecc28b04de09923ebc69f049d023600e808c8e1705f438545f7886e17da3eacd7100011e960d68d268f47158c2b384d68f43148428f87108f2b16342258c0c8f0f0ebc05247798782159463f41798356127c0bc47258b5e16c4392477399e62b8a3b8c3eb0ff91dbe29c8af88e9b231440580eb100113a62bd84e90b291a6614086988dcb24dc4bf819712cd1b061b983388d330a9c53c8a6e8d2f06545bc81fb03ad1a466bc87448d1f14f457c409f8dca027c3a1467b914a2254251889c8cf3159c26e465d827a2e3232bcae906a1150e2a18b1c8c971cbc3af8641850230c22eac0c116550f4e1d4844307a5162e28f85d480ff01fc2c546398b0231b2317c277191d18a61ae8bdc85770cf415d42ff8ab60bfa1bac3750cb9120e2f08482862b0c7c68740f581ea0c52094c12914b1189e2b88b0c8c4b09cc67d4607845a275a034c0690c0d12a628f84a8893708ac24d46238bd22eda167c5130a320ddc4f142b388320b3a155c2ab0566170a310c30b1b010bfe2af856705fd187e29583910691154e21782e907d6154a30ec3f71866291230cc46d08160df465f4617813e2152309ca7117d50f561d2857d07d610b451b8c730d461a84333866d1ae602d41ea436b940a0dac029845c8c13243c2d088f08c0b049c31446018c4a190454345f78ade17da2fac52f1ac1175e1d38b7f195e10322eac43318e117362b68c2e8b5715d45ec458b86da057a2a8c435013e17d46b9454394f22af229bc17d0ea514d628c8513040a151a15bc0ff056e054a27ac1b102f11376124824b040e00b226cc3fb0b5513462b68a768127149404944cb86ae0e0a261c48b0a962e0c28a44638502300458e8c310d56118c3228abc89330f845f5423385021732111c10b020609cc67f413390be237405a8896815308cc2bb85bf15a6082c09985d70932130c13b810b01160de455c841915a202a45b18005186e088a263cccf0ee60b943bc423395a6082c09985d70932130c13b83790512105c0fa85e9153a163c579856b046601e416644c5885e31da261c20b0266175c24c8379053e036422f44c186a20ce224cc1071aa62f7a024c49103de14ac0498b9b0046072402444838b1611342a185d8837300cc0dc8818888f2b9417d43d18bd22eaa1ddc05b120d0e16083802102090d8e012802302110d7e34c855109490cae04580e08653202c1a188fc862b022c09080e085ff2b9417f42db887e2d2216cc52717cd0b4e00f802e859714a40d6827103bd0abe2a889ec817b166405e860f0d5109b61368bed04c90a86005800701490a0e3a0809f0dc505661048c6281cb0dc45b840e382b2207c40a81b71035033e12282db019e0b2c0fd8079005200140ca858f049208a415780e502420b4a067c245045a09242c780cf0506038a067c22d0492163c1228d0505b2033c15042fd8f2611043ca42db803a0b6c16c80f5144a0b0a16dc08b0506029216cc24505ae0b0c03c80e30052163c00180e50452092216bc12119f10b4e13b82c714b62472167c12d16f50b2e682824505860484150858f04920abe1148b5a85432de45a780e70012002c0ca88d100ba2d92143c5610ad20922142c8d10a290a0e2f48277164d038e5bc8b4f01ca038c00480590329093613b826f01bd090e2c482418bf2092211fc52f073508f62918035086e18ba100c3a90f0d07e62928ad683ef0e941748433077507d6099845c83e314a40d6851883df0ccc56e4049809201d451741e380ea01220e1c043069d06861398a46831f) (ReplayFast.packedGroup 6 0x1d7c049859116961cec380858b177a0e841f58b27019e14c4515874e819f15dc29482ab10420ae415a821904ea046406781c50a2a359455740cf820e042c04580a3143604a40674821835a11ec6b58a2506e62082593c529164d162e3808bbd0e762e3c2bc858a964f09d452d81e087432c9c39d873707410fae3a783eb0e812c9e5938b8f8aee33b2593c6d907421cea2c5c58b0e810abe1578b2709a11c063af8bbd0e0e1c0439d8b8f085e1d3a5c7c4ef14de2e3c3514701977a1c0439d870709de29bc35186870d4a15b4671873307f22cfc5b747018e022ef25c7c5ad14711c0638084ef14de1a8c3438b8e8e0313bc2bc87010b161c0a5dec0930ea52e3e5c7874105d21cea5dbc2e90e812ea61f984c496b72ebc3658a390d4529461d589d8889308a4528826683f72d6c0fd433588920cd45894b838a6234722cdc45d03ea166a5bfc8350491292e02e8a4a8927159424983c48cf3159433c4b7b8006028c41e4b75878e028c628419183222baa0a6c5e9051a2d1c53086dd029a15025b8c5e3133d2dbe291874710061cea567cacf0e812db664e85238e0e148c39d47fd8e821ff43a34b6b850600025b3c53516cb0db41a44b59864a2d625adcb790322275a5acc53116512d4e5bc8cb896a30fbc5fb458b87e2162a55bc3e318f902c62c680b08caf14e469344738b82296c32b429b88e6337c14d8c0c81630a74058824e83bb296c55b81dc95c70e7457144df892e137a5a4c32f00bd0c0e37c83028a8b288407043038606145a2a0c5410a7e017a147c5e3051e1512599c17d094d2cbe1998d3d084215942e882d88feb0ba43fa4aa1954236724fcc13d13f12cae66f834c8bdb07d42f64af195e2003a41dc5190a2615045b447fb8ff620ec00042cb8096008416548598faa2162578c3b115e1286e55f8a1b001d2c6e09f8b1a964f152c25349bd86f214d245ec0c508211bfe22588b3137a22f437f4b1f8a4e2b0a58dc1370da11fc621c85310fe12c560108aee9623125c5ae89ef09ad2c36197837a95e7015402b854695e30cdc17041b38a4e2b740d9851295df0e444d5c52706a122b62f285a6894f15bc25347a186e2145a160c2c11aa51e063d087190a461e0243ec99112e2065c4a74875915a0c1c458487386622b2a25dc87d10ea21ca1cfc03f073d12e657784b9097626aa577c961096e25b2575c10d0a2906ce10281b295c32afc28a42fd95c20bf2566cacd16de31a217ec79b08860bf2570c43b05f91826304890a83ab1f7c0ea4ad98b1a2222279c57d07c22c221d0c51f0b990dfe1f9837f074213ca555c39117c90d7e2ca86a30d4a1a1c1af45b3874a16ca551c7fd12eb02744ba45d58b822fc2079cb9d0baa03ca48fc6e308561d1a386c1390e191fde09b854c80fb1fdc03e891e917700c400d8ba51991124e05180a109251bfe2b08c0c8dd310c464e46db82fa1bfa2a6c6db0dd10fae1f5854c87a716041e942af8a920aba16ec37105b9158e1f088ba84bf158c12f447b84e211ea36ec5e11545186621286188b6710b458a424384a2090a1afc56f06bd0b6e21282da855f16cc15741b9841a06e209dc11502750b7616e8b52809714a402543e98a520fa236dc13f0db9052613e814884bf15a412f8d3a83b316ec2de81d88db32aac36d84330db12aae21a84370e6904be098812f0bb929b606d8aab084215a45364aab81b6108a1e1caab03b102b605683c295af14bc523477b8ef61bb421486f48ef710dc215877a84bf112c12f8c0c959f2fdc3a34ac584f216aa0fdcb7903f52aee3518bea829b344c0a6827505912ad6011802502151e46394875f0f221cba4f8c5e913e10e5e5408489072e18c23f5cb570e75137665a87eb0abe159c2b2857509ba02240598059025e2ad23adcb0518021d6a0fdc19503f607621cec05500ba0e72277c4ef09c207e2142cb7905091d6e2bd875a956b1254557c195031d2aae62f81dc95530b4c259415580ae016c0aa4aa38b1a0a7422785dc850f147c690402d850e00b254ecd290a2d02b61d580ac951b014c6584a798aee0eac2b54a778aee27744ec4a719a2a1b0a17cc2f906f50a5614d805e85270a4c14a805e94d7117409684228f1f07643c781dc887f15e4212843f0d0129962218be294c31adc1bc8b468c2710943094a5d88820f5252cc5b1147101fe2f0807e94a317e4127479185021e42515c44107c21dda512c2711835286e19b85129433011c0834a11887203045e44a0b8bd2052c0ae453d8a7614f402f4a058a762f141b78af889bf137c57c4a018ade1992300c13f0c0127e621d8b8c851714846354263851609bc2c686b7168e098c5a7499f8aee27c2309c3e10c25267622586b680ff01fc2ec48238a72127417d8d5c829f015c02d814e9043034468942c795de0b1a1a1c34310460d0419e8820904726741a38822868720944d68343133d27b65fa80e7089e303241ec83d02110a661398229052e0a6466d8cc48cd70ccc33544cd853613324f1c58500fe31a245dc4251175247e13c891e93af2aec0ec49c38afa1342452c44b1149184e21d8612937b112c59144df942e137a346cb111111154e19984208a9b10cc17485530a9615343468bf88b17162c615497584f2011c57b8109064a321a49ac4971a11247e297804703bd144629f8c6888f706b463a81f0870b))) (q (ReplayFast.packedGroup 6 0x14640bc827904e627ba0bcc91d0b8505662b088050ad2054c1d783ab0b7617042d28109107a0484283823704d903fe24186dd099a017a038c3f90aee17841e0839109120f1c35d8aef0ad212043ef8b1515f603fc13d807103a6072c4ee828d02b205e2483c18102fe003a452c58904a522061048d55046a07b23fbc5bb06a11bce08581070116350236dc705027e1b4e36d872c8ccb153409c87f70ec917662de85bb043a2a0c55381de8a8b0f8437944c38cca0ccc57b890684b3155412c84c28a3f1784452447784e6149c199854515aa29b42ae856508ee1b4a0a6cacb029a2da2210c491191214ac29a85d916510b762108880850b1a8c350867313ca0b720c8cb7903220a121cfc3330092147c57b839e8ca3029c425453982c619442fd8aed02fa0b42265c3070995049e09281271899073e0e7821c89bf14e426f49fb80ba2a7a4fcc03103b601dc6a1479d89d613c43ce49f7806227ae03d8d2c83fb07f433b48ad8b1222b248ec5bd123a042409087668e2b0db42a3470f8e1e04fc38a49d992c20d844b4469589de1a524e1c86f10d60c1c43648c389ee169241fc2110e311ffe09e84708f630ff451d471f8ff6155c183871f11861c7c3ff883e84cb2de45c28264892b14b424a817f096112ae2b287b113b9097e459825f095526f62c485e50b4925362c6888b0536342a3f8c5890fe1242629289f0920f14ac2488093066620ea462c5af13f122de2488aea90c715fc5a04839864a31ea410c49105b10dbe1b782ce84cf059c142424184520904133473f84460f122b8c5710e7d0a1e2b7828690172a2461e8b388feb27ac67f47f18bca30523f4ccd70e9d1f9e10887068ae72a5c52a8a5304920164059402d8b1215cc01682448fab00043ea81bd10c51e1e2d68c548ef70a84603424384520a241218c608eeb0a844c947518b761704166438d8a4e0cbc1c683488e97029459b474588761d1a39cc0550a4e1bfc01f833316551cd6173873481432cdc05180a1157e2bc2398c56f08661fd2198c33115ed1ab62d686ac8e5729c431c462584522c1a1cfcb9b0c4a0e7c517472784520a5c583472590722532391c52716460ccc35e420184520802390c57704520a245a78c6101a203546528b790b1e125c5bf41e3866628bc5cd81b3000a078a380c74f0e021ca2381c32f15391c062d884f28dcf01ec1a8429b8dba163414d434b93ee0d2a020c04116f51b861e08787078d1b66139852718f20d7c36bc52706620d2236ac53d01351b4e293834d0a262b7401f8c1c8d7f159455f80d71a791af64de85128d270cc464d468f8cca147e13985450aca147a332c52704e6199463285448ccb0364597464f99e222da323c39314851896293805d065e2a742ecc527065e2d922c5c0a31995152e24e8b5d0362003a2a4c03f173515161998cea8a43149c5ae8513035e2d2228fc33305b22b5453688c488430ccc06984208113022466144f5801a30ea1afc35f0c4902b619980ac894b1484599447b8dc610d43a043658d261fc435f42af967e0fe4157435f8362329a196c5210e0d0ba632386bc85bb22fc5c18b9882bb0ccc0f8847b0aca0572157c3330a4e0eac5898d3d025a0cb214ac295084a10ac37b42958f2610c437a422f875608b616c8b230a621dd2113c2e716a108661d082ae8097024c0258752834b08bc11641298bc203f636e858d0a8217645e1844d0529012e39d81a50252012c2c686648097147c27782af034a03f402582aa842b01dc2a041a58db2147c2778bb706bd04a607e822902521b6421b851f09de1b9c39b877b14de0eac3518687034a138c25282dd0916163c53c41a585ca2e0436b412989de033c094851f0b9a1b9c398835f05ca1ccc4e185af0a921d2c2ca83ab167e2cdc35186a917020f5c04e861b0d0603cc3a8412989de04a208ac49713b103f610c8529036a15142778115034a03f436c41a589de151428f835f05d20b9439981a509ea13bc36982150a92162a10ac4ef1385069627a8722822b147c2a5812909ea10dc3bd86e7075629bc14086990d461aac46086950c66191421c8365022a2a1420f8215041e03045478cf5166a29a411381a481fb1cdc3bd86dd1016112c07e458b8b2a1c9435186a907562cfc59b861b0d062e041eb809d01e61c9a10cc4ef0b16163432782190ccb1cdc3bd88b304be29e210cc51f0431193e28f86d9055e0d7c0be82e90e05162e28f858b0dce1c2c21b82ae8b17147c69a86e28253147c36c85cd02520d7a2a5c6d31a6a1caa2a2c0cf0a3e13bc36a8721086e13d62d889c287d7101c4fd4259834609621afc56d06be152c2a4866487430b2c3a942dd8e7210dc370426984d2306215ac5e11a1908b624f84f4829b14940a640b1845a02c2146c56505b9098e3f387e8831b098c630415d9212241a0a6c05d0d1d03f65e480fd166d033e067815d09de053415a8c93168e07fc2f1828d14c21adc327812d031a29fc08142b5819e05745a381ff1499057606784ef029a0a342f1862f168e05740a18540829b033c0a686b708721d3c30e86e2829b033c0a682b48597147c39d42b581262ef415a87370f02086215ac0cf051a2ef43ca80930f021dec10c42ab82fa1c1a10cc70702fa0aba025c1ad00960b2c0018007166e07142b38545165907160f88799067104a61748744819f) (q (ReplayFast.packedGroup 6 0xd1c6698a988017004c4b3802b001601ec4b2806100a601bc03b881711c211ac4af8347002a03a407880ed10c2233414a832b12c6101c1aa82e9064d0056037881700f625944af83470026259c03b88e108d6002c0308a990bfe18f41c44013805601ec4b28061022225841ab806f102e01dc470895f068e005c028895d002a0c8c4b584cb0cc61984329865b0bf6058c00984b9080e047a028c07711c201e44ac800b00f6259403081e90226014200ac00b0e65004e0308053002600dc31480148223002c18c8732805701ec4b28969005611a4088402b92d200ac08d896300f225640f581e5051225b208dc07b12ca0d6408d86610cb601ec4b282bb12bd046e005807b12ca01841c08341102e01cc1c38958805700ac0378816805700ac088c07711c100ae03d896512d20d6409d800b00f62594030865f07020d1c4af400b80f6259400589670622257a00ac861052a258a005c07b12ca002c4b5831312bd002e1568305023625b403d896506b60ab4182806100ae014c50b895f12c60bec19e800b000e00ac03c806f016623844ac8817113200540f5811114cd0ab603d896512c20c1c4af4015802a288c48a429581d203b4466808b0cdd0a26287895684db16343eb8c4c829b0ccc0a6408f8bc6149c199854905ba28d44f985130a32023c60e426589de23020d4c5a11319035e06b83b31a79051e0c2821d1259050e5af8c1d08ad01f613c8147156201f413c8143028f2d3450c808b01260cc448341438a5a15d415c814702862e5c0d48af70bde2f9208aca7d022909560608bca848733cc1e142418aea242210fc3e31015070e1ff89e2835f0e9c2138beb0d46199c33989751ae505462208c4f0c71047608e815110ea22d20a8c30b061e22aa08ec8b1115e0c4c454410b8ade15c207ac7d510b103760028ade8153285405440db880e1152066c5e9055a121a064c01106f2121a040c6bd0839018e0318525092212c45a781b119de0202031c0c909de09bc0318cef0512090c27f8185019e149c06687c112761aec1e885e304da13bc2b0855f0e46115417e8954819b03246778185019e149c121806309fe13bc1378b4f036208a413281af18c20a2406686bb07a2178c06d8245049e2f8415f855f0e46115406e800301161c1427f802908be2bcc1f0840301e9037639184550e0a13fc06e80e100a6016c2a38a5b00621fdc18f83e101eb25dc04f40dd81ba2c5c02186f281bb003c2a587150dad036e2fc8c60819b0324277826f169e06c4114806304ca06bc6778c61051216e43e384cd032e2a843e54081803e060a031cb4f19de3184144826f00c6032406d85bf0b7215d457c84cd030a14f4067808100ee0b22040c0cd01020d3206dccef0b1e125c0648063169e06c41148c61051209bc2b580db030a033c29386bb04820afc06e8a5f069d03760488527013203440e1853d001e277401f8c4b0215036e2c7828904de2ca40fc84c908910326121875c80d313840fc8b4a80c7018c6ad858f169e06bc6778c61051209bc12185090a1e032410f80dd0b86133416485770aea017c07a80e5030a1b5450280cf09c201a450580da81bb018c11484970b1e16e42b58c6101320374070805b17de2d3c16f8d5b0bd2300c2848325018233bc12181510eba0a541d184ef04aa0bf408e83e70afa0d441df837d0fb61a045c881850e0a254212ac2950506277c2cc86a30cce19cc1de84110f11054603180dd0bd2318411484970b1e16e42b5809905be33bc0648d5b064a03041218a570eba13bc08ec295076a0bf41e383d70b321a8c35486730d06103c37a8a450f2503766308229092e163c2dc856b01322d3c0d882df001e0324287806304de090c0688521076a1c8415f8ab5019e1d7206dc11d01b61cf43a1874909521d5206dcd570e1103265a78d5b0a12018c24b858f036208a46778c61051209bc029805701b616e42b582df17de2784064835f028e042c2c58a1281b72d3c2878c61051209bc12185c30aee037455c80da81bb015c137862f028e0334040810b1896130206dc575030a15dc02b805301c20cac00583390c461a2403484ef01b61f143df87bd0f4e171c34840db80d215d42bb809f0b5a29bc5ad87a8813f1c2c3ab40698aea06142bb809f01b5018e6ad84970b1e2d3c1148cef18c20a241218cd514f2037403483330a1e018c20d8b550ad60614025809f014e036e3d387a90e16120a034c58f18c2037406d84d5176208a45a78cd515ea157424b8a79035e33bc144826f04860954053824102a216ec2f482bd057e2be4201878d09a60a0c441885510e2219c43c836100d105462e1850709b601dc695815100620e3c17c44db95420b2226acc6101b6163c114849714f233545a781af19de0a241378243083a2d542b585bf0b72061457c853d014e01dc16480cd155a0d34025809f0f4e1eac3d6800109060d0438944cd93fe30e2241cd570e35120613b85750bc62b02223c5871921104e29885c716520c942094115892230a42ba827102ba06b458581f110e6329c64c8a07165a28844f08114851b161c46142338d9208ca13dc589100a0fec4fc426d84522d4c22441d384fa18920e5c4ef0b9905e641f876882b3056460283c682b30f1c2b08805178e0eb41d585690aca15dc1fe84db088e13540ac8bc709b6054c62183510672) (ReplayFast.packedGroup 6 0x1143a383ab00761cec037848b0aaa12343ac858f14f208a43948641142233d2037cba117021cca034c03b0aee033c6768184808b00ec39d85af085201143af857900d20e845824069807601143af873b08522c74034824102361cba034c0450ebe2c743528407007615b40348b8f16dd01a637180450ebe2c7435586450d4a00ec203856d0e5e2dbc09b8543054e074c394404580761cec21485af0aee17842be83a9008a1b8c0258a37160a1a8c28e8523074219cc5618b0f022101162f0857d080e00ec2b68a370d4a01143a98ac516dd011601d873b0ada0b2c401403b8b2201c401d8527008a00fc5b885f500c10116293803b00e21d4c3af80450e9e0fdc034827700c613bc3948a6f00de1a8c35086a90e8e27943418425087e22fc59d8a5906fa14c409a87070dae31e450c8119169a022c00740698ebe01143a783f7007601c43a985770b221cbc2f585f51a5e0cb42318728808b00ec2c885270aee27c4034806f0e8e0f9c53786a10cda2794038872f008a299422183910e52230413e86d880df0eac06b822f162e2afa022c7330e5e16445328c8b0b061ca429887591a46018201dc03b0eea03aa01dc07d0e9e01c43a9857d015a247c3a384ef01f60f9403785930eb21a8c33981130076011407f832d01a61d7a089c52717120d44192839518f603fc221875e81f70fe458a83c680df01c43a9848d015a1d1c1d4857d0b5e13bc2b6806e81d701c43a980ad0e8e01f43a783a90afa16bc277856d01d61d6424680fb00df1ccc1f282f30b261a8c350869b0cda153c1e984390ebe1adc037872e81d701c43a988f300fa1d3c2be8527015a1d1c24b8a77032603ac07dc3f90dc103ae2c784ef07ca137c2c9875f15361a8203ec0710ea602b43a384ef07ee166435186a90ce61a0c3718b391a3604f439480630e5d01c627780710e9e0fdc03e86e300921d1c2d780eb0dd101f6038874f07ee13bc2cc86a113ca01f43af80fb0e8e0eac59840fb89de166435089e5092631fc295843f117e0df429883511522145203ec0710e9e130c07d874680e301c43af84ef02260f9c2be85930d4227943518673092631fc03e82410e5e047c139866b0e8e0ea42218c8b118214c413e8413093a0d7c0608362823f1d7c394814d14ca1d1a038c52b02262ecc2498cb50b2200fc24081a100e203fc281411b8d422794532872904e60802089c0490e8e16bc48f857d09de0f9c0758b088223071c3948325117903ee2be84ef0ac615141be8325146103ae27780eb0e9e0fdc2cc86a90d060fdc02487470dc604e459c40eb80921d1c04984ef0b6a1474371857701d615f42f48bab0752165435d87290d46071c062867319c103ae397806f0ebe15f42da85950d422794351867300921d1c22183a919162d6420540ad81d614741d586e30aee0cb40ae80ad16461ca41eb843901f6112c50e864a81f713bc30e874e81d71b8c2bb80d30ebe01bc39784ef133a063438084310e9d034e07d8b1d18021a8448f89e50756034c598875281a7034c3a7811107f213b407d8c01123e0eac07584970459044607d8c01167e247a07dc0fb123e072a07dc3d7167d03ae2e287590af62c7460086a1123e27941d5833316260abc59884390e661d4c61f827d01d5034e371843107ee3002061c427074a199c3398b7d08160a0c1928afb0bad021609b86e280df1b8c09b806f0e9e1634042891f1116112c27783d702923032042c3e700de1d3c2be86e3007e0cec51b8a8b0d461aac3398645054e09f40f485dd0872112c3a385af075231ec582840d010a0d7416a851d018a030c523872904e21c1c109860280df1b8c218813d007e126440086ab08721914153827d18b100fe2f085e30e9e1cbc01f83f709de1664354868300de1b8c5ce8439087602965f4874680df17843a780a5007d010e64b8c8519b21d1a01fc5e113be2aec3a0803f0e8e0e9c2d780f10bc2277c3f4874f0b76199c339806f0e0e28e43a981f909c2166435486830876186201fc0f10bc2277c3a0874f0b7a16ec277859906662cbc06985b3007e010c2a086bf0a2503c63a085510dc502962f1872f027e184c3a383ab162e2c8c2e886bf05b10086010808b01f60292076c48f0a4a195c5b484b081d713bc1998527164634f411684390bf2159c2af84970b92093c2988b790a2d01be1d38aa280d7156432a4067824a33e2030c7530556061410e872f0fce094c49040519a2e126201bc44b1112082c606402b8b8216ec1638750802b29ac22a401386ae0d1c1838036801700544b28ae9002a259400988e1001611e44b4896700560c5c1e589608017004c470800b15022182005c09d002623844b380b711322834005812317aa296c2fc8108802b296c00a895e806f019c53d8036802b002c6d98817002a000c00f801d122a2184030896b094600ac4278347002e004c470805100d601bc4b0864d06320bbc1dc896680df0d1c033801311c217f43318a99070203a4077846105ae2332035c01311c20bc416884b916e625a41e78a9311310186005803106460c6c4b382eb12c101461ad835912da2dcc4b440138016004c44c80b50c62218200ac00b0051004e2fc800b002a218405d896715b6257c466886101d61a7c4b4802b060a0c7c18c896513b201ac234801314b6205a015c00b0061005600586308027))))) (q (q (q (ReplayFast.packedGroup 6 0xc945b340358066124429280230e8e00ec3a0874f13be010c58e402580761d041ee84ef0b321aac32280250e5e1c1c0428a86804b00cc011803b004a1d043a384270b5e15d42f4826f15822db2012c03b0e82008c3a3874f13be2fac351866705061dc2011c03b006615d42928025006a09d422c89df0e9e0124011875f0e821cec2198c010af210cc6988441068a1a0201ac0490a46008c3af85ad00761fac3a0402580461d7c2d6803b0e82012439d8433004a148c313402580461d7c01980490126014439480250e5e00ec3a0843907ba1902012c0230ebe1cbc019804901260144394817f03020ec42bc803b0e820f7451b87910d4614c420f863319ee349a011c033012615d401185e1004a05fc0c08ac50b1a097a012c0230bc2112c443857d00761d04024873b0866148c01287290b62327c26840258e0e012401985250046112c248803b0e76024c28f8c5d0dc60134055803516d5008e01985250092024c0bd803b0e76277c02580510a461c1c0348acb0ede068c0b487590af6008c1d88ceb0dc600d40df8b010c59008e38380490a4600cc049817b0e76009401184ef112a2e9c37186a3006a33a2034c0330126007c19b80330092024c02580510e0e148c01d874f0e821cec2198591193201a40d887d90e5e08741088bb904a61f22034c03300960124049818300a312440f8817f030208c419b800e80971ca42d8803b13be1d3c01985250e82012439d8433012615d4277857d0096164c354868300a2287c24a81810e5e2d5c1a287ff08da1b8c21c864e80a31ca42d8873b0a463402025c03b13be1d3c3a080490e7610cc0284049806601240258333006610841cf404989860122025c033104212440f7820500961bfc4a6853f0289012e0348333009600cc41085310f2211dc024406980661244295857507a227c450e81e2809700cc01d874107de277c30f8732806701a43a78071009600cc397875300761d041ee8beb0d46199c0fb873b09de11dc394807d0ebe00fc36e873901f901f6140836480d301c4025875300761d041ee8beb0d46199c0fb873b09de118421683330d1e2bdc0344071807603c2025c75300761d041ee8beb0d46199c0fb873b0e8e1ff42d7842714721c1c0d78282806700ec3a080330e9e01c4025874507a901c601d874107ba2fac351866700661d3c1418b4480d30cb4380404b80761d041ee875317d61a8c33380330e9e07dc39d868f14ba023c3af40338ea600ec3a083dd17d61a8c33381f70e7613bc2f4804b0ebe00cc3998a2705ce16d423d84e3159e1d6424b852713e608b2019c04b0ebe00ec3a083dd0ea62fac351866703ee1cec277862b07222e4c3718aab02961bbc196870708722304061827d0e8e282c10682ab038200cc5cd404b80761d041ee875317d61a8c33381f70e761adc4ce84390e8e1ff4113873307220a0c0a580c2808b0a043944043874e0a1201dc03b0e7601143a7842f0086012c0bd84ef00d208643a940698076010c02586e3008a1d3c034817f095601c43998d250eb213a435186a90c361a0c0408747166e01f4651809d01e61cba040c03b00d2011403887331a4a1d6427486a30af613bc39d874f085e15b42d785630a8a0cfc342407d8a5a15dc50f8ab70ebd01c6022874f00761cec27783f3008601a42cc86a90d062ea4371837f027a1cbc2968577143e11043af40698076010c0258afd00d216bc3a38b250e9501a601d852309de1cec022874f085e13ca021c4ef00761cec022874f085e01a4291870100d20114139803b0e761d3c21785230b9a010c3af406f96061d1a034c0690ea600ec049817f0956060429682790b2201bc39780450e9e1cec2bb8491102217ac2c6856b11e6094c4c9813f07ee2eb404e80bd06fe09f40578733048a2e44133406f80d21d4c037875f0a4a2dc2037c03b00d21d4c04980450e9e1cec2bc8a6f0d521a0c292849107c2110451584c50a621ccc6938513172205a419286f90a8a02843a3406980761cec022874f085e15dc165806904ee0f840378c010ebd01be25085e3019e20440c240698e5e00ec39d80450e9e10bc1f08beb0d461aa4341813f0c2611bc3a3843907562c8439485b1050d01161f3803b0e7601143a3806901262c94277806f0ebe16b4038827d010201f45e484390f5e14c44f38d2702d2003c056872f05021ca43d282690a46034a056cb8f15f9020659283ab0aee123c5aa8a51166e08a4150872905021cbc2f48ac5149d01f6038806f0ebe16b4277803b00d2024c02287470e7615b403e85310eee10e4040817f0a4602b460c80d394ea1b8a056c56d00761cec022874700d2024c037875f00e201f4298808100120cd42a380590a4a1e4406f85e9133d0206022874700de01a429283ab0922020419b875f0eee10e42d6803b01262c9439d800f0c9e31743718791086e1d6c5c7852280fb2ca42d68b2502f6106419b8d27034605a4007864f18ba1b8c394823d05021c1c5c7872e80e301bc3af8b1d0d4618cc022874700d2024c592869504ca14c421c8b131792030419b8d27034605a40078c5d04ba1ca2037c4ef008a1d1c1d588b31a761e542c6888d0b32030413e8a790e521a8c1128d1880d31d4c0228747075613bc034872f0b321a8c343863300de1d7c4598d3b0f2a163444680c104fa29e412d872880df) (ReplayFast.packedGroup 6 0x28ec1104011809e017c2c285e500b611340c6801100ea121c0668279029d017e06a858500be062c541404d809a1cca03acb8718d2161460685e5007e0ffc03a805f02be08fc15a407598d2161460685e500b60ac4064404f8b0a01d40eb804f0142144403a858503ae013c050807f181a070c0db8b9f056a0a6c1cd40a1806e113c0a1404f8bca27ac1ff873307f6015c0298075006e2e9432c802f17fa2efc01e80050006001c05981f70672013c3b780930d2e1e74280811d05da04cc0fe8307014221ea0fec1d5032e25ba027c0750b82013a0fbc52f008507564c4830f130906de02f8b5f198d01d603a83ff003501d62f280ad0bca28ec0db8075025106de0ea8488815b06dc05641f1836e22020f7c1b7102107b60db8b1e83d706dc6af41e9836e20d20f1c1b70fd902360db808c83a706dc69741cb836e07b20bac1b71a9905c60db817482db06dc4fa4127836e05b207bc1b70c0d01f60db817080c306dc572403f836e170a01ac1b70ad500ce2b7828a804700cc01f8023006a01841fe80fe8067008c0194035804600d4019c26304a600ca01ac03f006a008c1c980611ad2028c014406391b622e420488d88047008c1e083c701fe018c13b80f680471ec401a83910045011e11a8c0e8067322401a807d063a0f040198778807f00d45748035007e03fc1e085650a5e011c13c8b750ee6049a01fc52f04ea018c01f83c115ae072c0238b75024e0af43fa82c0839703fc01fcae90069008e011803e806b149c01a41878d3a061c05940498a5218940d6804915a61e820e4c5890b49071e13b88ba838b0ffc45641c183b6350a0dfc3f50e6506ee17387328373162469941b78046359a0d9c3110e6502ae1388a7d0155037e06f84d8835f320c3a741ab942e0b3c24b82fe8353029c49880a110b9064e2d78670807f00fc2014169903205a40db881c831b17741bc85da815f0fe4057418b9a26086c2278290831313f469940b1853a02c4136418385a6024a0c0c2d30961050e2268142825b0a342dd84ac825704ac0968c4c82ff16844fc40118022260a0bec1a9131d05165df814482f709cc6234169903206e40dd892082c7062c5b1415d861a1cca0a6c3090e65052609387e2828b296c13a8d7505a61d440f040c382721ecc5c640ab835a02ac061411b860e1cca020c4c911a1003e2b283af07560eb408d81c50082003a0a0c05d0e05049e54a81e082370034294849f0356046a091ca410311047e47588f70946235a08dc5150d82146208cc2ab0e3104564bd8995054623b2089c48d09ce1292088cbaf02fa1b2a083c31b17f90416233872481ff0f1c00e86e081fb0f7c1f1878a81f7029c52d8a810de503de52d8a8114e633fc08340f3974a0f1a078cc1116c503b63e786ac81d71dec17d40df914a201206bc92712b6066443e40d583fe07f2069c2110e2d033e0938766818f031c06788df033a238a067c199032e23a2063c8d511a6066c46e40c596361c3436640c38922205445b8af3048502f62c38ce4815f0e5c1e340ad84f22042055c727022902865d782e50e69026e09f8232812b0204411404184f20102038c55f00e1023e01b89ec810b008c3ae40818a76026a03eccb709b901c62ad8678802f08d45a94013802e004a037c279117501a6171873280a30a0412c404b818a18d459a404985261892021c01b0dce00c201bc44b006e31345c3804310be0ffc685804b0092085a026c6fd09ca1bea024c12b0aa6352a01bc0431a16012442f86dd0b1a00dc1c78b370809012e225836706da1a32024c04310be0c54685404395b21b7410a403f87fa1d7201dc6f1052e08a45f0809504d900d652d8350806715842b483af0ae5009600d86f2804700ec3a080230e8e0e9c21380250e5200fc39780330e9e277c5f586a30d521aac33386730d06191456780350092012c021843d08160d542364043818e109c30586110086276a025c141055211c2024c03b0066277c01f84ef004a1cbc394827f041e17ca021c409057611b201ac023006601bc3a74033806a15f4019852500761d040118747084e16bc2ba83f10b2e2c143718ac304f2148c5d98128807f00cc0128035007e010c248852500761d040118747084e0e9c64f809310760c9435b8439081619d435283dd0b31010e14780ec807f00d42f1803304ea16aa01ac02500861d7c2bc872900761d040118747084e16bc01985750a4a124401a804905021cbc277824109a200fc2918325071a06cc29a8cb3093501263af80350066149402187070aea13bc34a8a6f0a621aac5948645064a00fc4f882a50e5d010e3af80230e8e00cc0248b290a62010a024c3250ebe009439480330aea00d401f8ced07d21cbc0d18279012607242778a6f0d321a8c09a8633020e030459a403f8ebe15e4012872900461d1c01d87410dc6031457f86750d4a13bc2ca402580461d1c0198491004a2c2c298803f0ebe010e27784430f5d00fe39380258066149401d80230aea15b4012827300862b0c4ef8beb0d4a00fc58c8b6e807f008c2b6803f16dd010e01d874107ba009413980330a4a15d43af80350b8627c4397849100761d040118747084e2c7460086a30d56148c33386730c8a1ff404e80931766010c09a847d08fe0a9c1a48cab01ee09f4349404384e62ad408280c101aa034457f854b0a7a)) (q (ReplayFast.packedGroup 6 0x3022091c1b9010903be0428239189903b6221843b0f35030e04284e11a66070205dc19b1235029644780a5121502de05b8971033a29fc06b40b78332065c53f8990814b02dc05c8852813f15cc2b48126811f00ac0fd407580ea0612014c3db037e1e2a00ec09f11e200744da80b901762284353886e803b021405280c314b6027c1fe8323145203b4100886f003a350462580a70052022c51680570c8e2a340e8808e81db00ac0618a5b013e23c435385f9020603bc2a640a5813e0292061c085013e02541ff80a5974a00bc018886f0006014c0598200813f02145df81c5005602145df8a8114b6054c61a876702ae247409281c909f600b204ac8ad01090246042802b07f6054c37583fd013e061446b85a111ba07043ab40818056061404f84cf043a1eea030c02b030a027c267821d1251010e1ed8bd6802b00543af802b010a033409b85df000e1d3c0a9843100c229241f18091012a010c04084f70ea615bc462804f974a013a04ac085073206bc3044043810a14742ef8a490085024604285df14921384048851d014a02541d04091810a177c52480070e9e02041cc81af0f6e1ed465d4081810a177c524809480c3021404083fd0046098c1d08085000e1d3c09b875307c615bc03087b9197a1972040c085000e1d3c09b83e30eb205140428acd0316030a030c56f0d6616bc0ff4015810a00541fd85e5032627da00ac02b0e9e10c42e28061032611040df80cd027a07a433f867d0ce6279431c85310102149c0488b290a2e144c280817716f215942b3855f02462a6c00a89fb02aa031a048c32518f6053a040c5310e9e110421885c5012220e404040cd80561cba061c0cd1205018604285c502721d3c39b80610b02064c2d68399035e051422081bf03fa1b1c236853104fa1a0c0a88a250a461ae407687d10fa618142d080c282a300ac022872e8273064c10b4061810a161c10a84f7100a1d3c09c80850056064c10a858709ee20140d783990e9e1cdc2478441037e054429881531882135c478890d158e08d403040ed8e6e1d3c1cc81af037e03b210ac193042e00ac1d08214842f09ec04242158e6e1d3c1cc81af02a619941f187b516c1064e04283fd07820214015826300460ff41d1807f042e1cbc2c0842b074216b422187530eb208542b7811304fa0a040c9870704aa1ca210bc08500561714673874f01b6054c3328062842b0e843a985f70e7504160158283020900ae0428251005508361e78954841707e43c0402b810a00ac51d83231729071e3fd855703521d346ac406788821e5a015c08500ce071c0538a3b080200ac4358bfd15d221b408d886e83a320240e8414583861d62033c08514760ff41058145010a019c1058a3b14460ff45d285d480cf021451d820b17fe16841068d490bce0b3403382c48427250c4a7811b129108360428a3b07fa071a105cb950109036606c8d1e820b054c332865080c70f8c21d8910804b018c082802512a2102446541819746021201bc56f0b6e1ac45008637006d03960c680e48103020400a40a59722123c0c0401580fe053c00a80a4831b016451e406980d22f5a0b4cae7031a036a0a2ca3b0b4235242f3865914b605145df8ba500622ffc169802f0ea20b0c0298057059a0014001899f04de09341e28a330ff201fc0b486d10dbe2b9c40d41678f1e059c0ec40ef904a233c077886e840b1634479803484070dcc40441ff80fe0f020afc5650ace0e140af41d183fe26b20a5c05b00ae0dba039c87f110a1024420402b8056080c141402b813a17a40a582771a0600ac128808480570b3401f807303a200aa101cd490109080645080b511e107fe4db8409119d07f60df815083db09cc06c826a81bf352406f41e9888206fc5ce41d7860a0bd20eac30f0e65070e2758732838313c439941bd86261cca0d4c30b0e65062e179873282fb101c1da40e7880e039a0afc4230e8d053e1998746829310543a3414388a61d1a0a0c4510e8d036606c8746825304c40f440ab8a4a02aa082c1350209033e00380ce823b149c0a040f587b203d2088c007053103d6216872a81c3162457485a280ef296c0188ba500ee014c39f40cd91da168448040c981ea12ec38840a184c2080a049c41f0e8d023e678874680ff0eac3a340758036280c0a4405f8e3a08443b540518046010a027cb370e8d00de4f28050804b24144e8401184e2314c4eb4007811e1134227800701aa3672003c05f07fe006c050808f08ea113c03f873307f6004401b80070b42288c083804f00622e940b480551386009404981110351009600d8025020609cc624404f80be001c2d0805f07fe006c047847500fe1ccc1fd8011005e2e944e1800301921b2a003c05f07fe006c050808f08ea113403f873307f60f5c008803714520b4c0668075005e2e940018007009e0ce4081871f0d9612ec36740cd80be0ffc5fe4075819a01d41898307105e25240de817c80eb075403a830f105606f44a140cd819a03841858987127e06f441440e19322253c0de8830819b20b44c581bd1289032602781028143017c23981ec811f01fc02f83ff0bca2efc243407f95d2017a03ac93d037a209a02fc05f00ee04a202fc1c1100d013e01b85850256023c6c280e08023004402788071562298c6a1404f80220ffc1694011809e01e402780d50022) (q (ReplayFast.packedGroup 6 0xa2c024853106ee0de402f805900da0b541e585c90f9a260436281e7079200e411c8247044a1a2c25e816500d6075a01cc7990072127c3f1405f842e05dc024812706e60db42dd83488093049c03080490872017c1c5810c80bf012421c81270516025400f807500b20c9402f837a80eb049c03082f7022a085c0bb85bb00f60974181814b035a0a540c74049842e01840c9831b024e015c12e813b052a01d402489c080eb018409d825d024e0a5402b8075071601245864075824e0a2c02b8095003e017c02c801d009201d209dc21702ee049c14585bb012a01ec0c7851302630c941978058824f049c030821703260c84086c01d00c2085c0c9831b012a007c086813113520f34451413188ca1d3a086c095003e055c086874e824f025403d825d0b35018604a8060821b11ac23288f480f7043403d828705162a9203dc127042e05dc2de85bb0326025403d8166824f085c0c98095024d043610b809502ee064c2dd85bd021a049e5bc81c100c104360f981de81ef129c246875881cb09743af40b98432018203dc19900c101e6190826e80bf09d40368059064a0f2c02f40758a620c940308115130201e403a800a80f314c40cd89bf06362f4c4d1833d0f05017e030811504ba274c1ce89810e2a01d402f800a80eb2de4033405f83360c844df405984ba049c02c89d3073a0eec03d89b080b3097400f8061022a049c02f805900ea2a340db89b301ca0dc40aa845d017204c44534075938226c4282850b0a1e043202cc25d00c2045403a8059031a27044d8850b140e085c07b8ca480eb097403a818d0412270203ac11516f206540028009042e05dc0c985bb011e2b8202fc25d003e018408a806d024e04ec0a6815d001606cc03a807900bd06ce0c682071331057625f83e30f2d05360308115003a05340aa825d04fa01e402f81d10f3e05741408763042e305a03cc061022a00740a6815504ba12dc25f800b02ba01e40c8c9bf033206140bc82ab127105760308115052601d20aac25d11ea23bc0c68371005b07d4016845c829b007c235874e827725f44c08371151a039422e88e5026202e444d412780da0f2c00f407596f2294c10b81d902ed01b6030806d003a0e741dd8075134a01ee03d85ee80eb01d408ac1c1045d01d6192839d04ba1c541908227032616ec2af851280db007c12e806d08d6119408a88ec80db01844bd806d04ba1e6c0aa820f00ea23b40938359088a17c4559412784ba04564d48079847a18ea03ac06112f6055410780d300da097409a811500ea26a45468049046501d61ac813b0cbe2aca030c01f00c20e6400e815d0366006c4cd8a17068606fc3be40618036007c12e807900c2057403a836b003901e650b834a80eb05341e589a280c3007c4cd81b30cb2007200fc01f00c208540bb85bd0b7608bc0e0827f12fe006c03a893703c2049a030c01f045e070410a8177051601e4501801b0521007e12e806113722a340c681fb036e03340c88b2900ce2de4372801f184d064612e8a8d06e203942f640678a2e146c2dd855f02ed00b6098802c80c3097403080670f3d018614d89bb00c209740478af304ce27a4372408f84ba2de40208209042e05cc08685bb02ed018621c825d053e269c40f8061132e2e140b9821702ee16ec0c84061853626ec04780610b760a82030c25d00c20a8610b8176811f06640c540618b7a2de4030808f16ee059a14fc29b13761be410b81770b761f744d089af04ba0da400e8349067a1df4220878485371384137c217032507f610c8484836f063459e41b1845207f204cc24b048a08a413740978132025c01a41458dee271c37640fd8012001455f81b10a2903ee110828f044d03c600a86e2817716f407d40b7803a29fc07880bb150203f406b80b70532049c0cb88e681af00744a78197129502ee27080d7016e02ea070c145015902160708084805706dc0424007800e0212008c02b0021017e015805e83930724042429980561b6a0c4c1890109037e06f808482f705ec04240b181620212095c12b010904b60968084852b00ac52540a1805602820bfc17f01090a4e0158c34819f00ac0678084817b02f404240c58056031201dc03b01090a4601585d882b302140158158851f00ac4524179805605e2146c02b12e5051e0158146839f00ac0e7428b805627ea144c02b0e1d0a1e0158a82850b1fc4042427f888e021213dc02b123909e64de808484ef0a34042402d805a021213ac02b15c50446088808484df00ac22d426384c60212136c7e1010909a601586d284cf00ac4fe4265900a0212130cd450109055e015815684bf00ac3b3425d8d5e021212dcd33010909665c5808484ab3304042425380563282128c02b1929093663480848487313404242419452021211fc807010908f60158bc6847300ac2e9423594920212119c02b147d08c633b8084845f283c042422d87fe0212113ca09010908862d18084843b1674042421b8bbe021210cc5e50109085e2c48084842b161c042420187fa02120fec02b053d07ee015822082a700ac0a941e980561cb20e8c02b0ed5071627b8084838313ec04241b9805608720ccc4fd0109065e2d08084832716a404241778b4e02120aac02b0ec905162cf8084827b0fec04241399ac21e02093c02b0fce1b4a092c02b0cc90356042802b01aa) (ReplayFast.packedGroup 6 0x296c540825f02420422015c7e71901009e00285ad010100960008009002603840a940158e9e0e843c34013842a096c5df400f80720022006c00f078100260048a81078d002610a8221043201640a940058012001401287f2800b033c00280070e9e04fc0664005800e1d3c00a800d000a004c11f84e10e521d642d8802f14b60f1c08187e50e8217e439d80a5138e1cc412a8752802b0014009800702a61d3c09286e3002a1d041f68616804b004c083823e801b002410b8229052e00ec118824f0a1a0582002c013174a095410d80bd000e00143a787070eb21d4c30080cc800b001402a80a6800b004c0ff800d000e085c0028297004e0eb467f802b004a00be00981db047d0096009824d000e086c07980cf01fe095401180ad04060614012829900c61c12012c0250e9d00ae57380570c61009e00983c0801b004c004821b042e04bc14e8be1078100260008013047e085c11b8231008201f40048ca900fe29cc00240098002085c009823f046e08c4020807d0486009c088841702e605bc0068009000e00ac0be8149028614642e082508057004c1e340278002004c11f82370462010406e83c7000208dc11d8217002608fc118804100fa090c57a800702a6045c06e817302de056c006800902fa000c0a485190a5206e406286cb106e211c4248833109a021c12b81e5034d004e01f8013000200d40c240138002001c0cb803d040200fc0dc80490222014c1eb80cf063200bc063805f0966009c07782990026035c48d819b124d004e00380cf0372031c259829914b603a401580131292083444b402b924a224c1e7892a804f00040cb803d0402001c01f81b90092014c067805f0966044418c802f018e296c07487e9042e009c2b2848b0ace02c400f802b016e1a9c3188d41049e015c5218083011605d40548ae70416019c07187c3094e0a22033c067021e032c30a86530026248c4928621125d004e0cd8919101a004c48b4067918e066c464402b8002065c10b87e5020617e4159824f02ea00ac064405f94b61704379402b818e019c09940278002065c01e8053007e06e40678201000e01240888319005e031c52d8217025212bc00f805f0fca040c09582b3082e025c09982e101ce08140a0802700560324033c0b51126066c448405f842e017a017c001019e296c10b802f046e159412184170206017e6548c4b011901260a980a70006031436588571092017c0ce8842807f001c02a81250092015410d8067039a073c01f4067800200f410080a7000e054c0cb828300bf215c42481f303362112024c001007a080402a80a7000e054c0cb828301aa01244248843033a215a02ec13f0e9d015610d80ac80a700040cb821b010901260038124807b00040038401032e085c5df804f006235d4169807700a6001411b8125018d0016003821b000900e60008035832e07e2017c001046e07c4118402d8e8204dc00384350ebe1ca455e8ccd0c7d0076138821903dd000e00080a7051e06d414180cd000606e4108800b030a007c42d400b8312060a001c0cd0506029c10881b50372054c09288488003000412080030646002a002c1690485000e0018001000e01dc02440038002001c0164001806a09e4005822d00020274001810714462f3c0028ae9177e04b4029801d016600bc02f811b003e24c2017c00b045a2efc13c8bcf013a0a1401c81f7007a131c5d74003806a002c1168003005d000601a828500ba01540008261014d0006005822d04f2140425a82d310ba006c0838ae9000221b443585390039017601a800b045a08640334055806a002c116821900ba0154033c277000901760dc8285001608b4250818500ba09a466887e7037625e202ec00b045a2e9442e4055801608b40dc8179174a219201ac03500aa019c00d800b15d22efc5d287e500b9019e0058201038201640e44055801601540058049080100e644e886b016a23aa01ac21700ce128401a84f51822027a01ac06d006a01ac005820100ce0c8c0e4867b023e02d402c80bb007100d610b829300da0264035815300160804038819516f20024006822b049200d4146817d03d901b60ab85f900da01ac005820100ea0c8c0e440758b7a0224324406d80d6002c02ac2010209001610b8031005e01540298005000606540598a9703620912035c00b0802019c2508501039216f445d804880cf1d4c00580670402060a033c00b04da100202dc30100ae016c0d540619a3e0364060821e80bf227c47680b510d901761cc81af0039016652d80bb04f5012600581530402006c5d28031005e2ba40278053000600746a787f91356051201cc153024a212a016c4010017018403c800a803f14dc08c400b8016085411781c1017205da005c061042e064c18d800b042e064c0cc84e1012a06e400e8039003e00b40c88980805b025412e818d0059007e0058185003e119438283cb126500e60058217032606e401c82290092016404781eb0452085c0c9808f049605dc2de850d0bf209aa02cc22900ba085c0bb85bd0b76025412e80fd032a091c1bd851300ce036c050815e80930254098403980ba085c0bb85bb012a002c0dc8039153a047419280588073097414a821702ee16ec0c9800b011e0dcc3b0818f03c5002e07285ad00f6085c04a800b02ee064c00f806103321604093805b06a6)))) (q (q (ReplayFast.packedGroup 5 0x9610080fa804700641e2401b80322efc10083c08033005c01180150ac215a41328221077e00640a9825301a2097a00cc019002a005c2b08221040236b200cc015002e158411082010cb2005400b85610442080400d83bf04461fbc2b282d3095e01fc132800501b615a4011801919ba00940178bbb0886024200cc015002e1584110820100360efc111802d004e1fbc07581c70aca0b4c257804d0031009e00a80170ac20884100801b0eda2ed200cc015002e158411083bf04461fbc0c3807f04ca001406d83ad1012009c03980b5003100b600a80170ac20884100802180ae00c200bc00f078e00d400a823504c6003c01183c1005a068413980a3002e277401d81cf02d6061401086b4807727740d28022805b003c07f4023800a00b400a80af005a08041e0803b005a008c00a823504c601fc2d7803d0e9e109421d87290e9e00fc2b786850d861d7c3ac800d182500fe3ab809b03d100f600a851d027100ee016820101fd00b632c804f177e00b4076802d01b600bc01ac00f01e500be01789d5139206a45fe89cc805f00bc0de81d517fa2712017c9cb02362ff44e7402d802a04f4244402781b6244c1948026802b16ec028821b0ebe033401682190e9e1d4c39d813f07c615bc2178014805b004c2dd826315510036006802f005a003401a8199003e06140dc803914b6076c18d880f124e248c175892480731f9c0664035805a00340078533006a06640dc8185003e24a40bc800f09c2296c0ed831b1026035c4a0894700ca0d1c25f8383033e13e43304035801a00be009800f096a060c0c0402d80221ca4066809b0e9e09840788283005a1b8a008c52904e206b40ee8529035a0042006c1f9005e070c00680350ea61d040dd8039174a21da01cc7530e8206ec141894300de007a01ac2d3005f09b43a981230e9e03342d6800d0fd2044c29887070e8204fc1f6844110c609f41408a250e510036017803501e20804011800c806b00bc25a852900b6037c0e1818b177e01dc0928902805f033401780f30072070c00f87e7028d00be06f826304021d4c00f818509ce051c4a983e301a500ae1f6874e804f10ec3bf400182fe000200bc0170001009611b800080270874000400f832e0002004c00903822efa004c03500120094009802f02a609cc10a85c11269002600080090026009401780350076011c007802702a6040415b8135039605643f4810b08e6082c01580cc807708545644035800a004c0048153005e09cc1468293004a03e42e0823d042a0dd401a8157049e2f843d1817101262b4423983ea806b004c0a9802f004a09cc2e089ef09a6358a017c01302a6) (q (ReplayFast.packedGroup 4 0x743af804500350076114806080330054011801b0016085c00e8283019a0a04061872900321d4a00ec21704b60864169808517fa084c00a8bbf00160a0c037805f1552007a00dc0150016001400d87e90e9e1d7c3a083ed10a202d45a1401b8042005410c80050016085c12d801b00061c1c3af8741019a0a942c087e70c7e2f443338531001a00743ac873b03a62c42001c01500061b2a011c0050ebd008600a800b04c20a0a00ec43300d1006e00a83d700520864110400b802a002c002875f0e82033400d8729003a0f6c0108137027e1b8c130874e8043183455e401d800a1d7c066821704b6026c3a7401b802a085c3a080050ebe006c00e825b0cd21d3a00ec015003603343a083db003a02fc3078642803b002c066813f003a1d3a00dc27d04522c1c005c039002a002c0dc801b10d2058c00f892c8037002c002801b002a1fa4383875f019a1d4c3a785ad0065006e005821701861d4a005c015000a002c3a7875f0e82033409f8bda803314940bd400b842e002a00bc741002b008c00a8017046a2e9200bc019002e037a00cc0270036006468783c480370094092802700420c0400d802d005e23fc0d488fa805f006c0de81d511f100b600d8017121e240c08d88fc8043009c0104025802e00540128076804f005c100801501f5) (ReplayFast.packedGroup 3 0xcb427080f7076e248a004c0150046001400980090a6200343ac800b00361ca4008816d08f5004600a852f0e82001400980cd1ac62be40b681a3064a053c00c86e2801700543a08005001e004c0068759017a06ec06685ad09c212841d0873b086614a400d80370e51002601185c5000a004c00780110016007400480bd002a1d040dd8005001e00843a781fd0872173c361866704c211ec0214021802a03d43a0401d802a008c00887290e8203342d6800509c2128428087590afe1cc42e5873b026a096402e401b8a620034691875880330e9c025400b82a21d7a002c01500160a0c0668005003600643a7827d027e))) (q (ReplayFast.packedGroup 2 0xc42a4011802212d42808004802309b4004400b800a002400a819907b61d02004c753000f002c00b8009037212840c280cd0fce0014007801f0ebe24a4003802a8017005c00481b90942061406687e7000a004c007801f1252002c05e83da8017001400780cd00121f9c0dc84a1030a007c49485ad002e) (q (ReplayFast.packedGroup 1 0xc3a780010009000e011801108c212d400580cd0b8a15fc006813f05b6172c39480ab00061f9c6464003802a0014007800b0452036405381530156) (ReplayFast.packedGroup 0 0x8005001207143ac4001800e000413687528003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19226 : (runProg 6 (evenMask 217) (s19226,get4 s19226 0) p19226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h98 h107 h110 h117 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u12 := (R (R (R (R (R Z4796 u26 26) u56 56) u76 76) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s19226 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z6930,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1167 71),(R (R Z2290 u76 76) u107 107),Z3382⟩,⟨⟨(R u71 Z370 71),Z7165,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1557,(R Z2501 u110 110),Z3760⟩,⟨⟨Z692,Z7470,Z692,Z692⟩,(R (R Z1816 u67 67) u107 107),(R (R Z2715 u84 84) u120 120),(R (R Z5197 u26 26) u90 90)⟩,⟨⟨Z909,(R Z7694 u28 28),Z909,Z909⟩,Z2052,(R u57 (R u43 Z3030 43) 57),(R (R Z5740 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6993 u28 28) u98 98),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1233 u84 84) u120 120),(R (R Z2345 u110 110) u125 125),Z3505⟩,⟨⟨Z473,(R Z7252 u28 28),Z473,Z473⟩,Z1606,Z2560,Z3858⟩,⟨⟨(R u71 Z733 71),(R Z7512 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u68 Z1863 68),(R u62 Z2790 62),(R (R Z5327 u26 26) u90 90)⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R Z7744 u28 28) u98 98),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,(R Z2082 u120 120),Z3117,Z6029⟩⟩,⟨⟨⟨Z290,Z7066,Z290,Z290⟩,(R u91 Z1384 91),(R u43 Z2407 43),Z3616⟩,⟨⟨Z599,Z7300,Z599,Z599⟩,Z1652,Z2640,Z3881⟩,⟨⟨Z778,(R Z7542 u98 98),Z778,Z778⟩,Z1928,(R u117 Z2866 117),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R Z1102 u30 30),(R Z7767 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R (R Z2183 u98 98) u110 110),(R u126 Z3208 126),Z6394⟩⟩,⟨⟨⟨Z334,(R Z7097 u28 28),Z334,Z334⟩,Z1487,Z2454,Z3690⟩,⟨⟨(R Z647 u69 69),(R Z7413 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1706 u98 98),Z2666,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),(R Z7590 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1995 7),(R u121 Z2956 121),(R (R Z5569 u56 56) u120 120)⟩,⟨Z1128,(R u43 Z2248 43),(R u126 Z3293 126),Z6890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1174 71),Z2310,Z3388⟩,⟨⟨(R u65 Z415 65),Z7179,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u91 Z1580 91),(R Z2506 u110 110),Z3778⟩,⟨⟨(R Z703 u110 110),Z7477,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1820,(R u117 Z2755 117),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7710 u98 98),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2056 u56 56),(R u121 (R u91 Z3048 91) 121),(R (R Z5765 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R Z7011 u98 98),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,(R u121 (R u91 Z1274 91) 121),(R u62 Z2356 62),Z3522⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7265 u98 98),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2586,Z3863⟩,⟨⟨(R u71 Z742 71),Z7518,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1894 u5 5) u53 53),(R u126 (R u117 Z2807 117) 126),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u117 Z1053 117),(R Z7751 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u57 (R u43 Z2095 43) 57),Z3121,Z6134⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7071,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u91 Z1390 91),Z2429,Z3632⟩,⟨⟨(R Z620 u5 5),Z7309,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1656,Z2646,Z3886⟩,⟨⟨Z799,Z7550,Z799,Z799⟩,(R (R Z1971 u98 98) u110 110),(R u57 Z2938 57),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨Z1108,(R Z7809 u98 98),Z1108,Z1108⟩,(R u43 Z2191 43),(R Z3232 u64 64),(R Z6495 u28 28)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z7126,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1497 u125 125),Z2463,Z3710⟩,⟨⟨Z652,Z7442,Z652,Z652⟩,Z1729,(R u20 Z2675 20),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),(R Z7594 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2010 71),(R u121 Z2963 121),(R (R Z5640 u56 56) u120 120)⟩,⟨(R u7 Z1137 7),Z2253,(R u126 Z3306 126),Z6894⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6949 u28 28),Z35,Z35⟩,(R u20 Z1193 20),Z2320,Z3441⟩,⟨⟨(R u65 Z424 65),Z7202,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1589,(R u121 (R u117 Z2538 117) 121),Z3822⟩,⟨⟨(R u7 Z710 7),Z7483,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1829,(R u117 Z2764 117),(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R u91 Z954 91),Z7725,(R u91 Z954 91),(R u91 Z954 91)⟩,Z2067,Z3071,(R (R Z5787 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z7029,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,(R u121 Z1280 121),(R u62 Z2364 62),Z3550⟩,⟨⟨(R u91 Z531 91),Z7276,(R u91 Z531 91),(R u91 Z531 91)⟩,Z1640,(R Z2611 u98 98),Z3873⟩,⟨⟨(R u71 Z749 71),(R (R Z7523 u28 28) u98 98),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u117 Z1903 117),Z2825,(R (R Z5351 u26 26) u90 90)⟩,⟨⟨(R u117 Z1067 117),(R Z7756 u28 28),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u121 Z2126 121),(R u62 (R u57 Z3131 57) 62),Z6166⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z7075,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u91 Z1427 91),Z2441,Z3644⟩,⟨⟨Z628,(R Z7359 u28 28),Z628,Z628⟩,(R u1 Z1663 1),Z2657,Z4930⟩,⟨⟨(R Z806 u76 76),Z7561,(R Z806 u76 76),(R Z806 u76 76)⟩,(R (R Z1976 u98 98) u110 110),(R u57 Z2942 57),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨Z1118,Z7833,Z1118,Z1118⟩,(R u43 Z2209 43),Z3245,Z6677⟩⟩,⟨⟨⟨(R u71 Z362 71),Z7141,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u126 Z1535 126),(R Z2480 u64 64),Z3733⟩,⟨⟨Z663,(R Z7448 u28 28),Z663,Z663⟩,Z1765,(R u20 Z2682 20),Z5014⟩,⟨⟨(R u65 Z851 65),Z7625,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2018 71),(R u62 (R u57 Z2971 57) 62),(R (R Z5660 u56 56) u120 120)⟩,⟨(R u7 Z1145 7),(R u12 Z2258 12),Z3328,Z6898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6972 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1210,Z2336,Z3449⟩,⟨⟨(R u65 Z431 65),(R Z7217 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1595,(R u121 Z2547 121),Z3833⟩,⟨⟨(R u7 Z719 7),Z7494,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u68 Z1853 68),(R (R u117 Z2770 117) u125 125),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u20 Z974 20),(R Z7738 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,(R Z2077 u120 120),(R (R Z3097 u28 28) u64 64),(R (R Z5850 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7058 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z1373 91),Z2401,Z3610⟩,⟨⟨(R u12 Z553 12),Z7293,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1646,Z2620,Z3877⟩,⟨⟨(R u12 Z771 12),(R Z7528 u28 28),(R u12 Z771 12),(R u12 Z771 12)⟩,(R Z1919 u69 69),(R u117 Z2862 117),(R (R Z5368 u26 26) u90 90)⟩,⟨⟨Z1079,(R Z7763 u28 28),Z1079,Z1079⟩,Z2151,(R u126 Z3200 126),Z6335⟩⟩,⟨⟨⟨(R u71 Z330 71),Z7083,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1469 u30 30),(R Z2450 u107 107),Z3661⟩,⟨⟨Z635,Z7405,Z635,Z635⟩,(R u65 Z1700 65),Z2662,(R (R Z4941 u26 26) u90 90)⟩,⟨⟨(R Z810 u76 76),(R Z7578 u28 28),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u7 Z1986 7),(R u57 Z2948 57),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1124,Z7851,Z1124,Z1124⟩,(R u43 Z2243 43),(R Z3258 u125 125),Z6886⟩⟩,⟨⟨⟨(R u71 (R u68 Z366 68) 71),Z7154,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,(R u126 Z1546 126),Z2489,Z3754⟩,⟨⟨Z681,(R Z7461 u98 98),Z681,Z681⟩,Z1797,Z2695,Z5041⟩,⟨⟨Z859,(R (R Z7689 u28 28) u98 98),Z859,Z859⟩,(R u71 Z2023 71),(R u57 Z3019 57),(R (R Z5714 u56 56) u120 120)⟩,⟨(R u71 Z1158 71),Z2279,Z3372,(R Z6922 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6936 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1169 71),(R (R Z2291 u76 76) u107 107),Z3384⟩,⟨⟨Z387,Z7167,Z387,Z387⟩,(R Z1574 u27 27),(R Z2502 u110 110),Z3762⟩,⟨⟨(R Z700 u110 110),Z7472,(R Z700 u110 110),(R Z700 u110 110)⟩,(R (R Z1817 u67 67) u107 107),(R (R Z2717 u84 84) u120 120),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7695 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R Z2053 u56 56),(R u57 (R u43 Z3032 43) 57),(R (R Z5744 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6995 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1234 u84 84) u120 120),(R (R Z2346 u110 110) u125 125),Z3508⟩,⟨⟨Z484,(R Z7254 u28 28),Z484,Z484⟩,Z1614,Z2576,Z3859⟩,⟨⟨(R u71 Z736 71),(R Z7514 u98 98),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u68 Z1864 68),(R u62 Z2792 62),(R (R Z5330 u26 26) u90 90)⟩,⟨⟨Z1023,(R (R Z7745 u28 28) u98 98),Z1023,Z1023⟩,Z2083,Z3118,Z6030⟩⟩,⟨⟨⟨Z291,Z7068,Z291,Z291⟩,(R u91 Z1386 91),(R u43 Z2413 43),Z3618⟩,⟨⟨Z603,Z7302,Z603,Z603⟩,Z1653,Z2643,Z3882⟩,⟨⟨Z787,(R Z7544 u98 98),Z787,Z787⟩,Z1931,Z2868,(R (R Z5380 u26 26) u90 90)⟩,⟨⟨Z1103,Z7792,Z1103,Z1103⟩,(R Z2186 u98 98),(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6395⟩⟩,⟨⟨⟨(R u7 Z336 7),Z7107,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1490,Z2458,Z3691⟩,⟨⟨(R Z649 u69 69),Z7421,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1723,Z2668,(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u1 Z825 1),(R Z7591 u28 28),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u7 Z1996 7),(R u121 Z2957 121),(R (R Z5578 u56 56) u120 120)⟩,⟨Z1129,(R u43 (R u12 Z2249 12) 43),(R u126 Z3294 126),(R Z6891 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6944,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1175 71),Z2316,Z3390⟩,⟨⟨(R u65 Z418 65),Z7186,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1583,Z2507,Z3780⟩,⟨⟨(R Z704 u110 110),Z7479,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1821,(R u117 Z2757 117),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R Z915 u90 90),Z7713,(R Z915 u90 90),(R Z915 u90 90)⟩,Z2057,(R u121 Z3055 121),(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R Z7014 u98 98),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,(R u121 (R u91 Z1276 91) 121),(R u62 Z2358 62),Z3528⟩,⟨⟨(R Z491 u90 90),(R Z7267 u98 98),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1634,(R Z2607 u98 98),Z3864⟩,⟨⟨(R u71 Z745 71),Z7519,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1897 u5 5) u53 53),(R u126 Z2815 126),(R (R Z5339 u26 26) u90 90)⟩,⟨⟨(R u117 Z1056 117),(R Z7753 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u121 Z2115 121),Z3123,Z6146⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7072 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u91 Z1391 91),Z2430,Z3633⟩,⟨⟨(R Z621 u5 5),Z7316,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1657,Z2649,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z800,Z7557,Z800,Z800⟩,(R (R Z1972 u98 98) u110 110),(R u57 Z2939 57),(R (R Z5396 u26 26) u90 90)⟩,⟨⟨Z1110,(R Z7815 u98 98),Z1110,Z1110⟩,(R u43 Z2194 43),(R Z3233 u64 64),Z6526⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z7129 u28 28) u98 98),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1498 u125 125),Z2472,Z3713⟩,⟨⟨Z653,(R (R Z7445 u28 28) u98 98),Z653,Z653⟩,Z1734,(R u20 Z2676 20),Z4990⟩,⟨⟨(R u65 Z845 65),(R Z7595 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2012 71),(R (R u121 Z2964 121) u125 125),(R (R Z5644 u56 56) u120 120)⟩,⟨(R u7 Z1139 7),Z2254,(R Z3315 u120 120),Z6895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6955,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1196,Z2321,Z3443⟩,⟨⟨(R u65 Z427 65),Z7204,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u91 Z1590 91),(R u121 Z2541 121),Z3823⟩,⟨⟨(R u7 Z713 7),Z7486,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1830,(R (R u117 Z2766 117) u125 125),Z5266⟩,⟨⟨(R u91 Z958 91),(R (R Z7733 u28 28) u98 98),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2069,(R Z3092 u64 64),(R (R Z5820 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z7038,Z247,Z247⟩,(R u91 Z1368 91),(R u62 Z2365 62),Z3591⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z7281,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1641,(R Z2612 u98 98),Z3874⟩,⟨⟨(R u71 Z751 71),(R Z7524 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u117 Z1905 117),Z2842,(R (R (R (R Z5360 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R Z1070 u69 69),(R Z7758 u28 28),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 Z2128 121),(R u62 Z3181 62),(R Z6309 u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z7077,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2443,Z3645⟩,⟨⟨Z629,Z7398,Z629,Z629⟩,(R u1 Z1666 1),Z2658,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R Z807 u76 76),Z7562,(R Z807 u76 76),(R Z807 u76 76)⟩,Z1977,(R u57 Z2945 57),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1119,Z7837,Z1119,Z1119⟩,(R u43 Z2210 43),Z3246,Z6681⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z7146 u98 98),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 Z1536 126),Z2485,Z3735⟩,⟨⟨(R Z675 u30 30),(R Z7449 u28 28),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u43 Z1773 43),(R u20 Z2686 20),Z5029⟩,⟨⟨(R u65 Z853 65),(R Z7633 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2019 71),(R u126 (R u121 Z2992 121) 126),(R (R Z5669 u56 56) u120 120)⟩,⟨(R u7 Z1146 7),Z2259,Z3333,Z6899⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6980,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1222,Z2339,Z3452⟩,⟨⟨Z436,(R Z7238 u28 28),Z436,Z436⟩,(R u91 Z1597 91),(R u121 Z2548 121),Z3835⟩,⟨⟨(R u7 Z720 7),Z7496,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u68 Z1854 68),(R (R u117 Z2771 117) u125 125),Z5301⟩,⟨⟨(R u20 Z977 20),(R (R Z7741 u28 28) u98 98),(R u20 Z977 20),(R u20 Z977 20)⟩,(R Z2079 u120 120),Z3114,(R (R Z5851 u56 56) u120 120)⟩⟩,⟨⟨⟨Z286,(R Z7060 u98 98),Z286,Z286⟩,(R u91 Z1375 91),(R u43 Z2402 43),Z3611⟩,⟨⟨(R u12 Z559 12),(R Z7297 u28 28),(R u12 Z559 12),(R u12 Z559 12)⟩,Z1649,Z2623,Z3878⟩,⟨⟨Z773,(R Z7529 u28 28),Z773,Z773⟩,Z1924,(R u117 Z2863 117),(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1082,(R Z7764 u28 28),Z1082,Z1082⟩,Z2157,(R u126 Z3201 126),Z6359⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7084,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1470 u30 30),Z2451,Z3663⟩,⟨⟨Z641,Z7408,Z641,Z641⟩,(R u65 Z1701 65),Z2663,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨Z811,Z7583,Z811,Z811⟩,(R u7 Z1987 7),(R u121 Z2951 121),(R (R Z5411 u26 26) u90 90)⟩,⟨Z1125,(R u43 Z2244 43),(R Z3259 u125 125),Z6887⟩⟩,⟨⟨⟨(R u71 (R u68 Z367 68) 71),Z7156,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,(R Z1547 u90 90),Z2490,Z3756⟩,⟨⟨Z683,(R Z7463 u98 98),Z683,Z683⟩,(R (R Z1813 u67 67) u107 107),Z2700,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨Z864,(R Z7690 u28 28),Z864,Z864⟩,Z2024,(R u57 Z3020 57),(R (R Z5729 u56 56) u120 120)⟩,⟨(R u71 Z1161 71),Z2280,Z3373,(R Z6924 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z6938 u98 98),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1171 71),(R (R Z2292 u76 76) u107 107),Z3385⟩,⟨⟨(R u1 Z392 1),Z7170,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1578 u27 27),(R Z2503 u110 110),Z3763⟩,⟨⟨(R Z701 u110 110),Z7475,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1818,(R u117 Z2748 117),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7705 u98 98),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2054 u56 56),(R u121 Z3045 121),(R (R Z5751 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6996 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1235,(R u62 Z2351 62),Z3509⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z7255 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2581,Z3860⟩,⟨⟨(R u71 Z739 71),Z7515,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1871,(R u126 (R u117 Z2803 117) 126),(R (R Z5332 u26 26) u90 90)⟩,⟨⟨(R (R Z1046 u5 5) u53 53),(R Z7748 u28 28),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,(R u57 (R u43 Z2086 43) 57),Z3119,Z6031⟩⟩,⟨⟨⟨Z292,Z7069,Z292,Z292⟩,(R u91 Z1388 91),(R u43 Z2420 43),Z3619⟩,⟨⟨Z609,Z7305,Z609,Z609⟩,Z1654,Z2644,Z3883⟩,⟨⟨Z788,Z7547,Z788,Z788⟩,Z1936,Z2869,(R (R Z5381 u26 26) u90 90)⟩,⟨⟨Z1105,(R Z7800 u98 98),Z1105,Z1105⟩,(R (R Z2187 u98 98) u110 110),Z3211,Z6398⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7118 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1495 u125 125),Z2459,Z3696⟩,⟨⟨(R Z650 u69 69),(R Z7434 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1724,Z2669,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R u1 Z827 1),(R Z7592 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u7 Z1997 7),(R u121 Z2961 121),(R (R Z5635 u56 56) u120 120)⟩,⟨(R u7 Z1132 7),(R u43 Z2250 43),(R u126 Z3302 126),Z6892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6946,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1182,Z2318,Z3434⟩,⟨⟨(R u65 Z421 65),Z7193,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u91 Z1586 91),(R u57 Z2509 57),Z3782⟩,⟨⟨Z705,Z7480,Z705,Z705⟩,Z1823,(R u117 Z2758 117),Z5240⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7714,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2058,(R u121 (R u91 Z3057 91) 121),Z5772⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z7017,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,(R u121 (R u91 Z1277 91) 121),(R u62 Z2360 62),Z3530⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z7270 u98 98),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1635,Z2608,Z3866⟩,⟨⟨(R u71 Z746 71),Z7520,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1899,(R u126 Z2816 126),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R u117 Z1058 117),(R Z7754 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u121 Z2117 121),(R u62 (R u57 Z3125 57) 62),Z6150⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7073,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u91 Z1392 91),Z2435,Z3635⟩,⟨⟨(R Z625 u5 5),(R Z7322 u28 28),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1658,Z2652,Z4924⟩,⟨⟨Z804,Z7558,Z804,Z804⟩,(R Z1974 u110 110),(R u57 Z2940 57),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨Z1113,Z7824,Z1113,Z1113⟩,(R u43 Z2198 43),(R Z3234 u64 64),(R Z6557 u28 28)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7130 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1499 u125 125),(R Z2475 u64 64),Z3716⟩,⟨⟨Z654,(R Z7446 u28 28),Z654,Z654⟩,Z1735,Z2680,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),(R Z7596 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2013 71),(R u62 (R u57 Z2966 57) 62),(R (R Z5651 u56 56) u120 120)⟩,⟨(R u7 Z1141 7),(R u12 Z2255 12),Z3318,Z6896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6957,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u20 Z1199 20),Z2332,Z3445⟩,⟨⟨(R u65 Z428 65),(R Z7205 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u91 Z1591 91),(R u121 Z2542 121),Z3824⟩,⟨⟨(R u7 Z714 7),(R Z7491 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1850,(R (R u117 Z2767 117) u125 125),Z5292⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7734 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2071,(R (R Z3093 u28 28) u64 64),(R (R Z5836 u56 56) u120 120)⟩⟩,⟨⟨⟨Z267,Z7051,Z267,Z267⟩,(R u91 Z1369 91),(R u62 Z2367 62),Z3595⟩,⟨⟨(R u12 Z547 12),Z7285,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1643,Z2613,Z3875⟩,⟨⟨Z758,(R Z7526 u28 28),Z758,Z758⟩,(R u117 Z1911 117),(R (R Z2848 u53 53) u56 56),(R (R Z5363 u26 26) u90 90)⟩,⟨⟨Z1076,(R Z7759 u28 28),Z1076,Z1076⟩,(R Z2131 u107 107),(R u62 Z3191 62),Z6329⟩⟩,⟨⟨⟨(R u71 Z321 71),Z7078,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1447,(R Z2448 u107 107),Z3649⟩,⟨⟨Z631,Z7400,Z631,Z631⟩,(R u1 Z1672 1),Z2660,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z808,Z7564,Z808,Z808⟩,(R u7 Z1981 7),(R u57 Z2946 57),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨Z1121,Z7846,Z1121,Z1121⟩,(R u43 Z2212 43),Z3254,Z6884⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z7147 u98 98),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u126 Z1541 126),Z2487,Z3737⟩,⟨⟨Z679,(R Z7450 u28 28),Z679,Z679⟩,(R Z1788 u3 3),(R Z2687 u56 56),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u65 Z854 65),Z7641,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2021 71),(R u126 (R u121 Z2996 121) 126),(R (R Z5690 u56 56) u120 120)⟩,⟨(R u7 Z1148 7),(R u12 Z2260 12),Z3337,Z6900⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z6982 u28 28),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R (R Z1230 u84 84) u120 120),(R (R Z2342 u110 110) u125 125),Z3500⟩,⟨⟨Z440,(R (R Z7249 u28 28) u98 98),Z440,Z440⟩,(R u91 Z1598 91),(R u121 (R u117 Z2550 117) 121),Z3837⟩,⟨⟨(R u7 Z722 7),(R Z7502 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1861,Z2772,(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u20 Z983 20),(R (R Z7742 u28 28) u98 98),(R u20 Z983 20),(R u20 Z983 20)⟩,(R Z2080 u120 120),Z3115,(R (R Z5854 u56 56) u120 120)⟩⟩,⟨⟨⟨Z287,Z7061,Z287,Z287⟩,(R u91 Z1376 91),Z2403,Z3613⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z7298,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1650,Z2629,Z3879⟩,⟨⟨Z774,(R Z7539 u98 98),Z774,Z774⟩,Z1925,(R u117 Z2864 117),(R (R Z5371 u26 26) u90 90)⟩,⟨⟨Z1088,(R Z7765 u28 28),Z1088,Z1088⟩,Z2159,(R u126 Z3203 126),Z6366⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7085 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1471 u30 30),(R Z2452 u107 107),Z3670⟩,⟨⟨Z644,Z7409,Z644,Z644⟩,(R u65 Z1703 65),Z2664,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z7588 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1990 7),(R u121 Z2952 121),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z1126,(R u43 Z2245 43),(R Z3260 u125 125),Z6888⟩⟩,⟨⟨⟨(R u71 Z368 71),Z7158,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1553,Z2499,Z3758⟩,⟨⟨Z684,(R Z7466 u98 98),Z684,Z684⟩,(R Z1814 u67 67),Z2706,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u20 Z877 20),(R Z7691 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2030,(R u57 (R u43 Z3021 43) 57),(R (R Z5735 u56 56) u120 120)⟩,⟨(R u71 Z1163 71),Z2282,Z3375,Z6925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6939,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1172 71),Z2295,Z3386⟩,⟨⟨(R u1 Z398 1),Z7173,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1579 u27 27),(R Z2504 u110 110),Z3776⟩,⟨⟨(R Z702 u110 110),Z7476,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1819,(R u117 Z2749 117),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R Z913 u84 84),(R Z7707 u98 98),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2055 u56 56),(R u121 Z3046 121),Z5761⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z7009 u98 98),(R u68 Z180 68),(R u68 Z180 68)⟩,(R u57 Z1253 57),(R u62 Z2354 62),Z3519⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z7256 u28 28),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2582,Z3861⟩,⟨⟨(R u71 Z740 71),Z7517,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1893 u5 5),(R u126 (R u117 Z2806 117) 126),(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),(R Z7750 u28 28),(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,(R u57 Z2089 57),Z3120,Z6114⟩⟩,⟨⟨⟨Z293,Z7070,Z293,Z293⟩,(R u91 Z1389 91),Z2425,Z3620⟩,⟨⟨Z615,Z7307,Z615,Z615⟩,Z1655,Z2645,Z3885⟩,⟨⟨Z798,Z7548,Z798,Z798⟩,Z1937,(R Z2876 u120 120),(R (R (R (R Z5394 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1107,(R Z7808 u98 98),Z1107,Z1107⟩,(R (R Z2188 u98 98) u110 110),Z3231,Z6442⟩⟩,⟨⟨⟨(R u7 Z338 7),Z7124,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1496 u125 125),Z2461,Z3708⟩,⟨⟨(R Z651 u69 69),Z7440,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1726,(R u20 Z2670 20),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z7593 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2007 71),(R u121 Z2962 121),Z5637⟩,⟨(R u7 Z1135 7),(R u43 (R u12 Z2252 12) 43),(R u126 Z3303 126),(R Z6893 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6948,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u20 Z1187 20),Z2319,Z3437⟩,⟨⟨(R u65 Z422 65),Z7197,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1588,(R u121 Z2535 121),Z3799⟩,⟨⟨(R u7 Z707 7),Z7481,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1824,(R u117 Z2761 117),Z5241⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z7716,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,Z2061,(R u121 (R u91 Z3059 91) 121),(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z7020,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,(R u121 Z1279 121),(R u62 Z2362 62),Z3531⟩,⟨⟨Z493,Z7273,Z493,Z493⟩,Z1637,(R Z2610 u98 98),Z3868⟩,⟨⟨(R u71 Z748 71),Z7521,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u117 Z1900 117),(R u126 Z2818 126),(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨(R u117 Z1064 117),(R Z7755 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u121 Z2119 121),(R u62 (R u57 Z3130 57) 62),Z6158⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z7074 u98 98),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u91 Z1393 91),Z2437,Z3642⟩,⟨⟨Z626,(R Z7357 u28 28),Z626,Z626⟩,Z1659,Z2655,Z4926⟩,⟨⟨(R Z805 u76 76),Z7559,(R Z805 u76 76),(R Z805 u76 76)⟩,(R (R Z1975 u98 98) u110 110),(R u57 Z2941 57),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨⟨Z1115,Z7830,Z1115,Z1115⟩,(R u43 Z2207 43),(R Z3235 u64 64),Z6673⟩⟩,⟨⟨⟨(R u71 (R u68 Z361 68) 71),(R Z7132 u28 28),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,(R u126 Z1530 126),(R Z2477 u64 64),Z3722⟩,⟨⟨Z657,(R Z7447 u28 28),Z657,Z657⟩,Z1738,(R u20 Z2681 20),Z5013⟩,⟨⟨(R u65 Z849 65),(R Z7610 u98 98),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2016 71),(R u62 (R u57 Z2970 57) 62),Z5657⟩,⟨(R u7 Z1143 7),Z2256,Z3326,Z6897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6961 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1206 u56 56),Z2334,Z3446⟩,⟨⟨(R u65 Z430 65),Z7213,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u91 Z1592 91),(R u121 (R u117 Z2544 117) 121),Z3830⟩,⟨⟨(R u7 Z716 7),(R Z7493 u98 98),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u68 Z1851 68),(R (R u117 Z2769 117) u125 125),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R u20 Z971 20),(R Z7737 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2074,(R (R Z3094 u28 28) u64 64),(R (R Z5844 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z7053,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u91 Z1372 91),(R u62 Z2368 62),Z3596⟩,⟨⟨(R u12 Z550 12),Z7290,(R u12 Z550 12),(R u12 Z550 12)⟩,Z1644,Z2619,Z3876⟩,⟨⟨(R u12 Z770 12),(R Z7527 u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,(R u117 Z1914 117),(R Z2851 u53 53),(R (R Z5366 u26 26) u90 90)⟩,⟨⟨Z1077,(R Z7760 u28 28),Z1077,Z1077⟩,Z2147,(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6331⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7080,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1461,(R Z2449 u107 107),Z3651⟩,⟨⟨Z632,(R Z7401 u28 28),Z632,Z632⟩,(R u65 Z1698 65),Z2661,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R Z809 u76 76),(R Z7568 u28 28),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u7 Z1984 7),(R u57 Z2947 57),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨Z1123,Z7849,Z1123,Z1123⟩,Z2242,Z3257,Z6885⟩⟩,⟨⟨⟨(R u71 (R u68 Z365 68) 71),(R Z7150 u98 98),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,(R u126 Z1542 126),Z2488,Z3739⟩,⟨⟨Z680,(R Z7451 u28 28),Z680,Z680⟩,Z1792,Z2694,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z7649 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2022 71),(R u126 (R u121 Z2997 121) 126),(R (R Z5706 u56 56) u120 120)⟩,⟨(R u7 Z1149 7),(R u12 Z2261 12),Z3341,Z6915⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6990,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R (R Z1231 u84 84) u120 120),(R (R Z2344 u110 110) u125 125),Z3501⟩,⟨⟨(R u12 Z453 12),(R Z7250 u28 28),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1603,(R u121 (R u117 Z2551 117) 121),Z3854⟩,⟨⟨(R u7 Z723 7),Z7510,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u68 Z1862 68),(R u62 Z2789 62),(R (R Z5311 u56 56) u120 120)⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R Z7743 u28 28) u98 98),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,(R Z2081 u120 120),Z3116,(R (R Z5867 u56 56) u120 120)⟩⟩,⟨⟨⟨Z288,Z7063,Z288,Z288⟩,(R u91 Z1377 91),Z2404,Z3615⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R Z7299 u98 98),(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,Z1651,Z2632,Z3880⟩,⟨⟨(R u12 Z777 12),(R Z7541 u98 98),(R u12 Z777 12),(R u12 Z777 12)⟩,Z1927,(R u117 Z2865 117),(R (R Z5376 u26 26) u90 90)⟩,⟨⟨(R Z1101 u30 30),(R Z7766 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2166,(R u126 Z3204 126),Z6390⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z7093,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1485,(R Z2453 u107 107),Z3689⟩,⟨⟨(R Z646 u69 69),Z7412,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u65 Z1704 65),Z2665,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),(R (R Z7589 u28 28) u98 98),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1993 7),(R u121 Z2955 121),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z1127,(R u43 (R u12 Z2246 12) 43),(R u126 Z3291 126),Z6889⟩⟩,⟨⟨⟨(R u71 Z369 71),Z7161,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1555,Z2500,Z3759⟩,⟨⟨Z690,Z7469,Z690,Z690⟩,(R (R Z1815 u67 67) u107 107),(R (R Z2714 u84 84) u120 120),(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z897,(R Z7693 u28 28),Z897,Z897⟩,Z2041,(R u57 Z3029 57),Z5737⟩,⟨(R u71 Z1165 71),Z2285,Z3380,Z6927⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19226 ok19226)
