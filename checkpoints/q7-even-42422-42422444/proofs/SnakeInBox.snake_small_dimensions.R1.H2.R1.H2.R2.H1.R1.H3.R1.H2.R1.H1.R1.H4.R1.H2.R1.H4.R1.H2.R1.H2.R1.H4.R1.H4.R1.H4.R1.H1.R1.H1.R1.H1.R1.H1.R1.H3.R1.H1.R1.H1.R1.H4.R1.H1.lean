import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s19044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119859250413626) (lf 155653) (lf 155653)) (node (lf 4228259887) (lf 936853183077679166) (lf 4228259887) (lf 4228259887)) (lf 745555) (lf 14093884496544902529118)) (node (node (lf 936845490254913676) (lf 9371981933915436531796) (lf 936845490254913676) (lf 936845490254913676)) (lf 1531963) (lf 6510321755) (lf 3440961)) (node (node (lf 86322065875085) (lf 693635713455046676) (lf 86322065875085) (lf 86322065875085)) (lf 106115557105825) (lf 57731139018789) (lf 100066027552796)) (node (node (lf 15235080355) (lf 6494001601647080685604) (lf 15235080355) (lf 15235080355)) (lf 5973352521) (lf 1949872) (lf 136349911810076))) (node (node (node (lf 565253) (lf 136353669906516) (lf 565253) (lf 565253)) (lf 16040452263) (lf 9003002018649834406084) (lf 3260681)) (node (node (lf 7748434236364146507923) (lf 5534689831825006821388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685107373) (lf 6510338139) (lf 3391829)) (node (node (lf 2214846491) (lf 7674737328758622568468) (lf 2214846491) (lf 2214846491)) (lf 14161600707) (lf 131407143526567) (lf 1572928)) (node (node (lf 127005875298467) (lf 792724800862027814) (lf 127005875298467) (lf 127005875298467)) (lf 13893198019) (lf 2023603) (lf 9371810766343270563868))) (node (node (node (lf 85771571798148) (lf 7822284278442500816950) (lf 85771571798148) (lf 85771571798148)) (lf 12550856883) (lf 8120967257) (lf 3162391)) (node (node (lf 10604437650) (lf 8781316788803793485836) (lf 10604437650) (lf 10604437650)) (lf 96114251522628260181950494) (lf 53332690018385) (lf 3457381)) (node (node (lf 14966579355) (lf 7969876227838769135638) (lf 14966579355) (lf 14966579355)) (lf 1026930679425286276) (lf 7047258185) (lf 139650460008506)) (node (node (lf 10994520702001000833058) (lf 972868785957175334) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5436465223) (lf 8523800679) (lf 125355869110316))) (node (node (node (lf 1187857) (lf 8265123235300205346880) (lf 1187857) (lf 1187857)) (lf 105015642841239) (lf 52232909840411) (lf 3211559)) (node (node (lf 120407194820755) (lf 792710507210866700) (lf 120407194820755) (lf 120407194820755)) (lf 7084410014100092207262) (lf 1013431976714764496) (lf 3506553)) (node (node (lf 123708011454609) (lf 972878684917268506) (lf 123708011454609) (lf 123708011454609)) (lf 44535120453701) (lf 13503584176538181550126) (lf 123159932829786)) (node (node (lf 97318390292645) (lf 107764488405060) (lf 97318390292645) (lf 97318390292645)) (lf 14966972615) (lf 136905775325369) (lf 9371900847131911159852)))) (node (node (node (node (lf 548883) (lf 109964048269376) (lf 548883) (lf 548883)) (node (lf 7449468971) (lf 891820485338775620) (lf 7449468971) (lf 7449468971)) (lf 14295916691) (lf 140203773386943)) (node (node (lf 3422724115) (lf 9371981937213971415130) (lf 3422724115) (lf 3422724115)) (lf 11585104751532957843482) (lf 6510321749) (lf 3227975)) (node (node (lf 103914654638229) (lf 7969714097152671875092) (lf 103914654638229) (lf 103914654638229)) (lf 869299194305052832) (lf 125909316706469) (lf 119857237147676)) (node (node (lf 6778363941) (lf 7231916400593078714404) (lf 6778363941) (lf 6778363941)) (lf 114912455614661) (lf 1007735) (lf 7822239228152575868956))) (node (node (node (lf 11074117765) (lf 136354072559706) (lf 11074117765) (lf 11074117765)) (lf 4362477613) (lf 6376071239) (lf 3244301)) (node (node (lf 117108525670547) (lf 6124985642184786214924) (lf 117108525670547) (lf 117108525670547)) (lf 12684992669) (lf 123710025195727) (lf 3490135)) (node (node (lf 2080595991) (lf 999880488116797460) (lf 2080595991) (lf 2080595991)) (lf 5704851525) (lf 1108016365720846534) (lf 1835104)) (node (node (lf 126456052375714) (lf 909828290939273254) (lf 126456052375714) (lf 126456052375714)) (lf 5436432453) (lf 1108019663920054450) (lf 8265096193911231774748))) (node (node (node (lf 253969) (lf 9371972910223507357750) (lf 253969) (lf 253969)) (lf 12550824083) (lf 66526426865737) (lf 3326231)) (node (node (lf 1269787) (lf 7305604284502109274124) (lf 1269787) (lf 1269787)) (lf 140200686117051) (lf 53332287299617) (lf 3244399)) (node (node (lf 8191210140627843104918) (lf 6125039693076896153626) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1630279) (lf 16040681643) (lf 116561655005256)) (node (node (lf 11745468587) (lf 972878686393663536) (lf 11745468587) (lf 11745468587)) (lf 6375989323) (lf 17114800375) (lf 7379535393577343860780))) (node (node (node (lf 5435957261) (lf 8486457146985404858440) (lf 5435957261) (lf 5435957261)) (lf 7010591510958326464662) (lf 122610379350171) (lf 3244331)) (node (node (lf 981871590655615122) (lf 936825695286984716) (lf 981871590655615122) (lf 981871590655615122)) (lf 9371810785588483047582) (lf 1013430876934635680) (lf 3375485)) (node (node (lf 8265006124671624773776) (lf 891797395594592282) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 48933703852103) (lf 1958063) (lf 126459138850916)) (node (node (lf 95119232770189) (lf 108864000032838) (lf 95119232770189) (lf 95119232770189)) (lf 53331750412361) (lf 1121531563521802424) (lf 9371972904725949218860)))) (node (node (node (node (lf 1597573) (lf 139650862661696) (lf 1597573) (lf 1597573)) (node (lf 11879702699) (lf 8191291226307494019142) (lf 11879702699) (lf 11879702699)) (lf 48933972254741) (lf 140203706269886)) (node (node (lf 10403094675) (lf 9372063008604333998182) (lf 10403094675) (lf 10403094675)) (lf 105015911211163) (lf 761885) (lf 3342667)) (node (node (lf 121506572181645) (lf 747678908983590932) (lf 121506572181645) (lf 121506572181645)) (lf 4765294659) (lf 134155788124324) (lf 136349911810076)) (node (node (lf 125355869642914) (lf 101166076461092) (lf 125355869642914) (lf 125355869642914)) (lf 972891882211819716) (lf 1007699) (lf 9150404801462079504412))) (node (node (node (lf 13221798021) (lf 136354475212896) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 6375923735) (lf 3211535)) (node (node (lf 116558702747794) (lf 7010429357724455305228) (lf 116558702747794) (lf 116558702747794)) (lf 35738356244527) (lf 140202699612319) (lf 3318163)) (node (node (lf 6375596055) (lf 7305604289999667413014) (lf 6375596055) (lf 6375596055)) (lf 125907571876035) (lf 1108016365720617126) (lf 2080894)) (node (node (lf 401447) (lf 101166210678822) (lf 401447) (lf 401447)) (lf 7315529797) (lf 2040053) (lf 9150593952646429409308))) (node (node (node (lf 1216014783430770704) (lf 9150449853951027707962) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11437512784544503578662) (lf 136903762026697) (lf 3277083)) (node (node (lf 10404369013426501156891) (lf 7231844329804901122060) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 140200686117039) (lf 12986944727638820388896) (lf 3482023)) (node (node (lf 10625756950164884652048) (lf 7305631313796454940698) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 127007083520195) (lf 15973564586) (lf 136352864600136)) (node (node (lf 12550791339) (lf 891809490222497840) (lf 12550791339) (lf 12550791339)) (lf 7449862223) (lf 17114783927) (lf 7379562415175108132908))) (node (node (node (lf 3288604689) (lf 9150611991234194735176) (lf 3288604689) (lf 3288604689)) (lf 9076653869361651826838) (lf 122610245066907) (lf 3522871)) (node (node (lf 1286173) (lf 7305586274501646270484) (lf 1286173) (lf 1286173)) (lf 175926223028272) (lf 1876195) (lf 3473789)) (node (node (lf 2885984291) (lf 828753601639006240) (lf 2885984291) (lf 2885984291)) (lf 5973286983) (lf 17114718415) (lf 102265050841116)) (node (node (lf 103915728511117) (lf 999917876880851032) (lf 103915728511117) (lf 103915728511117)) (lf 15101206735) (lf 1007675) (lf 102266795671606)))) (node (node (node (node (lf 106663500726404) (lf 139651399532616) (lf 106663500726404) (lf 106663500726404)) (node (lf 11745452199) (lf 999907975907491910) (lf 11745452199) (lf 11745452199)) (lf 119311307530389) (lf 3383707)) (node (node (lf 12013723795) (lf 101166210834470) (lf 12013723795) (lf 12013723795)) (lf 855787295844155546) (lf 15101305045) (lf 3178833)) (node (node (lf 8117414157133615939724) (lf 936849887495585812) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 13624713411) (lf 57731273252903) (lf 136350985551916)) (node (node (lf 125355869642884) (lf 828759099599880230) (lf 125355869642884) (lf 125355869642884)) (lf 118761216090308) (lf 2007267) (lf 8264979100320919928860))) (node (node (node (lf 9887652997286160605188) (lf 139653412798566) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 864788446912544912) (lf 6510288981) (lf 3326223)) (node (node (lf 1237015) (lf 7674512144379207122956) (lf 1237015) (lf 1237015)) (lf 34638576148527) (lf 9371954918371161129118) (lf 3514795)) (node (node (lf 12819112095) (lf 7969786155846221561878) (lf 12819112095) (lf 12819112095)) (lf 125907571875973) (lf 7047274597) (lf 139650191573046)) (node (node (lf 860197) (lf 7969876236634862157862) (lf 860197) (lf 860197)) (lf 12249124504285802479684) (lf 8523817079) (lf 109962706092076))) (node (node (node (lf 1433759) (lf 9371954898024021098554) (lf 1433759) (lf 1433759)) (lf 135802505339063) (lf 136354476007636) (lf 3178785)) (node (node (lf 102814874558611) (lf 738667311682322444) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866551) (lf 123710025113761) (lf 3408249)) (node (node (lf 123708011454623) (lf 7305658335394219212826) (lf 123708011454623) (lf 123708011454623)) (lf 126457260597442) (lf 892973) (lf 125358553464916)) (node (node (lf 26941055131685) (lf 999903583229689918) (lf 26941055131685) (lf 26941055131685)) (lf 16040730831) (lf 13872496543863466164312) (lf 9371846803936382615596))) (node (node (node (lf 14026940557) (lf 9371927890719907987540) (lf 14026940557) (lf 14026940557)) (lf 136352328261814) (lf 999920078253867162) (lf 3309887)) (node (node (lf 18143888187405) (lf 7010456383720266088468) (lf 18143888187405) (lf 18143888187405)) (lf 106115691421873) (lf 1859779) (lf 3408255)) (node (node (lf 12013838499) (lf 999900283084193824) (lf 12013838499) (lf 12013838499)) (lf 5436416069) (lf 16040911023) (lf 119857237147676)) (node (node (lf 846773498580074636) (lf 130854232637544) (lf 846773498580074636) (lf 846773498580074636)) (lf 1008921229322158224) (lf 1810621) (lf 125356540198966))))) (node (node (node (node (node (lf 286725) (lf 123157785346106) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 972881980096708670) (lf 7449485359) (lf 7449485359)) (lf 679955) (lf 14093884496544902529086)) (node (node (lf 1204243) (lf 9372062998708729348180) (lf 1204243) (lf 1204243)) (lf 34638576050203) (lf 6241869909) (lf 3522881)) (node (node (lf 103914386186389) (lf 828750302298767380) (lf 103914386186389) (lf 103914386186389)) (lf 106115288670369) (lf 107598678076773038304280644) (lf 102265050841116)) (node (node (lf 12013887651) (lf 828753601907441700) (lf 12013887651) (lf 12013887651)) (lf 7047094345) (lf 15973613744) (lf 139648446742556))) (node (node (node (lf 1409392645) (lf 139652204838996) (lf 1409392645) (lf 1409392645)) (lf 16040583343) (lf 9003002018649834406036) (lf 3326217)) (node (node (lf 1220629) (lf 5682263784414951669772) (lf 1220629) (lf 1220629)) (lf 12685107357) (lf 69825498701915) (lf 3424597)) (node (node (lf 2214846487) (lf 891794097059708948) (lf 2214846487) (lf 2214846487)) (lf 14161633475) (lf 127008828350631) (lf 1638472)) (node (node (lf 127005875364007) (lf 855785095410728998) (lf 127005875364007) (lf 127005875364007)) (lf 14698537163) (lf 1859795) (lf 7822320292945868685340))) (node (node (node (lf 94567664820356) (lf 8265006136212335362102) (lf 94567664820356) (lf 94567664820356)) (lf 12282388643) (lf 8120901705) (lf 3227927)) (node (node (lf 12215050386) (lf 828747003226963980) (lf 12215050386) (lf 12215050386)) (lf 106115691405495) (lf 53332690018337) (lf 3506533)) (node (node (lf 12819095703) (lf 7674737329858134196246) (lf 12819095703) (lf 12819095703)) (lf 8412670170696942895236) (lf 8121032777) (lf 109964048269376)) (node (node (lf 1342097980676988962) (lf 999890383721447462) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 6376005711) (lf 1040503) (lf 136350985551916))) (node (node (node (lf 139277) (lf 9371954901322555981888) (lf 139277) (lf 139277)) (lf 100617327796375) (lf 104576584825608357357961290) (lf 3309863)) (node (node (lf 120409073901723) (lf 891813890684928012) (lf 120409073901723) (lf 120409073901723)) (lf 9371810785588751548590) (lf 1013431976714764448) (lf 3539321)) (node (node (lf 864779649745649808) (lf 999900282681540634) (lf 864779649745649808) (lf 864779649745649808)) (lf 48933166964805) (lf 1958119) (lf 125359358771296)) (node (node (lf 103915728511147) (lf 936857586492899398) (lf 103915728511147) (lf 103915728511147)) (lf 16040714439) (lf 136905708437720) (lf 8412697176895033917484)))) (node (node (node (node (lf 1161964990027153412) (lf 116561118134336) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 4228243495) (lf 936856481612562500) (lf 4228243495) (lf 4228243495)) (lf 14698569923) (lf 140204243271902)) (node (node (lf 5570207763) (lf 9371981940512506298464) (lf 5570207763) (lf 5570207763)) (lf 105016045559979) (lf 794717) (lf 3342663)) (node (node (lf 103914654638221) (lf 6272640663966070390804) (lf 103914654638221) (lf 103914654638221)) (lf 869299194036617376) (lf 134155788370116) (lf 123155772080156)) (node (node (lf 125905692565667) (lf 7453277329477995986980) (lf 125905692565667) (lf 125905692565667)) (lf 119310502125765) (lf 974947) (lf 8264961085922410414108))) (node (node (node (lf 13221601413) (lf 139652607492186) (lf 13221601413) (lf 13221601413)) (lf 4362477585) (lf 6376071191) (lf 3260685)) (node (node (lf 117108525670533) (lf 6272559594774731063308) (lf 117108525670533) (lf 117108525670533)) (lf 864795044787617948) (lf 140202833862875) (lf 3359067)) (node (node (lf 4228112411) (lf 6125012669280108625942) (lf 4228112411) (lf 4228112411)) (lf 6778593349) (lf 1108016365720846502) (lf 1867876)) (node (node (lf 126456052433063) (lf 936849888703545382) (lf 126456052433063) (lf 126456052433063)) (lf 5436432397) (lf 991349) (lf 8412670146501176623132))) (node (node (node (lf 385041) (lf 9371981917422762115126) (lf 385041) (lf 385041)) (lf 837769598262853778) (lf 66526963769417) (lf 3162395)) (node (node (lf 50031738724379) (lf 7969687071156861091852) (lf 50031738724379) (lf 50031738724379)) (lf 106115691372719) (lf 12986944728738600517712) (lf 3285391)) (node (node (lf 1318945) (lf 828750302701420570) (lf 1318945) (lf 1318945)) (lf 5302198343) (lf 15235375275) (lf 119860189937736)) (node (node (lf 11611234467) (lf 101166881767472) (lf 11611234467) (lf 11611234467)) (lf 7449731147) (lf 16712130791) (lf 8264979109117012951084))) (node (node (node (lf 270353) (lf 9371900862525073948744) (lf 270353) (lf 270353)) (lf 9076653869361651925158) (lf 121510733439179) (lf 3309867)) (node (node (lf 981886983952629915) (lf 972854492306014220) (lf 981886983952629915) (lf 981886983952629915)) (lf 9371806279240076607646) (lf 1859683) (lf 3391869)) (node (node (lf 1008911880453079184) (lf 936833391868379162) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 57729796874311) (lf 17114718439) (lf 139653412798566)) (node (node (lf 103915460059277) (lf 1071965575314260038) (lf 103915460059277) (lf 103915460059277)) (lf 6510223433) (lf 136905573990584) (lf 9150620983040286703660)))) (node (node (node (node (lf 1335443) (lf 116561655005256) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 936857581124190278) (lf 11879702695) (lf 11879702695)) (lf 102762974726248130400632900) (lf 3162371)) (node (node (lf 12013707411) (lf 1103463281961631756) (lf 12013707411) (lf 12013707411)) (lf 102816351084699) (lf 15101305051) (lf 3391821)) (node (node (lf 6936696433977169445004) (lf 7305703368091958116372) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 5033730115) (lf 1892455) (lf 139648446742556)) (node (node (lf 1026915284114751620) (lf 891802893152731172) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 114362699792580) (lf 811091) (lf 9371765730346996776988))) (node (node (node (lf 145140366835716) (lf 139653010145376) (lf 145140366835716) (lf 145140366835716)) (lf 12953460909) (lf 12618104422856315781142) (lf 3244303)) (node (node (lf 116558232961156) (lf 7231790286609372577804) (lf 116558232961156) (lf 116558232961156)) (lf 69823350956091) (lf 1144037465621479630) (lf 3408225)) (node (node (lf 6375858207) (lf 7969687076654419230742) (lf 6375858207) (lf 6375858207)) (lf 125908377182403) (lf 9076870067985174806694) (lf 102266795671606)) (node (node (lf 7046832167) (lf 1071957877524906022) (lf 7046832167) (lf 7046832167)) (lf 5436383245) (lf 2007269) (lf 9371954881531346681884))) (node (node (node (lf 1302673) (lf 9150539925943575281722) (lf 1302673) (lf 1302673)) (lf 105015777091763) (lf 136904298930377) (lf 3293467)) (node (node (lf 10404369013426501148690) (lf 7305631306099873546252) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200686117023) (lf 123710025212113) (lf 3506547)) (node (node (lf 10625756967207516225552) (lf 7969714100451206758426) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 127007486189767) (lf 15168258218) (lf 139651399532616)) (node (node (lf 12550758563) (lf 972874283515314224) (lf 12550758563) (lf 12550758563)) (lf 14027448523) (lf 16577781943) (lf 8265006130714777223212))) (node (node (node (lf 5436088337) (lf 9150620998433449492552) (lf 5436088337) (lf 5436088337)) (lf 9076653868811560468630) (lf 122610245001371) (lf 3359035)) (node (node (lf 18143888236565) (lf 675621314945531924) (lf 18143888236565) (lf 18143888236565)) (lf 175926223028256) (lf 15369789635) (lf 3506557)) (node (node (lf 2886000675) (lf 747685506053357600) (lf 2886000675) (lf 2886000675)) (lf 7047028807) (lf 17114718383) (lf 105563585773596)) (node (node (lf 846773498580123812) (lf 118759604682840) (lf 846773498580123812) (lf 846773498580123812)) (lf 15101206729) (lf 1007725) (lf 105565330604086)))) (node (node (node (node (lf 106501) (lf 123159530176596) (lf 106501) (lf 106501)) (node (lf 12819226795) (lf 972891875701358672) (lf 12819226795) (lf 12819226795)) (lf 121510599237829) (lf 3178761)) (node (node (lf 14161207443) (lf 134704671424600) (lf 14161207443) (lf 14161207443)) (lf 846779546229620890) (lf 15101304989) (lf 3244369)) (node (node (lf 8117414155484147122316) (lf 972878684514615316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 14161584323) (lf 61029808365639) (lf 139649520484396)) (node (node (lf 3691307043) (lf 7010555472807673069606) (lf 3691307043) (lf 3691307043)) (lf 1663051) (lf 2007251) (lf 8412553052910864777244))) (node (node (node (lf 95118293082253) (lf 139654620758136) (lf 95118293082253) (lf 95118293082253)) (lf 3959873587) (lf 5973385289) (lf 3178773)) (node (node (lf 1252030385236402194) (lf 7969660049559096819724) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 69823216705591) (lf 1144037465621381278) (lf 3375461)) (node (node (lf 14966595743) (lf 972878684648833046) (lf 14966595743) (lf 14966595743)) (lf 125908377182341) (lf 8121032807) (lf 105565599039546)) (node (node (lf 860209) (lf 7674737338654227218470) (lf 860209) (lf 860209)) (lf 12249124504285802430476) (lf 8121147495) (lf 116559775957036))) (node (node (node (lf 1695903) (lf 7822320312737077985344) (lf 1695903) (lf 1695903)) (lf 101717107859607) (lf 136354006204616) (lf 3211553)) (node (node (lf 120407060603027) (lf 6494001588452941152268) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866527) (lf 123709890961617) (lf 3424633)) (node (node (lf 106113677893777) (lf 7305703371390492999706) (lf 106113677893777) (lf 106113677893777)) (lf 126457663258823) (lf 1957999) (lf 126458065109076)) (node (node (lf 26941055131661) (lf 104465953521726) (lf 26941055131661) (lf 26941055131661)) (lf 13893198023) (lf 1693419988264583272) (lf 8043735273822407524396))) (node (node (node (lf 11879587985) (lf 9150593983432754987092) (lf 11879587985) (lf 11879587985)) (lf 16644513974) (lf 990912328639266970) (lf 3350935)) (node (node (lf 10478164982626875818004) (lf 7305604288900155785236) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115691389105) (lf 1859747) (lf 3441023)) (node (node (lf 15235063971) (lf 7674737335355692335136) (lf 15235063971) (lf 15235063971)) (lf 57730333745221) (lf 17114718415) (lf 123155772080156)) (node (node (lf 1433647) (lf 7969876249829001691198) (lf 1433647) (lf 1433647)) (lf 1728595) (lf 16376365244) (lf 139650191573046))))) (node (node (node (node (node (lf 548869) (lf 136351925076026) (lf 548869) (lf 548869)) (node (lf 3154468903) (lf 7674737355146901635140) (lf 3154468903) (lf 3154468903)) (lf 14698586323) (lf 14093884496544902398014)) (node (node (lf 1543675923) (lf 8486511200076538052698) (lf 1543675923) (lf 1543675923)) (lf 11585104751532957909034) (lf 761947) (lf 3547567)) (node (node (lf 103914386186381) (lf 7010483405318030360596) (lf 103914386186381) (lf 103914386186381)) (lf 869299194305118384) (lf 107598678076773038304280612) (lf 109961632350236)) (node (node (lf 15235113123) (lf 747687705076613156) (lf 15235113123) (lf 15235113123)) (lf 7047159881) (lf 15973613744) (lf 6863008536317934354460))) (node (node (node (lf 4630683653) (lf 125358956118106) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 9003002017000365523092) (lf 3178765)) (node (node (lf 1243008891726479364) (lf 5903624713299868942348) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12953559213) (lf 8523620447) (lf 3490133)) (node (node (lf 4228128799) (lf 7674755343157132083220) (lf 4228128799) (lf 4228128799)) (lf 15235375299) (lf 135805726941351) (lf 1736788)) (node (node (lf 100067236438178) (lf 882806693175001126) (lf 100067236438178) (lf 100067236438178)) (lf 14698504387) (lf 1859763) (lf 8486403079600620503068))) (node (node (node (lf 94568470151309) (lf 9371900852629469298742) (lf 94568470151309) (lf 94568470151309)) (lf 12282388627) (lf 53332287332425) (lf 3277079)) (node (node (lf 12215107735) (lf 7010456379322219577356) (lf 12215107735) (lf 12215107735)) (lf 106115691405487) (lf 53332689952801) (lf 3359079)) (node (node (lf 14966579351) (lf 891795196571336726) (lf 14966579351) (lf 14966579351)) (lf 1026937276495052932) (lf 16040878283) (lf 116561118134336)) (node (node (lf 1342104577880973346) (lf 7674737340853250474026) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 7449747535) (lf 8523800631) (lf 139649520484396))) (node (node (node (lf 2214731789) (lf 9371972915721065496640) (lf 2214731789) (lf 2214731789)) (lf 105015642742935) (lf 104576584825608357357895706) (lf 3162411)) (node (node (lf 120409073868947) (lf 101164465848332) (lf 120409073868947) (lf 120409073868947)) (lf 9371810785588751548574) (lf 1013431976714698912) (lf 3187075)) (node (node (lf 1008894837821505680) (lf 7969849208440028119066) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 57729259987013) (lf 2089199) (lf 136354475212896)) (node (node (lf 97318390292621) (lf 972886383511928902) (lf 97318390292621) (lf 97318390292621)) (lf 16040845519) (lf 136905708437688) (lf 8412724198492798189612)))) (node (node (node (node (lf 1204357) (lf 123158187999296) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 972885278631592004) (lf 7449468967) (lf 7449468967)) (lf 14698569875) (lf 140204243271870)) (node (node (lf 1812127763) (lf 9150621013826612281444) (lf 1812127763) (lf 1812127763)) (lf 105016045559963) (lf 6510321693) (lf 3457353)) (node (node (lf 121506840682637) (lf 6494001592850987663380) (lf 121506840682637) (lf 121506840682637)) (lf 869298094524989600) (lf 134155788370084) (lf 125354795368476)) (node (node (lf 125905692565637) (lf 792723701350400036) (lf 125905692565637) (lf 125905692565637)) (lf 119311039013063) (lf 974931) (lf 8412535038512355262492))) (node (node (node (lf 11074183301) (lf 125359358771296) (lf 11074183301) (lf 11074183301)) (lf 11879702701) (lf 5973270551) (lf 3293453)) (node (node (lf 85771907383428) (lf 6493920523659648335884) (lf 85771907383428) (lf 85771907383428)) (lf 1564735) (lf 123710025195679) (lf 3391835)) (node (node (lf 6375596059) (lf 828747003898052630) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 1071983720075411622) (lf 1884262)) (node (node (lf 1035927981531652258) (lf 972878685722574886) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 5033730061) (lf 958565) (lf 9150539909450900865052))) (node (node (node (lf 647199) (lf 7822284280641524072506) (lf 647199) (lf 647199)) (lf 1499191) (lf 123709622493385) (lf 3195163)) (node (node (lf 10404224882845128286226) (lf 828750301761896460) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691372703) (lf 12986944728738600517664) (lf 3309935)) (node (node (lf 53330676293661) (lf 7010483408616565243930) (lf 53330676293661) (lf 53330676293661)) (lf 6912811079) (lf 15973761226) (lf 123158724870216)) (node (node (lf 12550774955) (lf 7969849220534656024624) (lf 12550774955) (lf 12550774955)) (lf 6375989319) (lf 16712130743) (lf 8412553061706957799468))) (node (node (node (lf 401425) (lf 9150593976835685220424) (lf 401425) (lf 401425)) (lf 9076653869361651925142) (lf 121510733373595) (lf 3326251)) (node (node (lf 981886983818403986) (lf 5682272796012252938260) (lf 981886983818403986) (lf 981886983818403986)) (lf 1581121) (lf 6913040483) (lf 3416479)) (node (node (lf 1008911880453062800) (lf 972862188887408666) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 5436416071) (lf 16040911055) (lf 94568469331996)) (node (node (lf 103915728511141) (lf 972891881070067792) (lf 103915728511141) (lf 103915728511141)) (lf 12396644407632502259728) (lf 1040507) (lf 9371981911925203976236)))) (node (node (node (node (lf 1597587) (lf 125357748158536) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 8191327255104513048646) (lf 12819243183) (lf 12819243183)) (lf 102762974726248130400518164) (lf 3318163)) (node (node (lf 14161191059) (lf 101166210785318) (lf 14161191059) (lf 14161191059)) (lf 855787295844221098) (lf 14832853205) (lf 3457357)) (node (node (lf 8117288054694580748428) (lf 792714905257377812) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 5033746499) (lf 61029942616135) (lf 1409068)) (node (node (lf 125355399856260) (lf 936838889426518052) (lf 125355399856260) (lf 125355399856260)) (lf 118760746303684) (lf 111830139851395718072385586) (lf 7084387479601361141788))) (node (node (node (lf 1155085) (lf 139653278580836) (lf 1155085) (lf 1155085)) (lf 11879686289) (lf 12618104419557378146326) (lf 3260687)) (node (node (lf 954848892909928580) (lf 7305577262904345001996) (lf 954848892909928580) (lf 954848892909928580)) (lf 69823350956087) (lf 1008928926708908190) (lf 3440993)) (node (node (lf 10805829787) (lf 6125039690877872898070) (lf 10805829787) (lf 10805829787)) (lf 125908377215173) (lf 66527500755045) (lf 105565330604086)) (node (node (lf 860199) (lf 7969849215037097885734) (lf 860199) (lf 860199)) (lf 6241787917) (lf 2007253) (lf 100067101294636))) (node (node (node (lf 1433745) (lf 9371900854828492554298) (lf 1433745) (lf 1433745)) (lf 101717107957927) (lf 1117015867454554312) (lf 3326235)) (node (node (lf 102815008792731) (lf 7969714092754625363980) (lf 102815008792731) (lf 102815008792731)) (lf 105015911309487) (lf 123710025179345) (lf 3252619)) (node (node (lf 106113677910173) (lf 7305649328194964455450) (lf 106113677910173) (lf 106113677910173)) (lf 113263121064130) (lf 893029) (lf 119860995244116)) (node (node (lf 837765199746654370) (lf 999895881279586352) (lf 837765199746654370) (lf 837765199746654370)) (lf 14027448519) (lf 1144050661371723958) (lf 8486367059599694495788))) (node (node (node (lf 10805715085) (lf 9372062992111659581512) (lf 10805715085) (lf 10805715085)) (lf 136902151184567) (lf 120410684874907) (lf 3391803)) (node (node (lf 18143888236557) (lf 6493947549655459119124) (lf 18143888236557) (lf 18143888236557)) (lf 175926222913568) (lf 15369789603) (lf 3359103)) (node (node (lf 11208532131) (lf 792721502327144480) (lf 11208532131) (lf 11208532131)) (lf 48933703852101) (lf 17114718439) (lf 109961632350236)) (node (node (lf 846773498580123788) (lf 1071975470918910040) (lf 846773498580123788) (lf 846773498580123788)) (lf 14027399313) (lf 893021) (lf 109963377180726)))) (node (node (node (node (lf 172037) (lf 125358553464916) (lf 172037) (lf 172037)) (node (lf 16040452267) (lf 999913473465630800) (lf 16040452267) (lf 16040452267)) (lf 121510599237781) (lf 3211529)) (node (node (lf 12013756563) (lf 16443179112) (lf 12013756563) (lf 12013756563)) (lf 855786745484361882) (lf 14832803997) (lf 3260753)) (node (node (lf 8117414157133615890572) (lf 7305766418486741418004) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 15235326147) (lf 61029808136231) (lf 1490998)) (node (node (lf 6912663591) (lf 7305703377987562766374) (lf 6912663591) (lf 6912663591)) (lf 6107553867) (lf 2023651) (lf 9150422815860589019164))) (node (node (node (lf 95118293049477) (lf 7822257256844736544822) (lf 95118293049477) (lf 95118293049477)) (lf 3959840803) (lf 8120901717) (lf 3195157)) (node (node (lf 100615985488019) (lf 8191020978444014092300) (lf 100615985488019) (lf 100615985488019)) (lf 96111964126363120197550110) (lf 1144036915530023070) (lf 3391845)) (node (node (lf 10671579287) (lf 999900282413105174) (lf 10671579287) (lf 10671579287)) (lf 1026937276696404162) (lf 7047274569) (lf 109963645616186)) (node (node (lf 1400875) (lf 891803992664358950) (lf 1400875) (lf 1400875)) (lf 1695823) (lf 991351) (lf 119858310889516))) (node (node (node (lf 1695919) (lf 9150539929242110165056) (lf 1695919) (lf 1695919)) (lf 135802102669479) (lf 136354476007624) (lf 3244321)) (node (node (lf 120409073885339) (lf 828753600296828940) (lf 120409073885339) (lf 120409073885339)) (lf 140200551833775) (lf 123709890896033) (lf 3449251)) (node (node (lf 123705863938193) (lf 7969786158045244817434) (lf 123705863938193) (lf 123705863938193)) (lf 126457663250626) (lf 1648386740300070990) (lf 136353669906516)) (node (node (lf 24741897609229) (lf 972885284000301124) (lf 24741897609229) (lf 24741897609229)) (lf 14966972619) (lf 1693419988264583256) (lf 8265096202707324796972))) (node (node (node (lf 14027071633) (lf 8486529211176512684116) (lf 14027071633) (lf 14027071633)) (lf 136352328261814) (lf 999919527894007962) (lf 3375425)) (node (node (lf 88521223397525) (lf 7674539170375017906196) (lf 88521223397525) (lf 88521223397525)) (lf 106115691323553) (lf 1876069) (lf 3506559)) (node (node (lf 11476983971) (lf 891800694129475616) (lf 11476983971) (lf 11476983971)) (lf 5973286981) (lf 16040730801) (lf 125354795368476)) (node (node (lf 3288719403) (lf 7674737351848366751806) (lf 3288719403) (lf 3288719403)) (lf 696403) (lf 2089087) (lf 105565599039546))))) (node (node (node (node (node (lf 286739) (lf 139650460008506) (lf 286739) (lf 286739)) (node (lf 4228243499) (lf 7969885260326791331908) (lf 4228243499) (lf 4228243499)) (lf 14295916739) (lf 140204310388927)) (node (node (lf 1812111379) (lf 8486529214475047567450) (lf 1812111379) (lf 1812111379)) (lf 11585104751532957909018) (lf 6241869853) (lf 3162439)) (node (node (lf 88521223348365) (lf 7305631310497920057364) (lf 88521223348365) (lf 88521223348365)) (lf 869299194305118368) (lf 107598678076773038304034852) (lf 116558702215196)) (node (node (lf 1351717) (lf 828759099465662500) (lf 1351717) (lf 1351717)) (lf 99135754527527676485877828) (lf 1704112) (lf 7084369465202851627036))) (node (node (node (lf 10000375941) (lf 126458467762266) (lf 10000375941) (lf 10000375941)) (lf 4362477615) (lf 9003002018649834291348) (lf 3195149)) (node (node (lf 10182981046450943836164) (lf 6051198665889813790732) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12953559197) (lf 8523604059) (lf 3359063)) (node (node (lf 6375612447) (lf 972858890352525332) (lf 6375612447) (lf 6375612447)) (lf 1613893) (lf 131407143297191) (lf 1785946)) (node (node (lf 126455515504802) (lf 891813892429758502) (lf 126455515504802) (lf 126455515504802)) (lf 119860593516738) (lf 1728691) (lf 9150485866255372320796))) (node (node (node (lf 94568470126724) (lf 9371954895824997842998) (lf 94568470126724) (lf 94568470126724)) (lf 12550824099) (lf 66526963769429) (lf 3293463)) (node (node (lf 100066162565266) (lf 7231817308207136849932) (lf 100066162565266) (lf 100066162565266)) (lf 106115691405471) (lf 53332555735073) (lf 3162479)) (node (node (lf 14966841503) (lf 936831192845123606) (lf 14966841503) (lf 14966841503)) (lf 1026937276696404100) (lf 16040878251) (lf 139650862661696)) (node (node (lf 102816082665643) (lf 972870984980430890) (lf 102816082665643) (lf 102816082665643)) (lf 5302214727) (lf 974951) (lf 8412535047308448284716))) (node (node (node (lf 3288473613) (lf 8265096218100487585864) (lf 3288473613) (lf 3288473613)) (lf 135802505322647) (lf 122610379350219) (lf 3195179)) (node (node (lf 837756402579759250) (lf 891789699013197836) (lf 837756402579759250) (lf 837756402579759250)) (lf 9371810785588751483038) (lf 1013431976446263456) (lf 3219847)) (node (node (lf 1008911880453079196) (lf 7674737332057157451802) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4899528773) (lf 1958095) (lf 139653010145376)) (node (node (lf 103915460059301) (lf 999907981276201030) (lf 103915460059301) (lf 103915460059301)) (lf 1712209) (lf 1121531563521802424) (lf 9371954890327439704108)))) (node (node (node (node (lf 1335429) (lf 136352327729216) (lf 1335429) (lf 1335429)) (node (lf 7449600047) (lf 7969930297422576746566) (lf 7449600047) (lf 7449600047)) (lf 1744981) (lf 140204243140798)) (node (node (lf 10134659219) (lf 9371981942711529554020) (lf 10134659219) (lf 10134659219)) (lf 105015911276699) (lf 761941) (lf 3162443)) (node (node (lf 103914386137229) (lf 828753600833699860) (lf 103914386137229) (lf 103914386137229)) (lf 1597507) (lf 1099004218327990436) (lf 126454307012636)) (node (node (lf 94569074278532) (lf 891813892295540772) (lf 94569074278532) (lf 94569074278532)) (lf 119311039013061) (lf 1007715) (lf 8486322014807327686684))) (node (node (node (lf 13221666949) (lf 126458870415456) (lf 13221666949) (lf 13221666949)) (lf 12953460911) (lf 5570617367) (lf 3162383)) (node (node (lf 954848892909928580) (lf 828743704692031500) (lf 954848892909928580) (lf 954848892909928580)) (lf 35738356244535) (lf 140202833862815) (lf 3440987)) (node (node (lf 4228112407) (lf 7010456384819777716246) (lf 4228112407) (lf 4228112407)) (lf 6778691653) (lf 1108012517094375590) (lf 2031736)) (node (node (lf 319525) (lf 999900283486847014) (lf 319525) (lf 319525)) (lf 6241787973) (lf 958549) (lf 8412697168098940895260))) (node (node (node (lf 647215) (lf 8265006138411358617658) (lf 647215) (lf 647215)) (lf 34638307581975) (lf 136904298930389) (lf 3244315)) (node (node (lf 10404368998033204142098) (lf 7010483400919983849484) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200686117047) (lf 12986944728738600452128) (lf 3342703)) (node (node (lf 10625612834976808796176) (lf 7231844337501482516506) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 12027736546106405347394) (lf 15973761194) (lf 126457259802696)) (node (node (lf 11745452195) (lf 855780693203468336) (lf 11745452195) (lf 11745452195)) (lf 7449731143) (lf 17114783975) (lf 8486340038001930223660))) (node (node (node (lf 663569) (lf 8486529204579442917448) (lf 663569) (lf 663569)) (lf 9076626847213796245654) (lf 122610245066955) (lf 3359031)) (node (node (lf 981886983952621714) (lf 5903633724897170210836) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356162593) (lf 15504023779) (lf 3441021)) (node (node (lf 1335331) (lf 6494001599448057430048) (lf 1335331) (lf 1335331)) (lf 57730333745223) (lf 16040911023) (lf 100066027552796)) (node (node (lf 97318390243469) (lf 114361558171728) (lf 97318390243469) (lf 97318390243469)) (lf 14027448521) (lf 1007707) (lf 9372062976718496792620)))) (node (node (node (node (lf 1597603) (lf 136352864600136) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 972886378143219782) (lf 16040468655) (lf 16040468655)) (lf 119311307530437) (lf 3547567)) (node (node (lf 10403111059) (lf 134702523793446) (lf 10403111059) (lf 10403111059)) (lf 855787295844221082) (lf 14832853149) (lf 3490125)) (node (node (lf 8117414157133615939732) (lf 891813891221798932) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 13356277955) (lf 61029942616103) (lf 125355869110316)) (node (node (lf 1026915284114751620) (lf 828755801064947750) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 118761216090310) (lf 2023669) (lf 7822257242551085383708))) (node (node (node (lf 3020136461) (lf 136354877866086) (lf 3020136461) (lf 3020136461)) (lf 12953460881) (lf 1777753) (lf 3293455)) (node (node (lf 116558702747780) (lf 7453151215494289850380) (lf 116558702747780) (lf 116558702747780)) (lf 69823350956079) (lf 1144037465621479582) (lf 3490145)) (node (node (lf 10805829783) (lf 828753600967917590) (lf 10805829783) (lf 10805829783)) (lf 117111478853765) (lf 57731273498697) (lf 109963377180726)) (node (node (lf 401445) (lf 855775195645329446) (lf 401445) (lf 401445)) (lf 7315529741) (lf 2023543) (lf 105564659515436))) (node (node (node (lf 1695889) (lf 9150593969139103825978) (lf 1695889) (lf 1695889)) (lf 105015777091751) (lf 123159866671304) (lf 3391773)) (node (node (lf 120407194837147) (lf 6493992581253686394892) (lf 120407194837147) (lf 120407194837147)) (lf 105015911309471) (lf 123710025179297) (lf 3375481)) (node (node (lf 123705863954589) (lf 828753601236353050) (lf 123705863954589) (lf 123705863954589)) (lf 1035941177416278210) (lf 7315693613) (lf 123159530176596)) (node (node (lf 1417261) (lf 972881985465417790) (lf 1417261) (lf 1417261)) (lf 14966989007) (lf 2039929) (lf 8486403088396713525292))) (node (node (node (lf 11879456909) (lf 8265123246295321624660) (lf 11879456909) (lf 11879456909)) (lf 12886417590) (lf 999920078253867210) (lf 3277119)) (node (node (lf 15944730714125) (lf 828747003763834900) (lf 15944730714125) (lf 15944730714125)) (lf 106115691421881) (lf 1892579) (lf 3383707)) (node (node (lf 11476967587) (lf 972878685319921696) (lf 11476967587) (lf 11476967587)) (lf 57729796874309) (lf 16040911055) (lf 116558702215196)) (node (node (lf 846771849111306380) (lf 122058139566174) (lf 846771849111306380) (lf 846771849111306380)) (lf 15101206673) (lf 1711434936395595868) (lf 116560447045686)))) (node (node (node (node (lf 303109) (lf 126458065109076) (lf 303109) (lf 303109)) (node (lf 12819226791) (lf 999917871512141912) (lf 12819226791) (lf 12819226791)) (lf 119311307415701) (lf 3227913)) (node (node (lf 14161240211) (lf 12349038696) (lf 14161240211) (lf 14161240211)) (lf 12953559227) (lf 1826911) (lf 3342673)) (node (node (lf 1302559) (lf 855765300040679444) (lf 1302559) (lf 1302559)) (lf 13624729795) (lf 108203214755541699262988326) (lf 1523770)) (node (node (lf 10847144912193109418018) (lf 8191147093527231856678) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1486237360290619458) (lf 2023635) (lf 9371783744745506291740))) (node (node (node (lf 774704907479523460) (lf 8264979114614571089974) (lf 774704907479523460) (lf 774704907479523460)) (lf 3959840787) (lf 6510288969) (lf 3227925)) (node (node (lf 100066162565266) (lf 666609717644263436) (lf 100066162565266) (lf 100066162565266)) (lf 96114251527134608588390430) (lf 1843297) (lf 3424613)) (node (node (lf 12819095707) (lf 101165136936982) (lf 12819095707) (lf 12819095707)) (lf 954873085387358340) (lf 8121032805) (lf 116560715481146)) (node (node (lf 32438613270563) (lf 936839988938145830) (lf 32438613270563) (lf 32438613270563)) (lf 5436465227) (lf 8121147447) (lf 123156845821996))) (node (node (node (lf 113261375897744) (lf 9371900858127027437632) (lf 113261375897744) (lf 113261375897744)) (lf 105015642841255) (lf 1794139) (lf 3277089)) (node (node (lf 102815008776339) (lf 747674510937079820) (lf 102815008776339) (lf 102815008776339)) (lf 140200551833759) (lf 123709622460577) (lf 3473785)) (node (node (lf 123708011454621) (lf 891813891624452122) (lf 123708011454621) (lf 123708011454621)) (lf 1646665) (lf 1648378493358686254) (lf 139652204838996)) (node (node (lf 26941055082509) (lf 999906881764573252) (lf 26941055082509) (lf 26941055082509)) (lf 16040714443) (lf 1693419988130267224) (lf 8412670155297269645356))) (node (node (node (lf 14027202705) (lf 9371972926716181774420) (lf 14027202705) (lf 14027202705)) (lf 16644571321) (lf 1810525) (lf 3408193)) (node (node (lf 88521223397517) (lf 7969687075554907602964) (lf 88521223397517) (lf 88521223397517)) (lf 106115557171377) (lf 59930430971973) (lf 1277980)) (node (node (lf 12013854883) (lf 936836690403262496) (lf 12013854883) (lf 12013854883)) (lf 7047028805) (lf 1949904) (lf 126454307012636)) (node (node (lf 3288719399) (lf 891817186803892286) (lf 3288719399) (lf 3288719399)) (lf 6107603027) (lf 69826438225983) (lf 116560715481146))))))
set_option maxRecDepth 524288 in
private def p19044 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd7258dc02900812c1652b8196896f0f8c25b4af587e6161a572c60904460ba2354c075008516563548594955f00a403c80408def01e402146f38876029a18ec31d063616a2378c12d0c5d042e085810d0bf51bbe2fb86b709951bb603e83f88dd7023c06046e5804e041c59342718052010a134c2690b4209c236ac5ed155d1b461e18af48d9f021c57242e58bda0b92366c12316351b2e1e08b048b8b17b42e246c7805a02da2f5c5b10bd511962f78464882b16bc20a45db8b56176a300c5ed0c010a162f88284851317c414442878be20a1a2efc5ab0bbd104e2d784128c0717b430145078b5a141a281c5ad0a0514162d685048d731bb437546938dda1a4a32bc6ed0cad18fe36a863e8c5f1b94317400b8dca002a347c6e50d8d1a16372868e8d071a1434146b78d721ada354c6b90d511a9635c86a48d2f1ae434b46958da21a52346c6d10d191b0636886c08d8b1bdc362467b8cf61b3a34fc67b0d3d1ac635886cc8cbf1b2c32f45f78de617da375c6eb0bed1b4e37885f68c271bbc2fb45958da61652005c61300152cd6141812b040e0af254fc08d153d2cb60908b2c8c0b17b43024b338b96178a2f4c5b10bd114362d9850c884716d421145118b661442287c5b30a1d109e2da8426884316d421044258b6a10922f2c5b10bc9179e2d885e69663172c5374a55863e2952597c22315752cb604380f301992cae27c801896530a940f94115826e0312089c1150bf2044a570c12b049e2b82526c4d914992c9e03a8040964b04ec26b81649647135c0b34b2189ae2c7e09d84ba963b159430846798d6219e2348c67b0d21192e372864a9637021405d4b1982821e1258bc09100312c5609b805e8c6b005c1a240518c6a01423cac07f07aa017a3c2c07f07ae017a321c785056a1e52319c0510c661b543218afd01752c4e177814e96231a1c30d4ad395a6054a587c315073d2c3603f8b0b8422017a584c23500bd2c1e109805e8c6f014431b86b10d9a1582582c36d069d2c0e1c683f88c7318e40284b0185da08e257fc2af029d2bf612681a4948b1314522462f8c5e014257dc317083e0cfa57cc23306112bde010837f00652bd626283ec8cef1b2c33b4a9980a22a640a9466b8d6219aa579c08f15e305140604aef811e2baa576c17703e92bae09b80c08d1719ec3454ae982ee063a318c63100a1291602883ed148a18ba573c2170afd2b9600e806b01e600cc31e80a4954705d455140bf828602fa571c063007200cc30f862895c3023405d4adf8506070256ec27f04d92b6e09f8ad9842a0b9a560c5ab15812b5e15982f08ceb1bb433a4ad580d6048c0a780bb15a72a9c32e4ad187aa2b3e18b83548c5b19ac358862c959b01dc0f78238807f01dc0f7803e8d031b6c3404acb84260692564c5db158f17dc36c86ed0dd52b1604780c29587084c5454ac18b72176a356c6ed0d591b762ad85808db71b7436d4abf8c6e014255ec3f309d11a8637686a094f70bc4339ca7b0ce518162e184a50c091bd629a8a348dcf1bdc37a8a808c7b18f4373861c95770f6402f4ab987ca12e2332c6e50cc92ade0b9851d033d2ad632e861f8daa187a559c6f70ce52ac602d82ea8c4f1b9c3134aaf8c32181201fc029007d199e3738666955b057c1864aab8c660142344c6d50d112aa61e9805e954b2a940284aa78daa190a552c6350c8a02ea320c6e50c812a3e0288a8f0c352a8e10f825703491946365865095430e241a04a9f825202ea326c6e70c991a1e3728686953b0bf41734a9b8cb2054254cca8f0cb12a5e0298238952b023c05f4a938c821b9430d46638cb61856373863c8333185433141918322003c0cc4a91812e03ba547c6e50c5d2a3610f8a8b82ea0692544c49f09c92a1e18b8358950b0044517c017031d1ba630186198dea186437485f685cb16e451742e385ca016417146718ad6183230bc6170ce106060bf81810b51178e2d884510bc52a0e2da85fa950316e453b4a7f8b9a16c413a85e694fb295c00c4a7b8c3219f22e2c5c50c0919be37b866e94f3132c35086ed0d6529de2f6860494eb0f9c2bf45dd8b561772351c6dd0d4529ce2e4860c94e301ec11c4a6f8b62178a536c15f09d11a9e37b86a694d708dc117805e94d30a9c2fd4a678436075235ac4cb0db61b7435a450b8b66142a532c5af08760ff42094a63801a005419f4a6182ee079c0ea42c985920a5a521c31f1485297e04780ac94bb0a8414d4a5b80a6015c25a4a59854a17ea322c6cb0c891afe2fb86bf0dba1bba52bc17902f616a252ac3db06a9294e2e484b294a315fc2c38217149f0f9402f4a4d87ae292e09d84b48bd3172c2f444cf8946133a0b6c08f015d059e0b6805302cd17ae22985ea949316c42f54a478b6217242f34a458dca1a62521c3db074d290626e85fa947f134c2fd4a3d863228e251dc3d5071212de18b8356896712dc02d84b294730f4c1d3467f8bee0bc437586ed0cfd1aae15485fa88c7118c2fb86ab0dee1ba251bc17d03a928d62d585db0a0a28ce36c86bd8dda1af2518c5a70b3e04f409f826c945f176c3018a2d8dae28ae37b86f49453027c074444b8b56150c22585de944f16ac2df85dc880f101c2048018944b17c411d82af0509288e0be82190359100624085ef094210042314a21887e0fac1c345d98b5617621c3c34d070d) (ReplayFast.packedGroup 6 0x70263fc5390312155c5e94c7d842606aa63dc013001a06524a9c255035112e603c8044833f0f940a38609097105ce0b9819e91ab00b405a47db8ab21f6a465c8cb11aa254a63cc4990845121e2478755090e1c1a63bc5d309de14a20c9c177032531d62498c73880a11e205bc141016d31c61ee8473097131be3b681890ef931b624d86aa98d705d40d64c69839a07ca633c213034d30962aa8502890716ec2768c250bb50ffe24183ff082531963008a2d0bb92e1626a8b8498c7158c2964c6183c608e262fc47301d10a2e1458a6098bb063c2874a1b8ac20bec50d48cb81f203cc4654c5b8b3e169c1394a05940a0de41bf8a1298b3103c0534c57893617ea50dc5fd05d1282601180f7014d281650283831411285e07f80409233245c1b68918941f286c5074a07942e281c1c28a08942f0df41bf8a1698ab0d9c1b983711419286e1b8837306da286a373c6e71581314e0918152941f283c1c08383142d283e50783851425314636c86a10829313e239865292a313bc286453189da140a296c5310b3a14b24a4c1231291234e0f6818e919323244a880f711a5232607c80f3119131362d985fa989716e43004c4985662a02623c2a305cd30462ab8c10988b0a94119830c98870a9c61b4c418b9a09d42f24c3f87fa104a588c311162130f60b582a702c930ee2fd849d067d25be0da81bb12dd30e614f8308986f125c2fd4c35922a06d44864987836206bc4c34c3389de14ba2a5c5490a9614a2618c13d018130be24b811c92eb02cc056849d08410d5e1f1835692e725d40d88972985b016c02b816a95bf15dc335c4f70a51194e18c83a68383174430640038506076c00180cd0002001c0e040038ca61944335862b15be000c01c4c2b88c2034a0e0c1fd038130a60988abe8cf711cc521419f840a067a336c1c30cda19ec2af4c27820602da5eac29f17a9309636c86bd0a05308e14f85fa984315ac2e7860a877315641dc4c1f8936139260ec5d1059e183a60dc13917c930662dc85d896df2dbc08b4bc989e22d3c5e4854c982f13bc28546978a6e13b42aa850307721a5c3614bc78a1a142c0188bc68da713c40e4854e8d2b156401b86d30d2a0eea60ac33106720062023c02b008d304e4d28367134d19c62e78670982306242834c0f8b921792605c6a508252a0e24e894d854e2a0a482c5630b01240e48188f701ea22ba477c44d084123b647688a101ea23ba467c48b0c251b0636986c10a0523164628c0b120a03dc46748c5918a253230bc6170dc517de2fb8412981b15942c148f98d7a1ae42c78504918b23e407c88c4981703cc07a88b091ab03dc46a4c09843205f40d34a9395ee2a4c05d4c07842630120c1c183030a16a2602c175034d300e37b82a90081300603d830304712ffe1e4862e97fb06ec4d84bfb80ee07940214bf980f62fde09c805e97eb01ec5f9c13b00bd2fc610881e117df05dc0ea46e78dce1b5a519ca330bb52fb61d58beb875222ca513cac7144d2fa603e8075117107060ed81c08c5b00b405941c1807218b40e04be7825202340664b37804a2cda5f2c21b00bd2f8e51e88b68c7b0df4208863d00652f86042808d114518f631e80a697bf00c400c4bdd8ba616a20ecc1fd02e207640e14bdb879e14541a740c7827a025c063434787b60d1a5ecc13f0522086c1704bd780ee010a5eac2c304820a525e9c4ed0a091bf635b86fc8d471a8c37d4bd1893217ea5e7c499084102de04880e6816302dc00680b0979b168c2854bcb880a10825e4c21d14c10d1e18f8356867b0cf40088346978f0c6419f45f78d4a17da5e2c495080a108a2c9c6a10d7a140c2c98412978710142124bc185660a2218dc5a30a1a142c018831b067d2efe0e68a5c977b127c23c4bbb854617ea5dcc4f10a992ede1568296976b1acc2654bb3866a142a232c4a308c92ec635286e10bb92ebe2dc85dc975b086c1734bab81561092584c4f509e600622b9c40508ed08b61168b0882bb15cc02f415782ba055c02f4ba9839a153a5d3c4f10a192e960e68294974708cc2c14ba18aca18325cfcac70bb92e761eb83f700bd2e6e006818e97330c5c1c58354972f00ac02042c185060b025cac5b303292e4e27b854c857b08041778abf0cf20af25c8c49b02392c460108367069e2c440194a29827a025c073447188e228a25c7c5a914ae00642798196971b04bc12780ba9717024409a80fd01cd2e260f685fa970f00ac0214b2b89f62caa5c2c45f09692e0e1eb84ba970312742fd4301860217ea5bfc21500f60bf411c4b7d878618ba5bdc14300bd2de626c816a96ef0bfc2fd4b75870200cc5b9c6230d3e0fb25b8c145018d2dbe013804296db15ec3054b6b89e2142a5b4c5650aa12d7e17382e905462d7a5b3c20915552d9602e83f8838b0a0c103864b0cca2d8400381c496c7009c0204b5980ee00a45ac4b61850604ac0664b5f84820a6a5aec2c700bd2d6e10a81470f092d660f78042949f051c5274b578ace017a5aac031067d2cbe0a18b2e96a70c741a14a4f8446293a5a8c3e106b52d3e2788552969b050c3754b4b862e2d261f08354968f192c06746f38c3e18fc379803295f700bc57d4b45802e06525a1c4c902a12d061ea83f8967f043c2fd4b3d80f204440204b3b802e0d0259cc5b10bf52a6e3178a9a966f10440534b27862e)) (q (ReplayFast.packedGroup 6 0x13c45dc855302ee1f3a4dac9b5036227320f7c5b30552315c01d882103de144266fc8210a2133764eb89f10bfe27d2632c0d708f1036606c8cdc8faf14ec3eb41ef83de224261dc5d30d4728b42d444158d461052339c01d00650a2615982290ce60a224c3cc3b130e260a628c44119bd312e2028c4a90a72174159885297af09bc50ec09b0b512086015882117ae31423f5c5430fd5286650c836d1439314641086f70b0d1fae29e87ea8f9f154c2b481d48f9713c42a98ae90a191f263e487cf14421f2a516c24314591bde01586f6987706dc6834b5f96be153a516c2450031273e1eb83f8904320840f7803b055216cc62b88919122161a4dbc9cf036226da4cfc1b50376267a4e5c221034d22461fc83d90b0122262dc8a2c90cf16e4632482180560aa42d9850d09e630ea194c56316be072c0e480d509e20ca4285850d17e220842c3838f14de2924414c5cd04ed208641081a704fe32c2410c1a704fe205e4e581b113610ca62d982a918ae159c5af80d509e20ca459c8ba7093a2fc40f4850b0b0e298c22ac3f900a601f4077862d02250ca62d982a917020ca2225c49d080e00640548422865316cc1548c570ace158c5af81cb03920354278850b0a1a07a40d3845510ce1ad45f88a63064e2704225858707f2014c03e80ef0226028c44486b51062208441488171a160ca2444c5b918a1112e22588750a7a2242225c2f108960ffc29d888888971a943708833089620624e0c9c10362274a628c5dd18a20bc2685c4a7105127264eb89c905de25da684c2b305091d0615787408ec312942538760887f10e421f4d07930e2662426c02f0165210642682bb1081024e04980950b513416122826a9a0704e41734cb1837606d44cc4ca581de044a625c49708ed2d7e15484f10b66154c1ef850b063230dc1d3429b881a11e214cc27f19d9035615484f1039a153c06a8c4b01ba125c14d8299044618240a38b5e989713c40e6854f0aa60f7c65883a696bb329462540d5839a13c42a9854f07be0734154875f058a0a6406a856900bd0b161628b5c8ebf0aa401d823103e91d163af843b0ea51d0e3a2843b0e851d5621e87548ea31d443ae485b8886216a3a8c43b0ea134062cf842099ff09fc1344cfd84ee179267dc5cb198d33e61958541182133de24e842292e716ac4b94cf594d60c32679c56b184216045ad857e99e30cac2414cef87ba12d2674c50b0062063a21fc43f0e91333e21d874c945b177451686029933016c1fc4a798136030a359c5ab1931111635986f9199d0ca619483eb088a29e41ff4ccf8b8612946674c97982a142a517ca2f067d2996674847a90ef0ca453246b5891e21da354c6b50bb9046e08b86a902352f760078017067d21de245848510ed21a62d984ef17b90bc629d854310d108a611482f090db091c14a486790ce325c220875c90cf219c21e886c90cf21ec221886690db10ec436484b8b7216fc2dd884a99db03041344ceb88ba1082674c3dd0975339e21f872299cb12844154ce388821ca266ec2a319ba0a5c09c8116958f16ac5634ce1848e0a5a66fc4430e99091e12382490031337608b811b00ea05aa66dc5470b511ab6053866302a10ee61f583b88803128435684008a5f14bc2958cd987c60d5207dc48d01f5335e2ab8482944f084c2c044658b421192424c5ab144e212266ac5ab173d2186245848510c12ede24a840508422f1418c802f06812a0652a852c8efb090416a82948ef7122c248877a8df712443be46af892a1014018802d0849119625186af0df6119454080c9176d334e120829c99a3155c35c4c0b98161b0a667c60114ea132a666c32f0b25332e25286008deb13b42dd86f4905f111c4174ae795ce161a664c2410ba609ba2fbc5af0bed17262e4860a998f114c5374c95892e0a8c64a4cc592a214b42c28c771585317600b801118b9330e2bf8581042601fc11c4cc187e615fa65fc29f04820b0c14b4c5d864a0c6462e4cbd891e124424587a894eb156c53a4cab87a632aa65dc40d01ca11e265cc5550905141635f8504996f101c2108423063202a400c4bb58dfa132a174c05b05d12c5e210842306322c5a5c5cb8b09c525ce2de89728d5b1ab45da4cb58d4a1b0a659c32519630c642854caf830a05dc2864ca5994a1bea656c13d012e03a2650c5ed19411fd640482b50fe932ae1ef8582995308c40fc4ca7865a2992652c6db1581328e09a805e99431ae436c8ac0983317b435c86d91831327e36c85d881f7053407d4c9d871a14b264dc091016905a609a8168993317b42dc8b9e958f2b1c2ef47fb8b7216fc3fd4c97888a111c40b497388822e7a001c20100051a562488694890714d4241496f92de25ca34bc32b0d2d315603581508583081c1604a09810e2822503cc55140d30ae0968c2a97f308545fc446589021192368c0730da132261e5839e961f0f1c5874ab784122ada571c01b15c50b962d582e4899f120426748ef893223ba4a9c495191105fe0bf895298e305046384c5f8282317a618c09718612b960a38ae4980701e460142c9853e0b22145c21b051511c60a08470967b009c59e4a37843228da64ac0dd053711e42d3829a99270f94648c21d00bd323e1f08b98991b11342704c8b82be307a644c0dd18e5321e120826a990b113c5984c83889a10145e74c81859e) (ReplayFast.packedGroup 6 0x13a422782bf14b200dc38c42bf82961264274841f089e139464785b51232308c2fd8a59057e03c40a5814101d619f438d42bf81f203d4032803502960bb447d88fd11ee0f0417f82f711ea2314100812500a219dc44182be9a33039c68ac00d1a290a1e11d82869233346407c814b093213a420f843709ca323c24f85b510ce156c2c18b77123134660a5849909d211342da8d1794b200dc3dc4c958a12325238dc0370e35345600a834095a7048c56980ba9a171ca42528730968701cc5a14cf382fa08640d24cdf87b60c7c1ae4cd18e8e1d9c0a687129957124c2558478995308840d54ca581f203d448d80b712c118d60188635032d3256018819698eb00c429781a1031d31a61ee83a698ab13dc2954c4b9956159c2a64c2d874a11da5e5c5ab0922328257cc2a515f12eee0188d1c8fdf10f43f78bae974b11844ab4a9d82722a725cfc01d010e03cc0358253819e094c0194b8f8432017a5afc38916952a260438121019d06160ea81850a9929de261812718a9288604b8c5e8c7b007431e49cf89aa273a50fc07907a6010400883a6942b13c42a74a0b8aca16024b9c5650a9d23e624a8c7291c713dc5d44883849a09ea43bc5a10b3e11e42fc82968867122c35c4403810a100c21948758be225ca430c23b04a1216e035814f10632ad4019480d86ce282a404c431135d201611985808fdf1b643f6c6a1187d1fae1508ba48fcf0cd460b47d98a4e272a160c12b05811f4e1508c6881b7125c06d47d1892a2f2a15ec12505791f261bc802100651bf62d68cd08997132c37e8a768f8716b447c467d892619f2399c02f14c602ba377ccf30ce11b7e24788768ae300bc19f415d8ae20572346c21717e90b4616982d100bd19f625584e4899b053424684cc8c0700ec65445258a9e28dc29944f3943e0dcc50a425984b216a222ac56f0b090ed62cf85a101410e8627983330a15019e43a843b1105000e0338002865316942ce826c84a7193430e41ef8a4a16a206cc2b30e65035606a849d0b661aac06c41cf89ea062c28640d581b20aa42d985fb04a603640f780d5092e126c30184f116be0ed40e7832907422fc400a84550b05180e2888a63109a180c32981ce8c07016c6168ca481ab035406c450f89ea14321dac49716be073c5f88d18839f0ca45dc4157894a1bba084c10308f503660ab80d9086e34842d983b518ae143c5e28bcb005e040c084833318ea13a425684f108962e740e785690a9d143e28781568bbf10f442d43b59a4234c2144c2f108921c8a0abc0d902ae20ec220883282af055c12987d318a203620abcd21177503660ab85b301b20a2469f438790ce1cc2144c2a318ad055e0ab8b6b064e20ec0ab829b1a7207bc12980d902ae16cc62b82a309e2142c2ef86df0d1a1b642d5833306b21c6c2ac88391032201c2f883870d71055e69c825301b2143c2d98c570546055c27887c3106e201440785c10566342c33e8a2b0c0629dc2ad849f0a9e31d40de80c90511055e278850b01b216cc62b82a31a72348428784f106762e9c6838ae90746153c2ad856902ae219c1fb849f00be035c63a4387870e0d341da827f11c5143e2d98c57054613c43e8850c82af156c2b4886702ae2a221dcc48f0f7503661298d390772348460b833b066613bc2b18d3f0faa03645dc4401890210021dccd3909e20ee43e4850e87730ee469c8d21064e0cec5dd87eb10761f6420284f10b6614345cd8ce9171e16dc41985ab0ab2122c5cf85f1100d1f663f78d3d0fce1fb43ec85df0dbe1a3451047eb9a720cec2788d2b0a190ee669c83b9182e2544277833b15d21f562b1854e87730ee41298d2117761f4e4078831100a0acc685867d145618121dcc3b909e2143c69c87c99a421f4a1dccd211a722eec1dc833b09e21434574854f0ab6219c44482b3094a200a1dcc32704a6348469c87c9175e1b6436d85ab0bda0ee41cd8bb90ab6219c24f8c4b10c2156430943b9901a1a4c404848b07711f2627887c90a1e1f4e5dd8cdf0fa3345c5f88d148f931fac5d786df0d1a13c4193833b0fa214345748d2b0a9e156c4338889093e325415987c881b3074c123844b1a3a107c06c47d18fa21f5451087d29a7f13c44a885631a0e153c51b8a8090f7123c245887a977716cc5dd4d3d8a861f623f5c7eb0fad34ee15982869a7313c45e387ca8537150c40c40db81b60a6a691c05d1a4534de10882170a9d34d627889510ac634ce5f8854e9a6316cc2fd82a31a1d34be10881d49933014c64c47cb89e2143468f87ca9a5b016454b4d2b95d2345a694cae91a4f13c468f4d2380ae08e2129c5b3054e315c15385b317020a9c2d982530bf534566838d231a29343e6938ba699d316940bc8ce884a7094c0ad8d0f1a41348e2b38cab1771094e15385b31a4608cc622830909e209ec12c8253063616a2693c4f1178e341a692c13f01dd348e5d38b9b0c5a2e9c5cd8d23092e0a9c0f7811301de04fc1848bf11a2d2e6e0098b9a9a470a9c6908233188a0c24161827a9a4313c424b8ba71a2e2ba468fc0310a15347618c80189a370c6468cccab074d30662d58c189a2f13c42a785530ace345662e83a69a2708cc0fc4d1184f63112687c233112133ae19183a699bf10146754821843e069a0f7c1ef1042337c014818f09ea142a686c2b305e5342e11487c29a0f))) (q (q (ReplayFast.packedGroup 6 0x108621081bb120110864c58989075a235a20dc84510aa0abc42f418187d205fc2e4862509aa29240c0882887d305fc2e483e90842106a1f4c3d714de23c464c83e8884305fc2e48625089e17240bf86250b3a18a45ce84ad0b9a167c2fc85b1084228f42a6862b184629643e588610f9d18ae13b8a488c5334dc2b485808c4b0f5c64c84ba883716c42fd88ff0932294a0e2c8c50e7a0aec39b4181854e02c20bfc7230afe158c5a8818106e615fc2b18b5103020db42bf856715ce161c2b18b51141e20345fa897f13de07145288a4f023e05140a08a01128e25ac314862511d200ac20d8acd132a06bc0bf89be8c4b0234035801b01ea189401c81d716022b52314c24d049e245c4df4625811a18a4312862b154e192c32f8a9f15fe03320e2c5870afe158c5a88a0f0ace20342e48053046a0712406c57f0ac62d440c0837306da20320c0c57f0ace161c5078a050b92060411681c587d207140188ba706790fa622784ba838b0cf45178ba6830307145098a05141e15fc2b18ae70b0e05140a3813b028225144b489e902fe26f41f481af0062264a0bfc5b102fe105c0c043e980de047c4ff897d011a082c127892115c22a944738aa707d203d447b492180a6106c56681af1325106e57c8042838b07145074343978e0cf20e2c57f15ce161c2b185b1140a0e0c0e285fb08360d0a469c467057d07162bf856715ce161c5fa838312f628142e485f912b2234c207841f082e12ec2598921028a051c0a0801d128627f423d8967010a152407989c5014e071431d48d3867a2e9c0188bdd0b0e234c5d349598afe2b9c2c38383140a158c2278343836a26ec0bfcc07174e05fc0d6800f002e0d0a0bfc5b10b9a17940d3817f001e2d4a46fc3731421232e46588de92ab113455e494f866a2f34477490d836a06ec486494d8b42169429448cd836a06ec0dc898091932324466494b897624ce249847a926303d40a8456b8b9e15ac33546b9839a0a843e981f700ee0102246c48d0d7116ee2dd872c925f11cc525492d905a06243df4929839a2f52491c4ed0d811f2603787c8923f1a342bf491d87ea161a2b7c56f0b011d9e3b08ce50ecd24662e982728b9315942bf85c90b01245e6548c7d0b0107e601d81f88cff17c433f49158b6a0aa45c0491384d609bc0a18bd70181242e2c98c9e90c3003c59d468d87ca1a3230bc2bb0b7e14ec4308617158121860ce8860921316cc0854907920e06c40d7898c920f26140db89a0920306c44c248ff8b6a12542fd45c98b922d6c53946ad810a048c35648f78cba0542461c02f08410a1615d823b050916be2d787248fab13dc3ea47f991ee1fe446148fd8122025423c48fb8ac62e4a47bc0f9118523d651282af14f523ce1958c2491e3113c53748d191d60eb450648c7918e03dc07988d0918f231c07c894e919b233445a48df917623fc07a8908919b241c07a88fa9187233407988c28ff303dc4a547b58ff206243da48838362237a0d5c01f006506060d581a704ba0602028c0510e361bfa42dc01b00711c6e24c894c88e313c42384719811a033a238cd370f09102615381188307060c0ea434b87ba313a17bc45f057f0f7432940b78246216a028c14b01e203d407c82bf08120d7c05b8ad100a20bdc4414051857e10241af80b715a2014407a80f909aa11c407c8c3106be2b441a5871906e606ec48b82fb12251c66494843112450d2e478837311e50bde24c834a816f12642da8c2309320afc20480f100a2052c20f84e3016e1c6417b8b5f0e3520c60c18a668e3703d438d837112bd1c6624c814b083e138c07880b70b6a0afc204835f01ea0144185830d15a21c644ad883103622a8c4ac430b85f217ea028c409057e052c24c8051060e0a7c185841f09c603c405b841f06be03d4568871912bd0c2e15f840906be03e407a8ad1061611c647d837312010c2e078814b09320c2c1a5c4e308e2108a185c14b00ca0afc204835f15a203e40288307053e0a9418580f105da126425f841709aa23dc47e891501ce03b402c811f08ee054c18c8659068215f400788f50a9e13dc0d3890b122e0d2c317491586be345247ec2bf08120d7c0a5805106160c1c152829f11ee23f2485c20b040e242a47ec4f10afa153a47bc21117e207540078017174e0d02028c4990b6a2ddc24c814b00a2138c25f82bf0812107c1af8ad101f20bb447a88f7124606ec48948f7824a01941b98929122a0f341008a9891eb24741b9891e80a310241af82bf01f203d4078849909aa01442118ad108e2220e47d837111fd01460a585b5093203c45bb8309053e02dc078814b0b6a126415f840901ea2ddc184802f054a135417684bf110602b45cd850d00a213bc51d4051811e0142441c02f06be0d0400a80ac8e330dc41b9896c80a3019438c812302a6197c418842d069625944ae820100a120c64aa81b712b51c664998371126119de1c48ad0881312640a58409083e138c01780f100ca0bb425f85b5184602dc2fd88310cee1c62418c0f114bd1c6617680f501e2019433e86210cbe054c092871912591c6e0788ca48e330bdc52f892e8cfb006c01946778036048c4188152881312642da840918f2113468b44098296019407c80f1006a0bb424c84bf082e10242718471003600cc310865f18a6054c476811f01810afe0a584990b6a) (ReplayFast.packedGroup 6 0x148428988a1025222d40028015001a004c04f8893157e18e433c868b03fe10c445e83e500be08141b5834f062a22dc16085fd097a103461d81a485830b044224359876a253429485a3014105ce0b98906833308540d9417382e609340098acb003d05ce02788a1002a05cc1f083db07aa22f445b88b9085622ec0cc835907162faa0ccc17307c222f402788a1077a04c41ea88b900de001431c869f157e1ac41f188c10a2622fc1c183ed094a15820b9c9031152007c009809f02e6084c2a34173809e2284041857b042e084c10a8211118222a445888ab117e145c0b981990c8e2e322bdc04f11420014041809f00be018403d88a502462a922a3c6491182149c0d341ff80262bf20d4c24d035106ce0d888ac809f07fc02788ad0426241a027c1b3115222bc12d804e87b3144c66f41ff83fe241a106c09f00c201bc02f83d9117107fe42181fe809f027c062400583f6004c002804f0349081645c807f11d9013e10688c1040a22d4002809f112609142a385750aee013c04d840d114212f44804547800a07ec118c013034d083600281fb00260694107820d11610816002820511e2001400a820f11d22302106c83f0009081600281fb03ff004c0d241ef88622282027c52103dd001645482051156082c45882310522151c10688c1013e001445e8609119a103425e400591520814455820d1182152445b820b116208c414888a3050207fc456854717f222940278083002a1184615864f0caa187c348839f000a0c5445a8cd906be2482118c8a903fe22b404f81fb0a8e082c458805f040a22ac10688c1002a004c4498a6704620b845d682450c12181c2ba88bd01361b7c45084311169151e454885f1172081445581ff115a082c458820d1182012c0fd8083013e224c1f288bd0af623441758a9d05ce093412288a505da0bec2a384c517ae099c56988a091a3083446083df116e0f8c45a831507ca22f410288ab041622c4027808305020a44451846118561954348839e8af708342bd88c090bf0834460809f07b2217a303c60719b51fe6305859d0a991b2e09388d08c930f141e788b90f2a22d200fc8ad037622fa000c12f00de000400f861b0c3e1a1c32080bb0012250c460873d116a0f0436588610a261fe200fc06f00660e0c45f4001825e01bc0028001003e02ec4538649154e301c34585130d9622d429388c112870f141078aaa9283027c0604925842e2aea490c06b0065244610481c2921b2fb445b49079152240e0da88be920310c445e409f917e027c47bc1b5115123c641f88b0813f22fc02c81b90376229c45788ad1516301412d88a1013e229460081e10fa9238647088a68c8b0e3452a409f80d6047c02c8893013e230447681b9114e22bc0ba8a8b180e23dc12e8255049a144c29088b50b520dcc21888bd0282228c5f08a9f1526192432288b30d1618844278033081a0014365834f11720f1c5f1409f813e23b60dd88ac813f01ac47888a3028222f41e888ed023e016444981b9114e22bc0ba8a8b0862301c12e8255116a148c2d4809f109e22cc5478af691ef01642938c0491e323b448088b5079e23c447b4901920223c60ba88f09203023447688f7078a0f2c45c88b711e20c7c08f805b00b22a2c1268a9311660e241aa48f7811a047c02c863291db08241078203115622c445688ed11e306e445348ed95860b5c5f848e98a4e1b7a473c201041e22b4460807f07b22c1a470c1b9117d236e04c8a1c91af0bec57248d187862912466c1470c1215244a584bc918f0a0407880e691070494100862e90c3081c555485f83fe08144568b0d115521561ec860909aa12ea427c31d17bd0c0e18188ae908b1524455484384b622ba336c2090cd920fe12b88ae905322a40d9c1b3117d1fe660488aa8e8f1ac42af47178ab21c5a3a0c7f912051ce606c87410e8d1c46444871081b3036439c481790860aec427480d80d6053a280c2a10a011f6624b8c648f9f1f3c49283ad11711f3e1d983a9116d1e3e1888bda8e87158c2bf473d87c61f64293801706b91cde1e084c906d20fb239ac03106891c3e01780b48e1b01bc5ba46df87c60d7234bc56318a906be3128991035e26c2312c1b50372260a280ca5d027e0a52243c487036a06ec46d4487910623821f4ccb1102d003e2e485b102fe003c51f862481b3036439a436399d2064217fc2b3056a20fa007c17f001e29bc2e484d50c4907ae61a890d036224420e2c09d01cd06064668906801f0fa40bf83d70b92167c2d0859d0b961734312862916a2136426a8b9d028e0504256800f0aa60a7415f83a7002a00446018975022606044658745140e0712007c17f0b92189426a8a490b3a18a41fb800f05fe31820c0ca070e09003e0bf859d0c521724312800f0b9a172c5118b9d095a05040a3814509aa13645a883e907ce060408981eb030e2e9c19e83630dbe121c38687050e1e1a5c46885010a6e26e44a089fb049e1e3a36fc705084310ec3834363867a232c4648363085a23b21b1c8c708220d8c3a441eb82fe1724312859d0c522e740a0818109b2003c08985810a92156c2e685cb1446051c26a85b70bf20fa424f85b103d6298461184210c57232c37f442182261d143a186010df21a8421088c5056a1c72210c7050dbe1c1a0f5cba7067a1082007cc0303d6003c0ea82a30971)) (q (ReplayFast.packedGroup 6 0xa442c1b117f90be61c68884851b0be4146417b82f6325233ec0630cf922961198b28914703cc5444573892a15ca450c13d152101e603c8b968de702143794893893a32da3a8c2a51a251d263a48750910b0f5437643e38a9a154c1f18c9090bf01d45cb485b87122d02427c075142d0c0e2398302908b00b453e478f80ca24c2056c0ad016200bc3e8463783b6216a2ffc13f17c90d961b2878e826704cc2ff863690870fbc2b68353198920fe18b8aa0851b0a3456d482f89160cbc223890a89971294265450f834e301c28748298cee14b2413c2371239067e119819f1a2520961cc8b27072d1b562d686d49027126c536480d891e33323e7c5ab19411ef62d6853709da155435f88f28f2b16d45e84109978a10145db81088f0b1abc58242bd854a0af22bac5751725092e04c824a891b15642464749888610f43a4475d923e161a21fc43f199e1d5a376c4df0dd91d6e5cd88d4816700bc20f8a6301650a0e4cb828313451a46348860e8e7716fc304c5ab159107fe0ff852a84af29ac027419f83222bb40ca41819656154a08cc3e50446051c39d8a4f14d604645ce808082330f941118609033e051c08c873b054e04743ad8cf514d616d40488ab901ba0bac12b862d03011d6e0cf8a690e77088c0a38609033e04641f282e701ba12f2358c12302a1046608c8409188d067e24b849b033d090e2d282450486325a348c307060a1a34306468b81ce03b40a084768cf30cbc40946638aca3202330c37d14ee2ad4490463d9686198c59b4613810e18f22c7c6130b1e140a32cc2a511fd1956668816712ed19262ac85550fc5191e1ef86528c7312b43ec41f7839a0a840fb46339a4e2e9a303c8250f7a31fc413454b91f61f54521854a8af7158c47145618466161a2a3c56916ad149e2c78a348a4320bc3ad451d87ba2fca25ac4a511090bbe177836b8eca10e43ae435980d62a4a181c14119dd0bbe220843d0ead0b064e5854e857b08cc18242718b9a30c4136425d8b3a2eca0e9c1d3182a2daa12dccf3148614b211cc43d07fa0cbc24784128463051c25d420d839a154a102c2a30b6a2e020ffc5a50b3a09aa0dbc22317ed06ce5348238834b01dc13840d980e2083204fc0d90e720ad415d873a809f0a9c184401f80e62df2002c02b1a3900064838005013e0694458820111ce22b445c800103fd001600289070366007c453804f117201fc0db88ac809f013c45a83c3078a22f446085270409013e1e083cf079a22e4460804f1179007e0ba81b300aa069c00f81b300aa027c03f8649117223041e085271169001600289031152069641f8a8d11c1001648381a5115a00140ffcac311c1069600281b7036206944538175115106960d980550362069445440059162240c00288a88353135c0ff4005849a06a4450812f036601843178aab0cb22a9c0028001003d00160d488a1025e06cc0308005013e22e45f4807f114a22b454f82ef057a228c463880c843f05d4427421986be29520d9c8bf037622b445f81b30a2608620d9c005013e224c0da81b91152229c4578b07158605d412e825b077a09540d9884f1166087c58888b4843f22cc1ed83d50f9d08660da81b91152301c453420d84062aaa102c3e106ba0c5c18f890c800322bc126825b04ae228400088b08367228403688ad00de22e404f81b30f2a22d403588a500c208145bc8900840b01b4456806b060622920d9c06d115a084c47b41a9800a25020ccc37317b505ce0938bfe81a701fc492404f813e007c10b8784800b00540b988b501a6228c00283bd079a0f1c45e81a9116d001648381b3117a06640028213115a01b402788a1043e22c409786390d220834317865900ba027c10288a505de04bc25a84bf02a5083606988a302e622d422f8473161e22da102c199000a084c456806d009e228410f88b1025e18e4348805d036622f406988a302e622d421688bb09ae07fc52588b708be2c3a0ccc04f114206cc45e8199000a020c0098633025e22c400982c083ff0f7449741ef87ba06a623983a68333027c030806f00be0f5c45c40d38332034c46081a91152013c450812902e622d40028083013e085c10681ef00be01fc45c83c1115e10c455288bd049a093c46b88b083df034c460804f114205cc45a83e5120106ce0b988b5009e07ba0ccc8ad035220a2069c1a91152013c45081b301a622b40368219049e066445840d3836601740b988b5035222a402788a10252020c04f8211042a22ac4588283049e10c42168ab7043222f445d866100de193445c8b8501a506ce0ff81a9115206cc02788a1035222a410c88af049e22c40b988b5079e04a40028abf0d62081428e809f143508660b988b5079e013c4508129000a020c552420582e622d41e7804f114204a40028083049a2a940ffc173116a013c450809f00c201bc02f88b907ae24020d4c01303fe06a40368c67115906a60ff8359002608c410c821f042622ac45888ad03520812118c1ff04610d660b988b5013e0f3c1e683c1118222f445c82210f0a007a0ffc01303fe087c160c83f034907fe0ff88be840b05cc45a804f114204a40418005085a22ec21888bd157e19e4318864d16c20a0c59a80f1057a0bb459188a483ff22c40648173116a013c04f8359044207fc1de83c1040a017a0ffc04f02e603241ac8221041a) (ReplayFast.packedGroup 6 0x155421943e399be0f8a149c5410eba0a4a291c5470afd13ee16c85d1174111ee2a0844d08970e5c1f08b27073102e605c84098a7e10221fdc53f07f510d62b38a6a881314ec3b443fb8a76223a17ac155054e125c06b82f486a314ec29043498a7e150c4374329916e346447c42f596de1022139c68b012211ea135ca6b0ade017a05cc0b90ba61d0c1358241058632fc5ea82f507ee0fc413942f584d61d0c05c85d305ea3264471856314d6160217acbd5197e0b0c12085d307de0fd4139c273171e038c2a5426b8172174c3ea85630d2e201451b419f854a067a132c5631009068e2e9826b04da068c05e805e848b16d420285a88173158c05c41ff845a161a05cc5d704fe1aa405c81ff0afe174c1f983ef07ea0bd43388349096612ec0d08405092a0514194826d0a5209141a8838d084600620ffc57f03fe1aa405c85d704fe30841fd8265034609341f98359023e04e409f88f9089613ec1c7843489f723e43b3893d13ce10b44f8444b871210d63b3893d13be258c21a8978884f16d42038c3a83ff15fc2e9866b1842175c35483f304fe07fc0d080b906a20e341c4842719c6240a213c44b084d07fe2e981fe86b30fbc1fa805e85af1fb437c40b98d52174c2eb88f701720fbc2b6835311e614a422c82d6817302e424f88f70d52174c2eb824d07f60bbc22c84fb0b4a098c12a825f127619c425d813b02822584046835913da0e5c12a897700e6097c4eb8263127604bc126873d13ea0f141078aa486b3275c49d812f0ce20d64294855b0afa219c4e4886486b325dc49d838906b2277227dc8f70bae116417783fb01721aa429182d704fe226c27d86ef046113ee2e984fa8a4723dc2eb83fb034602e435485d307ea0bd402f814515b90fee2e98696869319c425d814519fd0bd6118814705ba017a05cc8f70d52174c2eb845901720fbc2b6835311e60b5c29440b991fa30842de88f70bae116417786a90ba6144c13f85dd0dae1b8c35386830ac61a5c4fa80b904be275c10789d713e227b41e1858513ea3374112813310ca01cc17a40b981721cf41cb40b98ba6226c16b85a907f627b44f8835f049a14a42c28349017209945fc893b12ee1b4434d8aa70d9a246c049884d07310b5e291839685ab0b5416b48fd8d520fd461085bd11ee175c22c82ef0ba609fc2ee86d70d4e13dc3ea85630d2e152c5c785290712277447e89010b4e097c3ec890399ba1952480c5d30a520d2408f81a31136308412685a907f628c44b080b904ca340c49d8977086b02341ac40b98b7a174c13680b9086923f65d48cc285af0b5c02f48f78ac623da432c53f10c923de66086a89187108c58b48bf828211ea27dc27f04da051445f41f383e613ec0fa481587e2017a354c53f0a862052211c8c3084512062dc848109461aa2212c845084923ce2b683530a591e16202878491e3051c02f48ed8be21bf2474c49d0b4e28b419b8baa91cf10f43ac44a98ba6085410b81fe889702ac225447789520e8c23b4273986209ca435c4f718751e162da87848b8b10f44354287857628ac55985c5093e0a1c06488f88f4f33cc54047a382be013a2bcc7a70f4515de2bb857900bd238e2bb8adf07b62e4a231c56517422c742d0859d08c60a5a470c29f0f2921be29d886e8c1715942bf41859742182c0c288c091b712642028bc5195612ac5c540ad91fa02b2257c4af0c1d1e9e21e87a691ab15945d481cd0b4a16745b48a5d0606182a463c565100920c62b28b1d0c16167c2ce85d108f22f644b9482f8aca12ac46388cd163a167c2e8897317b232aa2c6c48f065e20bc2c5858d18163092292c4f70a49061610d818511aa20c2460cb69118225ca46bc5650383282c0e0857e8ff315942bf8a0b0ff215345ad859d174107062e881c10aeb2d6c305456b8ad6290c2ba48d58b3e33ac2378b6c91a3102c6168018919b124c25585a30b3a11dc2a288c78956182a460c4f918d1118e181854c852317bc23140eb852203aa45fc8db018122f61538aac917731b402148b9892617ea45bc495178522364b780f9090d21ce22f80ce822f045c6018112905f15544174871824e0542348c41f1099150624c8c8c852712644aa41838b520a4c0c142d185a21a4229ec53d111a1504439453d8a7a14e4438421d8a9a154c10e8182884f127421344f589ea05d428647dd888210f43ee485d93ee27a4218893e8bbf177c21d885c88df11bc1ee8cea916b16a4205c40d0816006204ac09511a91386274813b09c11e7e10683df175113ee0148194851f0a3c090812912690a3e4a4892a844313ec0e5854e81cb039420680a0838b04fc14781c484170884105879e852b0a7c14a48b383121f12458c491091e1e8a457c43d104509665168258915722ac08948ad8226047424b8d24915730bc45047878f0e073c60a480180ae016c0b147a58a6e13b447947a18bde17c4400479385660bca340c53b0f490bce179868115811e1e3c3850a816b005400880b48f0f2c240c685108c87073c64b42218416190a001c0f70005082e10587a105761e1a105c2b3055e1e4a103c20b040e265a0d6ca23035a088450a40bf81922ef204cc099017d1a2e345847a8c0b0aec302478f82421e3a406c555101922a60908b9e8cc300843304855828e215239bc0730e6d229e2e18cca8c070a9c30140038256)))) (q (q (q (ReplayFast.packedGroup 6 0x18dc1ff86488b7b155438b452b855214aa2c8c77b0f9d154627885530c8e2852293c47f0f9d11266828af104d10bc60a288f8850b0e8c2a64255893a3132128c5bd0c1105860b0854684771644209865483ef1ae401581f683ff11241ff419b95821b5c2dc85ed03fe18242a8819b0ab21f1a0cdc2bb033507fe0ff852705e20a1c12a419b95821b5c33786d90cea0b9437383d10b72185c11d828504a2066c2ac866c8aa315643e6450191ce1924253886688b7116c3a4869486af22041ab887e84b7158c3ea825b11f50d5e63f87e0868f0d1c1ab855081d3140407441c5880a23340e246978f6210e43d64695869227ca0a6c79d10a2053442b42ff8ff2061417f859d12e5184669280ef0282184219bc337116d1a2e2a7855109f20e9a340c6b9004e07da338c5470a9d18e62aa86388a0b162c28242ff8aca282c2bf8d2f002e28e20c2c56503090abe15782ff102d18e62ac87e885d318e402f40a181c2028202ec05d05d10abe42c8863055e211a335c38311bd19562f685ef10f118de2aa85590fbd106e20d884105660ad441e46198e82082a282c5ad0a09183e53284788be7107c39945dd86e223222e2c70305761c4a001c9d312da271c5018927000623aa0f5c88d03d5163e45683088b1b1c44389456f8ac623ec3d387d48adb158c292451989221bf228bc49914b1145628a85170a3227aa28ac9a70a2a26ca2a1c9ef13c20ecc4724541934e0db44d544f3919613cc38484a70e2514f60da89a7090f202449b41dd930623740ee8996849f276449e824f135d000600e801b0001054e035815280a325bc0288486846b08d44f7836d13d114be02e8ab08a57125c6264485890a1c9a07dc49101f5149e248879a8a2315543e744f58bb61b6436d86bd0a211336245860883f308b40fc805e81f712143bc40bf899a02fc07d41c58b9e07142d4443d887a1c1a254c1890e2909b6249826c8427084c2544447888e16321a4c3490a7909d6031863684c3162427a41c58b420712075c13f01d50266130809884e309d413845118b5a163a287c01d0de513d62f98526896b01c4441401f824e007a203c4410a5d0f8e21e873e838b169c0e28caa8743110c2e2439388821d8a17ac05305e90e1e247881e83ff12440ff43058a5a327429586771a01071e22c826a81bf0a8400a800d10da33840e380df00bd0bc624782f085f7129c25a429387e60a4a178c4910f55092644084471115039612480e485d7122c247881a853709ec18242898d66212212bc05500a6015c0ad82eb04ad09b60ac82f082670f44099425f891e12443bb425589221e32023c4b9008d071625581c50c1d08d61c1837313c507fe24287ae834b20a42bf40b991ae02e208ec029005a04720d1c48b0c32229a0d0c49b14d102e605c81a1034a33041368787002a068c36f8af507e61584121894f0b66175c13f839318da02c411a81ff017a2e9c12f8255076908d60d080b9034a253c13685b30f0e003457a82350bae0fcc2b0827f18da02c40208cc1002a068c36f8393064e09ac21b8ae70a1e156c1f2880109ca11fc1448889175e0ab436c82690d42025c3a08c3f0eed068e05c81a1034a2bd4136823507e615843c38cc10ab6090c2eb884303fe09fc0d182ad036e051c273843711121cc2144c53b0ed509b605c81a1034a33042ad83f315ce2bd41368a711a4634b413784f1174e1f2c54283a707c6124c21b84e5093e0e1a137c3f30e8509b605c81a1034a33041f988270ace2b9c02f8159174e1f2c54283a709260bc20d2c0b903420694144826d093209bc0e78407074228b44344289834202e4144857f0ab62b9c2c381a509320bec53884e509d2127c21b886705350bee2bf8587093216cc17d83e5084b0c0427242fb8b0e08dc57383a10932017c3e58159074e0bc625684e484df003419d82f104dd0a260d085d7017203541f381a509320a2414d85ed05f60c9c2888b9b05e10bee2d585430d021a543eb42f1874216cc28585a30b3a1092144c3a10ba6305c4a884ef18e906962eb80b901aa0bec14d82f109ea16e4144832703490a265b580b8834b0a240d242fb8172305c27782fb062e158c63b44f58a8622c2257c3f707e22dea1f1c825072e015c1f142c198120b02135c4af072d098e19a8b6a8343068413141a7834e272c513425583c208b45a780e10ca506961fe8bb10825068605c8255182e174c19c84ef0fce090c2d985d70a82069413f891308b20bbc0d088b509661d9c4f841a5982e0ce442189510fce090c41382a704d60b340aa804f15f206940c78b9b15d218b427a8bd5115624622a0c0b904aa305c2e9833909de1f9c12185b30bae150413f891308b20bbc0d08655116a12cc3b089f08a8302e412a8265182e0ce44a88ae90fa914be21e87a8895f1b7c2bf44278ab21ee217dc50b16aa143212ac25504d90af615682fb0dba2222137c5110a1a0cec584426d8a76150c3a742638a761cb212fc26f04da13d441042558172174c60b895109de00c415e85d70172035460b895118a2117412f80310ba60cfc18d8317186631dc434855b04aa098c32a89e5127610c4433425f982e254401884ef0ba6097c15ec3a10a5e0684213425f982e254401885d3067e0c6c18b8c3310d2097c12a82bd19d10b7e2e882df095d011e02383988a531d8c22387588867) (ReplayFast.packedGroup 6 0x3a405c8ba70192062411b825e831303a405c82290aaa0af4193832f06561c8c11e82d301721dc4143858903110a1e05c8250847b0b4c3ff40c98aaa0a1c0d282d308fe124407d8783080a2b0415987930db21b8c37382e50cea1a0c24f83d1024e2b5c23c822b044e03243188d3b1782199c11e81c2846f1dec07d82df0f2a236c255844d046d06262ed87a10db21b8424a84050fa222dc32b86b711de10dc05180bf1005061607480b903360aac16485d1030a155412f8261057a062419787ba859315540d285b505921e0c459849104c10b262aa87cf08fe17ea0d2c55504be1f3c0d282bc850f1dc45e58806845303a40cd855501721dcc3fe849105a506162da88ff030903a60cd82e901d21dec41780fa81d30ba424882c90a7e097c07d876f0f062b0415a86d70dc60a1c3418771045203a43b642e98aaa14fc15e832f04c2066c2eb827905d2227c39d42e9974e1ed43fb80e90fe20b4e2f882508593066c16484910ee50b2616485bf0aaa14fc0cd8261057a18240c4832f0be21edc40580e90ff90b260cd87f2857b16ac27a858b0b121b0214dc44d0fa203ea10dc059043619c2144c4910efd00de01b88d884bb09742f14133841e04ca142c0730d9509961af85de8473170c26540ad892a02b45e2423791f2309c194415b854e056c13d830c8337066c117c7f914161594119822f046e15fc55482d30c1a2c742d08597163212c416482fe83ef126c23b82e881d3073435c81f70d02003400888b7047216940748bbe847308343cf83a683f309941fd41a5865e208a0cdc731047214fc0cd8239050a245411987d3034a1d4401a860303f216042a38155059a013a0fcc55505d62b0436b8a2b0db21a4c2eb8249055a0b942ad858307ce0eec19787f7103618143ff41a5914a08cc15281a50f460ab410d82cd0dce07e424f83f119150a16183826d051109ce1198af484db16d428b4239974e1caa0d2c15f0bae34420cdcba7033606941368639017222cc11c88330916098613085050c1108e6136819b034a08e438d8ba70336069413680b9116609843e286390b561e0c24886bf17a633e441c826f103108e605c88230f8a0cbc60886c30d4a08e2136c26d033606941398285150602e456086d90bda0d5a142c26d0b6a1264534819b034a09b413980b915821b6435e85ed0a32304467c832708b61dd2139c0b915821b6c2f685ab0aaa09cc46787be84e716d424c8a690aaa02e414d426d83360694136827301722b0436c82eb0bda1bf2139c26d01722b0436c86bd0aae06241398c7f0bda1bf4137838684db02e417a41a5974e069441a423b94aa15b20d2c19b174e1f0411d8a83034908ee5d3819b0f8202e42dc85ed0ab21bec30441a581722e9c1ff419b974e08ec0cd81a50a7e20d20d2c1a50a7e09b42ac8393105a122c359426d84de15ba0d2c5b90bda15bc2b187d50e86096c1378cf30b02069464e82850fa232f42de87dd19a9066e5d3823b04da0af40cd85b50b56110445982610f8a20cc1dc86d9091a122c3c188ed093a308c4034441974e08ec13682bd0b72066c2aa85ed099a1ca21abc77b0df9066e41a85b90bda066c2ac84cd1059066e22085b5033612741ab44418fca2b0436d829f0b6a17ec27b88fb0ac61f5424a839b148633cc3f184650a650af61368ba7057a20d4204c823088e20ca15ecba704da0bac28882eb057909b613685d7081222cc13d8990881309b45d3883487731fec2ed42738d7a1024283426d87722a0c220849915821b6435e85ed174e175c136818918220c9c13d88e10dfa03ec20288b711de09cc3918a5506ce263a22dc44d0fa203ec37e426d893216d4136444195062e9c3e0855505350ee65d38ac10db21af41dc83ff18220cbc392440999f219e21ffc5590f9e123c40e43b98f820bd62aa83b90f9d0a262aa825f0f9d08ee11d8ba7081108ee5d3823b0c7220d445986f5107108ee144823b0b6a2e9c17a85550a4e29a418342f58b6a0bd41abca6904d90c1e2aa859085eb11fc15ec7170f9d0a265d382890bae09ec41a88b313210a6e3e784910ed90a2611d829b174e175c2aa827b051226445e58c6e853712642da8ba70bae09ec144826d9846066a11dcba7081209b44258ba7047616f4519852905362f4c290429b888224b2124c2a7053508ee5d3826d0492175c11d82bd1096176436c86bd05d62b1c2f78606857b310c13d889c8477212c2ec86e10d6e2e9c13682490bea18e42aa823b057a052c0ad81550a8e160c1f384d1105908ee2aa863904920a1411d8649105a0ec42404285846e0bd46218a6b0a8e166414242bd854e013c15e830c849332f412483fb06a216f43594249997a212c18385bd146614a43e7824911662f4a183ccbd1096176436c85bd18321af41ab880d106909b62eb827b04da0a2645e8c7d035d09b62eb8ba704f614c413680fb07e6116c1fd83ff0b0e15fc2ad8307086e0a2435984ff0a010c1e0ac805b09c2139c2fc8147060d116e2eb8ba704f6116c63e899113621ed40ce872c860f0c1c0ac8a6a88b7245c4c3426d8bae2e9c13d845b07e609b41ff45318692264421ac4a90e550a261fd8289175d0ffe1f98587086a3302144c6d90d4214fc29d887d07fe221a11dc6b51096176436c86bd0d42185c11d85310b26207a11dc23b0511185e2ec86d90d42)) (q (ReplayFast.packedGroup 6 0x15fc1ef8ae70b0e013c03d875d194623e2027c5870a1a0a4c2bf85b3117207b424983df09ca12b4239817f14d6035415583630539000e2d983d309e22dac5d3804f0ca60c64018800307e60fdc45c83430c52065447c8aa901ae04d407180e10376006450a8175031615f402882aa80072dac5d3803107a6194c02784f1015a2ecc1fa81950006024c0728bbb01221b1c2cf84f1048602841ac8d370225028605e80a082270fd408983b5017a151c2c0411387ea13c45b58ba7006203841ac85470ce21b4c57440e580060f4c5b58653015a2e9c02783f5032a024c2e684f117660e3c0ba8177142a15f4177872f01722702049cb6b174e00c42d984f104862ecc1c78a6f0b5222d4206847502ee28542be862d0225000e5b583190006024c5b58ba7006213c40bc824701c905e62d98a790b5103960bc824a812702b45b5838f000629bc5d3804f07a6194c1fa819509e22ecc01885b3012606b45dd840b116a039404e847903762e9c2fc8a150afa07d41b141bb8a9206c65f88580835b2e9c0ba8177142a15f413d83e8812713c42d980930c5906560188b871636062c0484117940606ec4e64003815a0fd42788bb316d60e3c1c48ba700620f4c329804f02be167c0ca81ad002605dc0c58a150ce2010c2b4857d0fb21c3c001813501c607aa001c59f0fb211e443b85f9034a045c0d884290862000c0dd8938834b2c540d241ad8b3e0fd401883d30ca62eec0488079035a11e443b862903962c540f3857d1a65079e04785f9034b0c2410581a483971b1c1da41ad81c218a41ac4195958605d448281ac815b2dac5d383d30ca6013c2788343047a101424a88f9015a05d44618a8b03961172056cba7009e0f4c5b5865309e20d0c0ca85b3080a23e404e85cd02be035422e80ac832b2dac18c83d30b6613c45d386530686101402788f9013a0d5463183f900fe12540af85d51672079c0ca41b1933e270c0d889d483cf17841f44195978a040c0564117822e06ec0d889bc822f27440da899c81472be413f409d8b52295c04e8bba809f13c4027815f170618a45ce404f87a62dac3298473174e00c4469832709e211bc24f83e702be16cc02c813b095a32641c78bb3032a16042ad85630a923134601804f18d6028c53785a1053a045c0f381eb834a081405881ea840b171438041e7854e069420d8439055d06964db81bb036a266a08bc117054e26d40a6c41b055e12240c28738822f32f405888cb0e621c04381870b057608e2051c0310baa295c5dd8093022e0bbc315404f989a2ecc02c85b30486334c2d485b70b9a0534051804f0eb6044e177800301721cba051ccd3180a0aac08980a3034a27044da80b910f620ec300841510a505362d982430b5217345d9818b15f214ac0d3814d034b0dac05c8b5d115d05364e089b5017225bc0a6883b0566203a0cacb6b174e00c427885b30afa17ec2a7817d83ce32bc0c7415f963a15941ee8b6b0afe160432984b108e102ae29f82050156174c2b188fb0b6a057c19183a5122a06920afc5d309ee057c474824504ad057e48a85d302bd02ae27b80ab00761f542b1849d0bae15bc679852d060a096c2c2819517f609f44f9838b0a8502ae21b856311f61f54055889302fa2a041378ce2815712740558423178a167c2a542578a96174c12d41979a52064200bc5650ff2282c305807f07a6005c0cb89730b3a15d45d0419784222c2c2588831163a125c16d8bef017d005e3fc860b07a6282c03f856514721a2c00b801118ba084458581d5032e0b6c05f82a308c5094627b854f03c20642033c3a100cd09260f58704841707ac105423d80aa2d9211dc5cd0bcd08de2e882cf08923072114c4970c1d06262cf8188843b269c1e689ae84372eb456c81f483ff337c2b941f987d6055a0fbc66b1431072e2e685b10676105c19986a2838b16b421941b784820b0c1388cbe834b13dc10e8a430a49067e2278a7e832b02ac19b41898b46169c489416198620bc40b041578bda055a0c2c2d7114d060612087ea82ab17440aa4161892a1014307415f847623ea0adc3f7043612ba0aac2d9190d047603d8ca28123125c06d88d0807700ec2eb84fd0122061440282730ac60d22048c03b019213f40c2822f122a201408e855b0ac6151c0aa8af9055a0d4444481f8807b0244426403b89fa00ec4638160807703242eb84fd007616d424e81610466308c124815b0a5e20140db8d10807713f406481850466175c0cd8249055a00ec08e8891007a156c1728408807b31ec1538233174608841f7819503e60b1401e802d1836163a08ec257039a1d7a01dcc7b054e08cc24d815f18da04742cd8599172a067c62580170442072c01d8569030207dc1d3418589fa05860c8819a81f70cb40ff40e982b20582064c53f0aaa02fc0c3826109221dec12f80c90f0616d405f81870dea09843bf81c501f5032605f81870aaa2b0436c86bd0a0e0cac19385fd0f8606943ba829b0ef502fe5d3872b019203a427d80e90192090405f825f0922155405c87830ef603ec56084050db21af40c284830a060a2427585d304890616193832b11de1dd205fc0e90172066c0c285550f9e1e0c40882bd064e0cac39182510bde162441585db092a10143e888b70db21b8447784370146195c35b80bf1065061607480b9034903260c281d70452) (ReplayFast.packedGroup 6 0x15a03bc02d1356107c4d28077134e01541d783b307520ec446e86e516c625c4078810112ae048403988950f92186c310864b0cbe054426289af15e624dc21782910e3101de20f89a50832015444b87c90c36192c1d983a911ba26a4372802716c6290c18f8cdf12e203c408080a908be21ac4ab88f916e2048403b409f94aa015a016c17f005a027c3e887f90315027e0168419083a1fe40c581790ae500b60bf8055112e0f4c1fc8185135a10741c6845116d626c44d381b91306063451c8c63005a17ec2b28a0b045e14540f68017106d00b6016841900aa225c0b08937086226bc5908231134609a42ea8845160a037c622809e831b05fc4d881b9130600b45b58b44831712cc3b389ae830b01541e983f902fe10dc3e88a43086e0e520bfc055083e216c4d689a700aa10b42148937135e051454a8b830a8e07020bcc8bf170505d62be899882bf19dc4d3414d83b6077c4cb81971305037644b830107d1035644b85fa81a32fe42c240bd870626c204cc08f0d210236575893681030f141e189b30d1a26ba03fc08f0d2226941af80dd182501ee2a489b280ef033c046893680eb049409189a3013224da030c8a912ad015e1d489a880ab05d403a805700aa01844b88bf501a9018600d8061135a01d40a6807f1356132449086210cbe1e3c4ab807b134a0eac068406180ea01dc03f805700aa057c4d3806112e22fd46068b2080c3237403f89ab029a052c05e80810c9e1974112867d0c360ecc4d28061029f1e3c1d5895701a30d2c4d4406180fe26ac1e08061112a12fc2638a5b08be0eac1db89a908e6255c07a8121029e034431782b10cfd01de03b80d482bf057c0bac8dd00ee0fa20afc075191e269403dc07f076626aa03ac07500fe26ac4d784c500f501d64d7807502be237203dc07b12e1059e1d589a880f701ec06a40e395de24da05ec14d0c3e19f203ac9af01c626a403f89ab135e0ea44d2807512e201dc4cc807f135605340b380bd132d059e0158077130e07a43e5819281c701fc4d583c3029a01841f6807512e201fc4d5801f00ee266410181fd01c626ca0afc07f13560f0c0a6806116e6053433e401f803e1a620a6c07f1356015c1af814d135a0dd41b489a5159e269a0a6c07f1356015c0a689b106ee2e644d2414d80fe150208ec3731361044e1bf89b081cb0e144d840e38a92265a070c127024a26bc42a89a281bb295406bc3ad135101fe03f80d5910a2662061c957186224da05ec1fd050902b60358a9a81431fd440c4095803a1c32049c4a5176a229a048c3d711e1014e21c87288027004c49481b70322066c397401392521f2c1618002801f11a4259400186da0002001c0031966003c1d3805700b6148a007c0030b0e32cc027815f0b66003c638847508da014c0098c1709de00c461d8ac30ac634d43ea8a811976074a009c053001e11b4027815f18e216cc60380131886308c5bb8a2904d2024a009c09100a6301c0078475009e057c6388cb3000616cc04a80db01ba1f6405083631a4613c45b58d0f0b5200c468e80130baa20942f0809f0185004e2d985a90b9a004a050c18d0316006204ac053001e11b42d98b8900a6003c04a8d2d1736039a04ac053180e003c2368475009e057c63885b31976038c1b183a309e22dac2d480c1012a027613b85cd04fd0256593853d10b9000600080328123014c007846d009e057c6388cb300061abc0488cbb161200645d98177068e1c8c68581f68123014c007846d08ea057c00185b3012215fc2a2850b1766027425b80a116ee0252050c1ed1a5a0aac61380d519ee178404ac2350e450246007846d1899014e001850d0a8a15fa007c4f10a1a13c42858cb3009e000c0af85b3012200c42fc857f03da003c1ef854911f211e40508bc70b3e169c2068743043e337c0298c5b017a34b406040538afe156c57381ed0bf20c9c056805314d60e5c21b814c80a7167c5ac832700a634b40d98b77060202542f2874101c2035c3c5879905761eca06bccbd01ae1e0a070c4070d2d035e06b82bb030a1e22056c5a70b3e087c0568d2d16ee030a056ca6b19fa09e406140919966013c00188ff178e024405e80ac8187268c0da89da817b1d0c62081c6815b024447f8bc70b6617ec0018cb30e8611ac027800f0a1600c40af8561180e063c5cd8a570baa09ac06185e101271c74685824e8123000c0488cb307be1d0c47f8bc70b6630dc0278cbd001e156c285803119c20c9c5ac815f015a190c11680e1017a04dc047826b04ee10dc30c88c5012503860b38148815b000c0488cb30e86301c47f85b30bf611ac61b821716b2142c0188ce102be29c46968b9b006216cc00c8a570e1e02b206bc797030a1e62056c0ad0b9a0a62056c09f118a1bfa048c0030afd003e239846f08ce2e9c5ac804f0006057c2d9857f0eba31342ad854503da142c2a483270faa301c0488145015a310c5bb826906c616a42ea800f14922ecc21b80b1197a1d0404940ad88ce2e9c0018ae7189a07b454b80908143091c14e40938e161c4c0c2870681230f74027815f097501462498473023a1392027c0030afe15140af83df0a16194c2c3850d0a921d0c0278bc719be16cc45c839708a6301c0f6803115ce014423784ad14d6063c009c5b30026295c14c85d480a316cc45c81ed092613942128a70809f))) (q (q (ReplayFast.packedGroup 6 0x2f44d540e3811e1bb44b840cf8036243c07b80870c361874325862701c6033a07ac01b121e255c07b8063003a021c4d283b30c2626ac4d68645134e304c1888ae30cfa26c430d861d0d0e192c0058627033205bc07189b3019a151414081bf0c5207544cb40e38036243c07b8055025a04ac4d789a307ba306c5fc80f48183006c487895701ee12fc1f58ae303ae04dc00d8055022a030461e816502d6003408d8237092e062a047c0e3134e006c487805500d603f430d86210d0e197c04780f101f2237450f84b908e626bc2188937027a28a40638aa9039a0a843be408f80aa04044d289b106ca26cc2be80e1016a26645548057011d04061e9805506320e3c0f783f9135e12fc43840fd80d6006c487801d134e047401940e38036243c4ab808701e6048400e806b01c6197432d861f0c9a00cc067807f1825038e035801b121e255c09080f3086e0f4c1f3839b00aa054425f83f906be100445440b18036243c07980b11359035e02a8aa907a6006c487864f165a035c4cc8b0b042a0a0a06bc01b121e021c090864f019e117c02a8aa9016a26cc06b80d99486269a06bc121079e036205ac2170446266402b89a28163006c4878121168626ac0358a770c2626bc4d28b5f147a269c22f8371115102be090801b121e021c49b806b0a1e184c32789a5019e01fe22f8a3c80af01c4589403d87560cfc01588dc805b006c48781450276050449b897112ae03cc358402784260fa200dc0270036269401e807f134e0f54057835500fe269c00d8057004e00b41908bcf016902be1f9802c81530dec4d8403d807a26aa010c0211241023e09f89a28037006c4d3807f80ae02a200dc01b0cee26aa00dc08f11ba006c18b8057135a00b425f83ab13520f6c521870d00aa0f0c1e289af136612b42bb835c80af015c03f80af15f62692057c08f11ba035c02b807f14a9023e02a802716c5015e03f808f1356015c4d2841f00ae26940138055172e15c446e831902cd023e03f8027011e17cc4d2408f805a137c4b884d5135e049c035821d00fe269c25f8367004200cc310861f0862197c49b8153011e2b140608b4d05be268c55582b70ea501fe0168027089a02c202bc03d004f225c016805711ba015401388ba80af00b407884bf00ae2694057897100fe26ac07180b380c619f40808621135e197c438407f8166255c08180af12e2015c4d2802d093603f44d6841f071e01fa07ec06301e212fc02a8677134e0dc433e861d0c42189c32f815114ee04944d789a307ae17fc5ad80f5932e09d44cc40b3815e25c402b89a5005a12fc3c7865d0c3e19f41af80b301ca26b2071c49b09d2307c6478540815f015c4d280f1005a03f44ab80e3015e136426f80f5135d02be25f89ab015e26c2083c1290c82192c3178a9f17ce07ec15c824d05020b844d140af8252018c1c1867d0756186c31189a90c961a7c38c845f0ca60ef41f6407f989a0cf202bc063005a015c4d6807f126e03c425f83b31356137c4b886b10cba027e30f8af7136101fe02b89ad005a03c425f808f15e226bc1d989ab09be25c409381510cba187c03f867c80af015c49b809f12ae00b425f837d0cfa188432f878f15de25c204fc057126e023c0788055027a03f4081897107660eb44d589a9155219844d7847301de07443be8a9480af10b44d3802d07660eb44d589a9005f0fcc52a402d936200bc08888dd013e03c408389a500ae0d7c01680af134e0c4433e8ae30c36075c3438bdb136615f40a68998815f0e340574111813e00bc59e8897167d043e1eb8021134e01540358123016e2bdc588861b0a2a192c317885503f6268c02f82b102822f9c4ab403f8cfa0fa40d7803f11b9041e0178057005a0e3c057c9ad14920bba017c02f015e0e5c02b40af93561ca401789ad099225c405789af005a0f8458f8a4705dd040633e86210cbe053a057c02d020224dc04780af109a2692080c02f01eb10ac4d6401f8da2049c039869b0d3a007c30f865f0cfa06ac0a988dd044e260c01f8998815f0c9c017839900ad026602a80d9040226cc52789a280ef187c080402f935601dc017809e807b01541d98b6311b900be01789a5005a0ecc46e810f02222ce422c402f92e200bc01e8099126d00f602b838b134e0d7c016843108b226bc60781070966117c09180f1005a194438c803d12ad00be02b838b134e00bc4b8835f005a01540578c9b0106023c4ab828f126e10c422c89af181e12cc22f81070ca2033c07a8b9711b9041e31081018cfa23741f48b59035d01de4d5805706be00b402a8077134a00bc1c589a702022c940b68486820326ac4d380f1020e03f446e89570cfa186c32583ab13521a4404c8083126e04a421880cf05ee26ba03bc02d0162041c03b409f805a02c203bc3b311b9015e02b802d087e26b202bc457005b00b44d58077135a015c1c0874d0202269c04f8317005a26ac03b89ad00ae13045a489ae813f00b44d580570202269c04f89a4820301dc054c0a91359037e1e180c989821c3202bc077135a00b44d5805500ae0cd406f810102c20d4c06484c9098225c44d7813b02d630f458f85cf05a103263b18765015603220b0c9ad104a112c02d89af0dd610ac49b4101948e17a40c5844b03fd037e03b89ad134e02a6214842d135e2bcc49b4057935626943e883911486) (ReplayFast.packedGroup 6 0xa400a89a7148619ec22f8060802b009c4d58029009200344b8801b121e005425f83030d9e255a00ac027135600144d287c90c42197c1e08049001a25c4039801b121e0154016805f03f601644ab847303de12f400a8011064a05743088ba90085016609080f3015901260068971004e26ac0398005134a26bc09384c5008a05440788379003d011600289a50cba187c3e44029800a26941af836114aa269a013c00d12e20094322808e801b00144d2802500aa00a446e800d05f2269c4d8802700b207ec2a389b30a2a0d941e78b1100921a240648aaa804f009400683d305f2269c02a851d162a121a006c005134a01544d5806f0f92186c00689a707b6009c02f851d194604e44d7895713460f0c378820f00f6081a013c055135600344d383db19be009c49b8005134a1f2430f8059135601bc02a8045134604bc22a8081161621844cb404584460342013c137018a009c58a400d800a26943e4861f00de00a446e802500aa011449b8aeb005e04dc062800d12ae018c096812b135e268c1ee851d05ba2c82031c3c100aa2aac0fd805f07be26cc5b38203132e2fec4cc40458782009400289a50f92187c0378055086226bc26b83030a3a255c0fd8129155500d600d890f010602140464029800a00a41af8a55182500a600d8005121e00a44ab80f715c6075c07a4029804a00bc49b81a9135e00a401a8431134d00d63228024805300940178937035226bc09880551356000403480f108620f0c4d383db14aa328c1af81fb151e00fa002c0250036243c00288dd01fa269c014800101f203dc4b88957005e24dc21881a9135d00be04b8aea8053009407e83d3071e038a002c319004a006c487805500560104078801d00520d7c1c789ab00de00cc30e8615000a0d1420780a7010a021c0614005805601540208b87039e00140178653092e00d2017c02f004a00a41af838f135603f44d380770d920f044d8802b00aa01041ee83df135e036c4d985150a5a0bec2ae403580aa2e1c01580b1008100be015805500822e1c44b8c6c805300ac02a8041170e0c6448a833e804b00944d7803511ba0e6c066802e804b0f7400d890f00c6255c043803511ba26b402a806d134a0094022804301e2004459b8613074e18ec024845f168d009600d890f00da269401283dd00c6255c01a88dd135a01540eb807f002200a41d3898308be0df445489710a3a07ec0e4899702e2070c334861f019a00ca03fc06d134a00d446e8055008203c403f8971021a02c203fc01b121e26b40318957010e2cdc31f81210c7a26ac03f8145015d02c615480d480db00d446e8055112e2e1c46986ab172d018e4d68063135e11cc0368937085a0362036c063135e050423983dd00aa025c4508b7105aa33b2031c39b00c626ac037802e80c700d446e839b00aa225c03189af016211b405e80f1097200bc036806b133225c418081f1148205a205ec0b108ea225c02a803511ba018c4d789ad017a1f6409a807912e219844d240bd816211b400d8bc500aa00d446e89ad121e02f402084b900f22c6c00689a5017e039c20887ad05422ce205ec89700aa00d446e8063135e0e6c07f897100d600ba058c89700aa00d446e8063135e26b452180bc80c711cc0a081ef143e005400884f9020a03bc0218ba9147e057455c4035935a006c4878055006a008c031897100ca03e40808001135e02c44ab8473028228f455489a50822030449b86ad097e0c0a060c4731442228415181d11722230463840b180c625c408089af0036243c07c8001135a021c09080af028a01fc31f8b370162269432d8a3d0c9a21ca03fc65d01ad018e4d6801b121e018c06089a706e219f406f895701ee184c067800100fe269206fc39b01be26bc2398a4d0736037c4d780c1134e00040788a21020624da060c39b01be26bc18f82190181040e21889af08e6317c00a8c6882030e6c06fc063005d03364d880c980da26645ac8624805f26b44d4801b121e007401780df135502ce00d890f026e04f40308970805f26b400d890f003a01541e9802f07f20d7c019861b0d1e10ac49b80b310b602f621489a681670f4c4d6801b121e26942088429134e290c5e280b312e2130c3ab40b380aa2c540fd856913660f441ec855e805f26b4214802f134d0026000801b121e008c33e8ae30c3618740eb86870c96185405989990012255c504840f02f618d42be801b121e021c02a8a1517e20844140854d1552047c0664009933200c400d890f017a15f44d98a15107e269c0cc830f0012316439a40bd9332075c018801b121e064c0bb8509014a006c4878083010a347449b854d027a034a059c1d70062076c5748996800326ac00083b3134900064d58167017a26b44d5801b121e008c00080df135d00060008219017a26b44d580c912e2132405940c98002086418b80c18cfa290c0f7845f019e255a000c0bd135a26ac034801b121e008c01a89a7075626a418c80c112e203240f782bf12ae117c0678000819326ac4d383c1135a03244d740c1875626a403484c90e6e1a7432f81510f1e049c4ab81ef135d02f64d580690036243c1d989a5017a19f430d86230756192c34f89a901fa269c1e083ed097e03044d78303057e255c22f88a3019e25c2060c06907820fb4368843112e224dc5758097018103f61c58a54817b)) (q (ReplayFast.packedGroup 6 0x42c01f400d803e26ac003801506aa004400c89a5000a26a402a8897075a003446e401f800a26a400c83a91349005600c89a5000e00144d483d500290066003831706aa0f844d7867713563364543800112e200144d48897003230c408a818912ae11f423089b107061d2a00cc00707c226bc33b89ab077a144c49b801f00320fa200fc06f1366265c1048747185100664d9800707c226bc0378513000225c400c81331345006602d82fd16fe078c0f28c210436332402e4007800225c4003813700aa00640b2801f003200044b88007026e225c0628189003631e44d6800112e204dc002805502c603146188cbf14fe255c499872f087a1d5406583e2803f00640008971000e00144d4805515d600bc04d8b2512ae26bc23e84610e4d00660008971000e04dc00289a90036243c078801d00322bac01a802f013603144ab801f09ae137c4d789ab0a8204b4230806f04a5007e000897100aa00840b54019935a00044b88007026e006c44b8019018a062411d8cf70e9100664d389ad085226bc0008971000e04dc44b8019003e03146188189004308dc114818a803f269c4d68429135e00640008971000e04dc02a816a803300044b884d9072d002e4848344800f24dc00289a7000225c400389ab086226bc09d84d90ff22e0a003c005135200044b883ab075223744d2802b10be213c078810d12ae01bc1f3801b121e00144d489a7078e00044b88431135e04ec2a0801d00660374083861a800301540038127001626ac0008073098a237400f89a5172e03c40a8865d0042002c4d5800111ba007c4d28055172e00ac02182a9003200144d48317007a09541a040218016150430f800b135601cc00d8673121d006600f80191349007e00289a90016005200cc35f0016000446e800713561314039812700aa01dc32e801f02a100365a080411806315a005c00d0016269400289a9000e0f24093806b013e2aaa006c04b03f6002c4d280051352001c1e48021003200344d3401986be01541c683d5135a10ac49b801900bd008600589a502261c8a006cb11086224dc00689990afa14544d84019800a26a409e8ba50165003602a82010406268c59789b28017002c4d8837302bd002e005800d12ae006409e80051352001c1e481270036243c02a801d00d600cc30d86210d0a05cc32f81fb02a2017c1ea89a7062a12841cf4019800e24dc218815e801b001c00289a90036243c23088a88017006c48780f101f201e446e4007800a26a44d78007078e0efc4d389ab00162d7c4d2400b935e002c00289a9000e0f1c4d383bf13560f2c4d9800d0036243c00e89210c42197c30d8665009a0ef402a83ad073a237445489570282324c02f80d3132e02d44cc80f103b22c6c4c1400d935a0d7c5a580a91349001e00589ad01ca00344d980071346049400589ad135e006c4878055003a01ac49080250c420804103865f1332324c00c802d02822374264895703ca26ac07986130dee269200cc1250036243c07c800100ae05d2006c0071346049400d890f041e003446e802300ca009400688dd000200644d2800b135a26bc5af89a706de26c2006c019134a002c4d78055112e00a41af800d13560f5c37b802100f100a600389a3041e049400d890f003a01ac012ca8f124100861548a3f07f1007e0788b968033001c4d1820f024a002c4d6837d00d62a3c0104007801626b44d78005135201540a3801907ae2f944cb8007134a0c4c1be806b0042186c30f8685149e26cc5b38c890242048c22f8957126e228404b82d516e100260438956800f006400589ad000e0dc40af400780d6006c487801d135e051c02a801907ae2f94490861d0c4e001c46e80f90072077400489b0800f187430a861b0cca006c487801d028e01541eb8be5132e1bdc03c8a4f03ae03c44d98911000e029200cc00b135a006c48789ab09920252006c9ad06be0dd41b489a51696269a005c9af001a002c2a089af004a01544e7400b935e009402a89cf0036243c4d7801d00d600cc30d864b0c82187c00f8005135200344d383c700022374015800b126e021409180bb0c5e00a40a0814712ae268c15c8b2c801726bc00f800111ba00ac00689a7000a26a41e383150036243c00e806b0066186c343834f0b8e187c21b8055112e225444c81450052048403a812512ae268c04b80c7149e099c4d9831d0a3600640b7800b0112022c2ca8402805300144d483c700aa18bc0fd809900be26641f289b316ce2fec4cb40018036243c07c8000803f015400f83d7004a00a41fc4027802a2692012c027004900a64d280051352135400a402786be00144d4800d134e0c541e3801b121e01541c789ab136201cc00e803300ee186c32786870c820d3c28a8a4f1346049425a8861132e324c0a0814512ae24dc04380f3165a02dc47a80ba804b0d7c00289a9001a269c1e3801b121e01544d2801f07ae26c40358b1115ee145430d80e10c5e07ec02f8141028a255c49b80f3021d007e4d28005002a26a2006c0051352015464789a5001a00561d489aa801b0f8426a8b02800b006c4878025001a25c400288dd01f20004322800511ba00344b8801b121e03e4000808f004900160068971000a269401389ab00e600541ed83dd134e26bc0228361024e13140a880f1003d00560248027135600344b8801b121e) (q (ReplayFast.packedGroup 6 0x1cba000c0030dde1cb40028ba70016002413f81cf034e00040aa85650019002e11780028013000c002872f0022005a002c5c900050006000871c8007000c3928731001e006439580050e5a002c00480130e46114c1f98273102610d40c88715008e1bfc29c80368027123c6538cb50f49003e001801b0e61000e3988003001e1cbc00382630e55003e12e845116661cac00783f308f5003e007801480071c8c39880030e5200443958005000e1cb439785c109da1e9429b86bb00121b141a6819f0a3e067438e40038e62339c39180130e560fac24580930472156c15680031771006e39780070e560066008800b85d61c94394805307fa002c395832f08261a84222400b888a1a840058c3e802b170c2fe8d0b0e52122c2aa86d4801f001c3978a6f0b9a1c742d085fd1a161cb42d882ad056a0aec390871f053e0a5414b85fb181214e40ce800f1385004e24584fd0bda0074002c72b0aaa001c39785ad0b962cc421b80050e4a113c2f187290e46122c0fc40058e56001c39785cb000a331c0048c410add0016395848f000e1cbc59884370bfa15542d6800480130024663809d0bd50026009872d0e56172439885ed0aaa16b42d887230656002429b87250932113c2fd89230922121408486fe80271cac67d87230012321439240098656172439885ed0aaa0ff421d848f0bed001e2eb800900261cc400386630075001e2eb800900261cc438a855709fa001c00f843504c1002600c80090e6200544178729003e23542aa88750e3d006600a80070e4e17bc0048731090a15542b585bb0c11002600a8007002a175c00d871f0e4200242f6801915821b9c17986d90dc60f44093868315ae080c0388555038a2f2c54d40158076198c398801500461c9a00ac03b002a198c398871f0be2008401d80b909fa198c3988ac10dc21adc36c86a11746009415682cd05961b9c1ac84a30e461ca407d826d0e4900965d183e7044208cc1528af9029601f426781f30e5207240ac8814804700ec05c86590e4a123c2884021807602e456086d90ab60b941568af901d20714394401f891612144178728803b1ef439640138e5e0074390803b01722b0436c86bd0e2a004c63f872c80271c5427e803b01722b0436c80130e3e23b42e98485091e1c943c2819a803b1cbc176801d000f14d4003872c803b1c5439785b90aae17b45608609003a1b643968519091e1bfc0558724803b1cbc56086d90b721c542ab85ed0c12335c193872f038a123c67884850e521c94641872280371cbc39080090aaa15ec396853519721bd4373832f030e127c39280bf12a612142aa872f0a6a1f3a00cc72f0e4200241724015802600ea008c4f10036006457a890509e2312c1ad85b3174e142c31485810b0e282c1fb8547002a06840748aaf002200742fc84930932134c1848733027e136c01084f3055a007a00ecba70b6617ec00e8bc8804300642c0858701d22e9c2d981a1155e2bd427886290a16241424c8733180a092200fc4370056024409f84e309321ccc2ee8420802b00642c0858707ee151c2ad84f10a160c9c5d38a0b0c522bd44828c4b06b6007c2fc847f0936124c24c84db09ba134c5cb8d1b0042301401180250e66009c0ad8029041a0a5c1208015118a045c2bc802b870a0dc44ff4015802a019c01588c906e20282015c57904ca0ad42218790802b232c3c180150f0100a65d380a31a0d009e0a482ad0e92232c2c64025941629bc2d085b70b9a1ccc315802502921bfc15682e30e8a16bc464820d0bda1ba41b88426804b0fdc50586291896056c14b81a4804713c42858a6301da08343e5402180322bd4278850b003e12645ee8a630636124c2a88d1b0b0e136c24d8a0b0c5224142d98a49004232b407680eb041a060c2ea82c104d1008600c858707ee007c26d84f118962bd4524850b09362e5c26e8499120a0d6c39987490e8227cc4f283730e09007e2788ba70b6617ec00e817d0aa5007600c85810b0e0fdc2a384f10c52142c57a804f0686346c048813f18e5006627885b31a6e006400e8cc105262e9c28583f306620ce400185670c8e2d645fc849311720144272830b03da11bc572811904b21d6c3a086fe803b007400c84f10b66142c027834309320c2a00ec6330032295427885b3174e142c0278cb306862d6424c8795051625cc50a8551051a159c2be840511f22fe4572811909d209642f982350e821c1200dcd1f174d00665d384f10aa607843e5401590ce1acc3f784a70fb500461638c38801b06c450a400184f60002005c32716d500060ce800080130ab415a82b30e3a060438f40078ac61f5400381770012305c018818f03c21602004c0070ac609442c040078bae09fc37787310b721f540de85630e422544395853f0bb627e44c886d90dae1b8c254867514561a0c2bd81c90e3e0acc5e08c4915ae3434684823f144a276c09083d10456080c1738aa5028624fa002c7290e6217b40ab8a7503450006000897100122694003800d071226ac00289a90756237442f831700560d7c00d890f003a01bc019861d0c2a03c44278957010e029c207800a801300341af800112e2225c004861d0021002600d890f002a26b400289a9136206e44c1800112e2015430a83ad11ba2c6c07880ff00122cda00ac00d000e00144d4838d0716009a008c67d11ba) (ReplayFast.packedGroup 0 0x6000439580070b92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19044 : (runProg 6 (evenMask 217) (s19044,get4 s19044 0) p19044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h64 h76 h84 h90 h102 h107 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3985 u12 12) u26 26) u76 76) u90 90)
  have u67 := (R (R (R (R Z3986 u12 12) u26 26) u76 76) u90 90)
  have u5 := (R (R (R (R Z3987 u12 12) u26 26) u76 76) u90 90)
  have u69 := (R (R (R (R Z3988 u12 12) u26 26) u76 76) u90 90)
  have u20 := (R (R (R (R (R Z4752 u12 12) u26 26) u76 76) u84 84) u90 90)
  have u38 := (R (R (R (R (R Z4788 u12 12) u26 26) u76 76) u90 90) u102 102)
  have u43 := (R (R (R (R (R Z4790 u12 12) u26 26) u76 76) u90 90) u107 107)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s19044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5332 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1137 7),(R Z7789 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 (R u43 Z2095 43) 57),(R Z3232 u64 64)⟩,⟨⟨(R Z386 u68 68),Z5782,(R Z386 u68 68),(R Z386 u68 68)⟩,Z1447,(R u62 Z2351 62),Z3616⟩,⟨⟨Z683,(R Z7066 u116 116),Z683,Z683⟩,Z1646,Z2576,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z7490,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u4 Z1836 4),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z4950 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5380 u26 26) u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u71 Z1174 71),Z2183,Z3355⟩,⟨⟨Z436,Z6884,Z436,Z436⟩,(R u126 Z1535 126),(R u43 Z2402 43),Z3708⟩,⟨⟨(R u7 Z707 7),Z7153,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u65 Z1700 65),Z2652,(R (R (R (R Z4786 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z958,(R Z7586 u116 116),Z958,Z958⟩,(R u117 Z1909 117),(R u121 Z2957 121),Z4990⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z5433,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u121 Z1274 121),(R u43 Z2248 43),Z3422⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6900,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1579,Z2459,Z3780⟩,⟨⟨(R u71 Z746 71),Z7268,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1761 u102 102),(R u20 Z2682 20),(R (R Z4825 u12 12) u76 76)⟩,⟨⟨(R Z1044 u5 5),(R Z7628 u116 116),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u7 Z1984 7),(R u57 Z3029 57),(R (R Z5202 u26 26) u90 90)⟩⟩,⟨⟨⟨Z334,Z5625,Z334,Z334⟩,Z1379,Z2310,Z3500⟩,⟨⟨Z638,(R Z6990 u116 116),Z638,Z638⟩,Z1600,(R Z2501 u128 128),Z3863⟩,⟨⟨Z804,(R Z7358 u28 28),Z804,Z804⟩,Z1819,(R Z2850 u56 56),(R (R Z4876 u12 12) u76 76)⟩,⟨⟨Z1103,(R (R Z7746 u28 28) u116 116),Z1103,Z1103⟩,(R u71 Z2021 71),Z3107,Z5276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5340 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1145 7),(R Z7801 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2119 121),Z3257⟩,⟨⟨(R u1 Z395 1),Z5831,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1471 u30 30),(R u62 Z2360 62),Z3645⟩,⟨⟨Z690,Z7078,Z690,Z690⟩,(R Z1656 u128 128),Z2596,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨(R u20 Z877 20),Z7514,(R u20 Z877 20),(R u20 Z877 20)⟩,Z1845,(R u57 Z2938 57),Z4956⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5395 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z1193 20),(R u43 Z2194 43),Z3375⟩,⟨⟨Z473,Z6888,Z473,Z473⟩,(R u126 Z1546 126),Z2429,Z3722⟩,⟨⟨(R u7 Z716 7),(R Z7170 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u38 Z1723 38),(R Z2660 u116 116),(R (R (R (R Z4792 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7591 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u38 Z1925 38),(R (R u121 Z2964 121) u125 125),Z5014⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5498,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u121 Z1280 121),Z2256,Z3430⟩,⟨⟨Z599,Z6925,Z599,Z599⟩,Z1583,Z2472,Z3821⟩,⟨⟨Z754,Z7294,Z754,Z754⟩,Z1765,(R u117 Z2761 117),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u117 Z1053 117),(R Z7693 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u7 Z1992 7),(R u121 Z3045 121),Z5223⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5667,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1388,Z2325,Z3521⟩,⟨⟨(R Z647 u69 69),(R Z7029 u116 116),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1604,(R Z2506 u128 128),Z3873⟩,⟨⟨Z808,(R Z7381 u116 116),Z808,Z808⟩,Z1823,(R u120 (R u117 Z2855 117) 120),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨Z1108,(R (R Z7752 u28 28) u116 116),Z1108,Z1108⟩,Z2035,(R Z3121 u116 116),Z5302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5351 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1158 71),Z7824,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2151,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z418 65),Z5868,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1487,(R u62 (R u38 Z2368 38) 62),Z3670⟩,⟨⟨Z696,(R Z7105 u116 116),Z696,Z696⟩,(R u1 Z1663 1),(R (R Z2612 u116 116) u118 118),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7529 u28 28) u116 116),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z1865 u116 116),(R u57 Z2943 57),Z4964⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5401 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,(R u43 Z2207 43),Z3384⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6892,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1555,Z2443,Z3756⟩,⟨⟨(R u7 Z723 7),Z7181,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1741,(R Z2664 u116 116),(R (R (R (R Z4798 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R u20 (R u4 Z976 4) 20),(R (R Z7595 u28 28) u116 116),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,(R u38 Z1936 38),(R u126 (R u121 Z2992 121) 126),Z5040⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5519,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1363 u28 28),Z2282,Z3446⟩,⟨⟨(R Z623 u5 5),Z6938,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1588,(R Z2480 u64 64),Z3830⟩,⟨⟨(R Z780 u12 12),Z7300,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1794,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R u117 Z1064 117),(R Z7716 u116 116),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u7 Z1997 7),(R u121 Z3057 121),Z5235⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5696,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1392,Z2334,Z3579⟩,⟨⟨Z652,Z7046,Z652,Z652⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 (R u117 Z2538 117) 121),Z3877⟩,⟨⟨(R u1 Z817 1),(R Z7413 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u4 Z1827 4),(R u120 Z2859 120),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z1116,(R Z7763 u28 28),Z1116,Z1116⟩,(R u120 Z2064 120),(R u62 (R u57 Z3131 57) 62),(R (R Z5313 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5362 u26 26) u90 90),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1167 71),(R Z7830 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2166,Z3341⟩,⟨⟨(R u65 Z427 65),(R Z6411 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1497 u125 125),(R u126 Z2386 126),Z3689⟩,⟨⟨Z702,(R Z7132 u28 28),Z702,Z702⟩,(R u65 Z1692 65),Z2623,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7578 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R Z1870 u68 68) u116 116),(R u121 Z2951 121),Z4972⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5411 u26 26) u90 90),(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1229 u84 84),(R u43 Z2243 43),Z3390⟩,⟨⟨Z493,Z6896,Z493,Z493⟩,Z1564,Z2451,Z3763⟩,⟨⟨(R u71 Z739 71),Z7244,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1754,(R u20 Z2670 20),(R (R Z4812 u12 12) u76 76)⟩,⟨⟨(R u20 (R u4 Z986 4) 20),Z7608,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,(R u38 Z1945 38),(R u57 Z3019 57),(R (R Z5196 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5571,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1374,(R (R Z2291 u76 76) u107 107),Z3469⟩,⟨⟨Z631,(R Z6957 u116 116),Z631,Z631⟩,Z1592,Z2489,Z3859⟩,⟨⟨Z794,Z7325,Z794,Z794⟩,(R (R Z1815 u67 67) u107 107),(R u62 (R u38 Z2792 38) 62),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z1077,(R Z7738 u28 28),Z1077,Z1077⟩,(R u71 Z2013 71),(R Z3092 u64 64),Z5257⟩⟩,⟨⟨⟨(R u71 Z364 71),Z5767,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1442 u84 84) u90 90),(R Z2344 u125 125),Z3611⟩,⟨⟨Z663,Z7059,Z663,Z663⟩,Z1634,(R u121 (R u117 Z2550 117) 121),Z3882⟩,⟨⟨(R u65 Z845 65),(R Z7450 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u4 Z1831 4),(R u117 Z2864 117),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨(R Z1128 u118 118),(R (R Z7768 u28 28) u116 116),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R Z2078 u102 102),(R u126 Z3209 126),(R (R Z5321 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5333 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1139 7),(R Z7792 u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 (R u43 Z2099 43) 57),(R Z3233 u64 64)⟩,⟨⟨Z387,Z5788,Z387,Z387⟩,Z1461,(R u62 Z2354 62),Z3619⟩,⟨⟨Z684,(R Z7072 u28 28),Z684,Z684⟩,Z1649,Z2581,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z7491 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u4 Z1837 4),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R Z4951 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5381 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1175 71),Z2185,Z3359⟩,⟨⟨Z440,Z6885,Z440,Z440⟩,(R u126 Z1536 126),Z2404,Z3710⟩,⟨⟨(R u7 Z710 7),(R Z7156 u116 116),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u65 Z1703 65),Z2655,(R (R (R (R Z4787 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨Z961,(R Z7588 u28 28),Z961,Z961⟩,(R u117 Z1911 117),(R u121 Z2961 121),Z4992⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z5436,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u121 Z1276 121),(R u43 Z2250 43),Z3425⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z6922 u28 28),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z1580,Z2461,Z3782⟩,⟨⟨(R u71 Z748 71),Z7273,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1762,(R u20 Z2686 20),(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R (R Z1046 u5 5) u53 53),(R Z7630 u116 116),(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,(R u7 Z1986 7),(R u57 (R u43 Z3030 43) 57),(R (R Z5206 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),Z5637,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,Z1381,Z2316,Z3505⟩,⟨⟨Z641,(R Z6994 u28 28),Z641,Z641⟩,Z1601,(R Z2503 u128 128),Z3864⟩,⟨⟨(R Z805 u76 76),(R Z7359 u28 28),(R Z805 u76 76),(R Z805 u76 76)⟩,Z1820,(R u120 (R u117 Z2852 117) 120),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨Z1104,(R Z7749 u28 28),Z1104,Z1104⟩,(R u71 Z2022 71),(R (R Z3118 u116 116) u128 128),Z5286⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5342 u26 26) u90 90),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u7 Z1146 7),(R Z7810 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2126 121),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u1 Z396 1),Z5846,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1475,(R u62 (R u38 Z2362 38) 62),Z3651⟩,⟨⟨Z692,Z7095,Z692,Z692⟩,(R Z1657 u128 128),(R (R Z2607 u116 116) u118 118),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z897,Z7516,Z897,Z897⟩,Z1846,(R u57 Z2939 57),Z4959⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5396 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z1199 20),(R u43 Z2196 43),Z3376⟩,⟨⟨Z484,Z6889,Z484,Z484⟩,(R Z1547 u90 90),Z2430,Z3733⟩,⟨⟨(R u7 Z719 7),Z7175,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u38 Z1724 38),(R Z2661 u116 116),(R (R (R (R Z4793 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7592 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u38 Z1928 38),(R u62 (R u57 Z2966 57) 62),Z5015⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5502,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1282 u90 90),Z2259,Z3441⟩,⟨⟨Z609,Z6928,Z609,Z609⟩,Z1584,(R Z2475 u64 64),Z3823⟩,⟨⟨Z758,(R Z7297 u28 28),Z758,Z758⟩,(R u43 Z1770 43),(R u117 Z2764 117),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨(R u117 Z1056 117),(R (R Z7695 u28 28) u116 116),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u7 Z1993 7),(R u121 Z3046 121),Z5228⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),Z5671,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,Z1389,Z2326,Z3524⟩,⟨⟨(R Z649 u69 69),(R Z7032 u116 116),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1605,Z2507,Z3874⟩,⟨⟨(R Z809 u76 76),(R Z7390 u116 116),(R Z809 u76 76),(R Z809 u76 76)⟩,Z1824,(R u120 Z2856 120),(R (R Z4897 u12 12) u76 76)⟩,⟨⟨Z1110,(R Z7753 u28 28),Z1110,Z1110⟩,(R u38 Z2041 38),(R (R Z3123 u116 116) u128 128),Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5353 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),(R Z7825 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2157,Z3317⟩,⟨⟨(R u65 Z421 65),Z6030,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1490,(R u126 Z2377 126),Z3672⟩,⟨⟨Z699,Z7121,Z699,Z699⟩,(R u1 Z1666 1),Z2613,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z7550 u116 116),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z1867 u68 68) u116 116),(R u57 Z2945 57),Z4965⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R Z5402 u26 26) u90 90),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,(R u120 Z1223 120),(R u43 Z2212 43),Z3385⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6893,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1557,(R Z2448 u107 107),Z3759⟩,⟨⟨(R u7 Z725 7),Z7184,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1746,Z2665,(R (R Z4799 u12 12) u76 76)⟩,⟨⟨(R u20 Z977 20),(R Z7596 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,(R u38 Z1937 38),(R u126 (R u121 Z2996 121) 126),Z5041⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5549,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1368,Z2285,Z3447⟩,⟨⟨(R Z625 u5 5),Z6939,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1589,Z2482,Z3840⟩,⟨⟨(R Z783 u12 12),Z7303,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1797,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4848 u12 12) u76 76)⟩,⟨⟨(R u117 Z1067 117),(R Z7728 u116 116),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u71 Z2007 71),(R u121 Z3059 121),Z5240⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5700,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1393,Z2336,Z3589⟩,⟨⟨Z653,(R Z7051 u116 116),Z653,Z653⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2541 121),Z3878⟩,⟨⟨(R u1 Z823 1),(R Z7421 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u4 Z1828 4),(R u120 Z2860 120),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R Z1124 u118 118),(R (R Z7764 u28 28) u116 116),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u120 Z2073 120),(R u62 Z3181 62),(R (R Z5314 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5375 u26 26) u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u71 Z1169 71),(R Z7844 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2173,Z3351⟩,⟨⟨(R u65 Z428 65),(R Z6554 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1498 u125 125),(R u126 Z2390 126),Z3691⟩,⟨⟨Z703,(R Z7133 u28 28),Z703,Z703⟩,(R u65 Z1694 65),Z2625,(R (R Z4783 u12 12) u76 76)⟩,⟨⟨(R u20 Z919 20),Z7579,(R u20 Z919 20),(R u20 Z919 20)⟩,Z1871,(R u121 Z2952 121),Z4973⟩⟩,⟨⟨⟨Z287,(R (R Z5417 u26 26) u90 90),Z287,Z287⟩,(R u57 Z1248 57),(R u43 Z2244 43),Z3412⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6897,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,Z1566,(R Z2452 u107 107),Z3775⟩,⟨⟨(R u71 Z740 71),(R Z7253 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1758,(R u20 Z2675 20),(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R u20 (R u4 Z989 4) 20),Z7613,(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,(R u38 Z1950 38),(R u57 Z3020 57),(R (R Z5198 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5588,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1375,(R (R Z2292 u76 76) u107 107),Z3470⟩,⟨⟨Z632,Z6960,Z632,Z632⟩,Z1595,Z2491,Z3860⟩,⟨⟨Z798,Z7346,Z798,Z798⟩,(R (R Z1816 u67 67) u107 107),Z2825,(R (R Z4863 u12 12) u76 76)⟩,⟨⟨Z1079,(R (R Z7739 u28 28) u116 116),Z1079,Z1079⟩,(R u71 Z2016 71),(R (R Z3093 u28 28) u64 64),Z5269⟩⟩,⟨⟨⟨(R u71 Z368 71),Z5772,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z2346 u125 125),Z3613⟩,⟨⟨(R Z675 u30 30),Z7061,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1637,(R u121 (R u117 Z2551 117) 121),Z3883⟩,⟨⟨(R u65 Z847 65),Z7469,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1832,(R u117 Z2865 117),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z1129,Z7772,Z1129,Z1129⟩,Z2083,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R Z5326 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5338 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1141 7),Z7798,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2115 121),(R Z3234 u64 64)⟩,⟨⟨(R u1 Z389 1),Z5818,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1469 u30 30),(R u62 (R u38 Z2356 38) 62),Z3620⟩,⟨⟨Z686,Z7073,Z686,Z686⟩,(R Z1654 u128 128),Z2582,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z7499 u116 116),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u4 Z1838 4),(R (R u120 (R Z2929 u116 116) 120) u128 128),Z4952⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5391 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2187,Z3372⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6886,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R u126 Z1541 126),(R u43 Z2407 43),Z3713⟩,⟨⟨(R u7 Z713 7),Z7158,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u65 Z1704 65),Z2657,(R (R (R (R Z4789 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7589 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u117 Z1914 117),(R u121 Z2962 121),Z4997⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z5472,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u121 Z1277 121),Z2253,Z3427⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z6923,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,Z1581,Z2463,Z3784⟩,⟨⟨(R u71 Z749 71),(R Z7276 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1763 u102 102),(R u117 Z2757 117),(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),Z7668,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,(R u7 Z1987 7),(R u57 Z3031 57),(R (R Z5207 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5642,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1384,Z2319,Z3517⟩,⟨⟨Z644,(R (R Z6999 u28 28) u116 116),Z644,Z644⟩,Z1602,(R Z2504 u128 128),Z3866⟩,⟨⟨(R Z806 u76 76),Z7366,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1821,(R u120 (R u117 Z2853 117) 120),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨Z1105,(R Z7750 u28 28),Z1105,Z1105⟩,(R u71 Z2023 71),(R (R Z3119 u116 116) u128 128),Z5292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5345 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1148 7),(R Z7813 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2128 121),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),Z5855,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1476,(R u62 Z2364 62),Z3656⟩,⟨⟨Z693,Z7096,Z693,Z693⟩,(R Z1658 u128 128),(R (R Z2608 u116 116) u118 118),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z909,(R Z7520 u116 116),Z909,Z909⟩,Z1849,(R u57 Z2940 57),Z4960⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5397 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1212 120),(R u43 Z2198 43),Z3378⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6890,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1553,Z2431,Z3735⟩,⟨⟨(R u7 Z720 7),(R Z7178 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1726,(R Z2662 u116 116),(R (R (R (R Z4794 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R Z969 u67 67),(R Z7593 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,(R u38 Z1931 38),(R u62 (R u57 Z2970 57) 62),Z5019⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5511,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1341,Z2279,Z3443⟩,⟨⟨(R Z620 u5 5),(R Z6936 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1585,(R Z2477 u64 64),Z3824⟩,⟨⟨Z774,Z7298,Z774,Z774⟩,(R u43 Z1773 43),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u117 Z1058 117),Z7701,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u7 Z1995 7),(R u121 Z3048 121),Z5229⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),Z5691,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,Z1390,Z2330,Z3525⟩,⟨⟨(R Z650 u69 69),Z7037,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1606,(R u57 Z2509 57),Z3875⟩,⟨⟨(R Z810 u76 76),(R Z7393 u116 116),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u4 Z1825 4),(R u120 Z2857 120),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z1113,(R Z7759 u28 28),Z1113,Z1113⟩,(R Z2055 u56 56),(R u62 (R u57 Z3125 57) 62),Z5306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5357 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),Z7827,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2162,Z3326⟩,⟨⟨(R u65 Z422 65),(R Z6409 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1495 u125 125),(R u126 Z2380 126),Z3675⟩,⟨⟨Z700,(R Z7126 u116 116),Z700,Z700⟩,(R u1 Z1672 1),Z2619,(R (R (R (R Z4768 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7559 u116 116),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z1868 u68 68) u116 116),(R u57 Z2948 57),Z4966⟩⟩,⟨⟨⟨Z247,(R (R Z5407 u26 26) u90 90),Z247,Z247⟩,(R u120 Z1224 120),(R u43 Z2213 43),Z3386⟩,⟨⟨(R Z491 u90 90),Z6894,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1560,(R Z2449 u107 107),Z3760⟩,⟨⟨(R u71 Z733 71),Z7189,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1752,Z2668,(R (R Z4800 u12 12) u76 76)⟩,⟨⟨(R u20 (R u4 Z980 4) 20),Z7601,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,(R u38 Z1939 38),(R u126 (R u121 Z2997 121) 126),(R (R Z5193 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5550,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1369,(R Z2289 u107 107),Z3449⟩,⟨⟨Z628,Z6942,Z628,Z628⟩,Z1590,Z2485,Z3854⟩,⟨⟨Z787,Z7313,Z787,Z787⟩,(R (R Z1813 u67 67) u107 107),(R u62 (R u38 Z2789 38) 62),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R Z1070 u69 69),(R Z7730 u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u71 Z2010 71),(R Z3069 u107 107),Z5242⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5707,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1427,Z2339,Z3591⟩,⟨⟨Z654,Z7057,Z654,Z654⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2542 121),Z3880⟩,⟨⟨(R u65 Z840 65),(R Z7442 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1829,(R u117 Z2862 117),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R Z1126 u118 118),(R Z7765 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u120 Z2075 120),(R u62 Z3191 62),(R (R Z5315 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5376 u26 26) u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u71 Z1171 71),(R Z7846 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2175,Z3352⟩,⟨⟨(R u65 Z430 65),(R (R Z6562 u28 28) u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1499 u125 125),(R u126 Z2393 126),Z3692⟩,⟨⟨Z704,Z7138,Z704,Z704⟩,(R u65 Z1695 65),Z2632,(R (R (R (R Z4784 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R u20 Z926 20),Z7581,(R u20 Z926 20),(R u20 Z926 20)⟩,(R u38 Z1873 38),(R u121 Z2955 121),Z4977⟩⟩,⟨⟨⟨Z290,Z5421,Z290,Z290⟩,(R u57 Z1253 57),(R u43 Z2245 43),Z3413⟩,⟨⟨Z531,Z6898,Z531,Z531⟩,Z1574,(R Z2453 u107 107),Z3776⟩,⟨⟨(R u71 Z742 71),(R Z7254 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1759 u102 102),(R u20 Z2676 20),(R (R Z4814 u12 12) u76 76)⟩,⟨⟨Z1023,(R Z7616 u116 116),Z1023,Z1023⟩,Z1977,(R u57 (R u43 Z3021 43) 57),(R (R Z5200 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5615,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1376,(R (R Z2293 u76 76) u107 107),Z3471⟩,⟨⟨Z635,(R Z6961 u28 28),Z635,Z635⟩,Z1597,Z2495,Z3861⟩,⟨⟨Z799,Z7349,Z799,Z799⟩,(R (R Z1817 u67 67) u107 107),(R (R Z2846 u53 53) u56 56),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z1082,(R Z7744 u28 28),Z1082,Z1082⟩,(R u71 Z2018 71),(R (R Z3094 u28 28) u64 64),Z5270⟩⟩,⟨⟨⟨(R u71 Z369 71),Z5774,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1445 u76 76) u84 84),(R Z2347 u125 125),Z3614⟩,⟨⟨Z679,Z7063,Z679,Z679⟩,Z1640,Z2560,Z3885⟩,⟨⟨(R u65 Z849 65),(R Z7472 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u4 Z1833 4),(R u120 Z2914 120),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u7 Z1132 7),Z7777,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 (R u43 Z2086 43) 57),Z3211,(R (R Z5327 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5339 u26 26) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1143 7),Z7799,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2117 121),Z3255⟩,⟨⟨(R u1 Z392 1),Z5823,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1470 u30 30),(R u62 Z2358 62),Z3642⟩,⟨⟨Z689,Z7075,Z689,Z689⟩,(R Z1655 u128 128),Z2586,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z864,(R Z7512 u28 28),Z864,Z864⟩,Z1839,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z4953⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5392 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u20 Z1187 20),Z2188,Z3373⟩,⟨⟨(R Z462 u12 12),Z6887,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u126 Z1542 126),(R u43 Z2413 43),Z3716⟩,⟨⟨(R u7 Z714 7),(R Z7168 u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1712,Z2658,(R (R (R (R Z4791 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7590 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R (R Z1919 u69 69) u102 102),(R u121 Z2963 121),Z5000⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5493,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u121 Z1279 121),Z2254,Z3428⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6924,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1582,Z2469,Z3818⟩,⟨⟨(R u71 Z751 71),(R Z7285 u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1764 u102 102),(R u117 Z2758 117),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨Z1051,(R Z7683 u116 116),Z1051,Z1051⟩,(R u7 Z1990 7),(R u57 (R u43 Z3032 43) 57),Z5216⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5665,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1386,Z2323,Z3519⟩,⟨⟨(R Z646 u69 69),(R Z7020 u116 116),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1603,(R Z2505 u128 128),Z3868⟩,⟨⟨(R Z807 u76 76),Z7378,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u4 Z1822 4),(R u120 (R u117 Z2854 117) 120),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨Z1107,(R Z7751 u28 28),Z1107,Z1107⟩,Z2030,(R Z3120 u128 128),Z5297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5350 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1149 7),Z7823,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2136,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),Z5856,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1485,(R u62 (R u38 Z2365 38) 62),Z3661⟩,⟨⟨Z695,(R Z7097 u28 28),Z695,Z695⟩,Z1659,(R Z2611 u118 118),(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7524 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z1855,(R u57 Z2942 57),Z4961⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5398 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1217 120),(R u43 Z2204 43),Z3382⟩,⟨⟨(R Z488 u76 76),(R Z6891 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1554,Z2437,Z3737⟩,⟨⟨(R u7 Z722 7),Z7179,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u38 Z1729 38),(R Z2663 u116 116),(R (R (R (R Z4797 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R Z7594 u28 28),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,(R u38 Z1935 38),(R u62 (R u57 Z2971 57) 62),Z5030⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5514,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1358,Z2280,Z3445⟩,⟨⟨(R Z621 u5 5),Z6937,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1586,(R Z2478 u64 64),Z3825⟩,⟨⟨(R Z779 u12 12),Z7299,(R Z779 u12 12),(R Z779 u12 12)⟩,(R Z1788 u3 3),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z4844 u12 12) u76 76)⟩,⟨⟨(R u117 Z1062 117),(R Z7703 u116 116),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u7 Z1996 7),(R u121 Z3055 121),Z5230⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),Z5693,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,Z1391,Z2332,Z3572⟩,⟨⟨(R Z651 u69 69),Z7038,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1614,(R u121 Z2535 121),Z3876⟩,⟨⟨Z811,Z7412,Z811,Z811⟩,Z1826,(R u120 Z2858 120),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z1114,(R (R Z7761 u28 28) u116 116),Z1114,Z1114⟩,(R u120 Z2062 120),(R u62 (R u57 Z3130 57) 62),Z5312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5361 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),(R Z7828 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2164,Z3339⟩,⟨⟨(R u65 Z424 65),(R Z6410 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1496 u125 125),(R u126 Z2384 126),Z3677⟩,⟨⟨Z701,(R Z7130 u28 28),Z701,Z701⟩,(R u65 Z1689 65),Z2620,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R Z915 u90 90),(R Z7568 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R Z1869 u68 68) u116 116),(R u121 Z2949 121),Z4969⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z5410 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,(R u120 Z1228 120),Z2242,Z3388⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6895,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1562,(R Z2450 u107 107),Z3762⟩,⟨⟨(R u71 Z736 71),(R Z7217 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1753,Z2669,(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R u20 (R u4 Z982 4) 20),(R Z7603 u116 116),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,(R u38 Z1940 38),Z3018,(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5570,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1372,(R (R Z2290 u76 76) u107 107),Z3452⟩,⟨⟨Z629,Z6948,Z629,Z629⟩,Z1591,Z2487,Z3858⟩,⟨⟨Z788,(R Z7322 u28 28),Z788,Z788⟩,(R Z1814 u67 67),(R u62 Z2790 62),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨Z1076,(R Z7737 u28 28),Z1076,Z1076⟩,(R u71 Z2012 71),Z3071,Z5253⟩⟩,⟨⟨⟨(R u71 Z363 71),Z5761,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z2342 u125 125),Z3610⟩,⟨⟨Z657,(R Z7058 u28 28),Z657,Z657⟩,Z1633,(R u121 (R u117 Z2544 117) 121),Z3881⟩,⟨⟨(R u65 Z843 65),(R Z7449 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1830,(R u117 Z2863 117),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R Z1127 u118 118),(R (R Z7766 u28 28) u116 116),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u120 Z2076 120),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5317 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5377 u26 26) u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u71 Z1172 71),(R Z7849 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2177,Z3353⟩,⟨⟨(R u65 Z431 65),(R (R Z6563 u28 28) u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u126 Z1530 126),Z2401,Z3696⟩,⟨⟨Z705,(R Z7143 u116 116),Z705,Z705⟩,(R u65 Z1698 65),Z2637,(R (R (R (R Z4785 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R Z943 u3 3),Z7585,(R Z943 u3 3),(R Z943 u3 3)⟩,(R (R Z1897 u5 5) u53 53),(R u121 Z2956 121),Z4978⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5424,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u57 Z1254 57),(R u43 Z2247 43),Z3415⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z6899 u116 116),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1578,Z2454,Z3778⟩,⟨⟨(R u71 Z745 71),(R (R Z7255 u28 28) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1760 u102 102),(R u20 Z2681 20),(R (R Z4816 u12 12) u76 76)⟩,⟨⟨Z1028,(R Z7625 u116 116),Z1028,Z1028⟩,(R u7 Z1981 7),(R u57 Z3022 57),(R (R Z5201 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5616,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1378,Z2295,Z3472⟩,⟨⟨Z637,(R Z6969 u116 116),Z637,Z637⟩,Z1598,Z2498,Z3862⟩,⟨⟨Z800,(R Z7355 u28 28),Z800,Z800⟩,Z1818,(R (R Z2848 u53 53) u56 56),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨Z1088,(R Z7745 u28 28),Z1088,Z1088⟩,(R u71 Z2019 71),(R (R Z3097 u28 28) u64 64),Z5271⟩⟩,⟨⟨⟨(R u71 Z370 71),Z5778,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2348,Z3615⟩,⟨⟨Z680,Z7064,Z680,Z680⟩,Z1643,Z2572,(R (R (R (R Z4735 u12 12) u26 26) u76 76) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z7481 u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u4 Z1834 4),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R u7 Z1135 7),(R Z7780 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2089 57),Z3231,(R (R Z5330 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19044 ok19044)
