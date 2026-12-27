import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 4295163915) (lf 1071933684510949388) (lf 57349)) (node (lf 15235080355) (lf 900805692213133336) (lf 114361557975076) (lf 15235080355)) (node (lf 44535120437257) (lf 1080963973643763766) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962027) (lf 118760007204926) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 13490069641) (lf 100067638829110) (lf 720658406167543830) (lf 13490069641)) (node (lf 96768634470540) (lf 16644735000) (lf 891813892698193962) (lf 96768634470540)) (node (lf 6376005711) (lf 1144024264971190336) (lf 6376005711) (lf 6376005711)) (node (lf 210015244632158) (lf 7010456377123196321800) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 11879456909) (lf 109960223064128) (lf 999881587628425238) (lf 11879456909)) (node (lf 105015642742935) (lf 136351522848812) (lf 972885284000301124) (lf 105015642742935)) (node (lf 118761551708356) (lf 1144030867275890764) (lf 118761551708356) (lf 118761551708356)) (node (lf 3244321) (lf 7453340364479616499720) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 16644137046) (lf 7453250305681208459296) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 136352865091656) (lf 7674755370644922777670) (lf 8338874188302428700867)) (node (lf 53332287299617) (lf 1144050659424714842) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490135) (lf 8781343810401557757964) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597573) (lf 126453166161944) (lf 6272613642368306118676) (lf 1597573)) (node (lf 12282355879) (lf 1080958476085461016) (lf 999910174259494948) (lf 12282355879)) (node (lf 119310502109321) (lf 1144014369366655030) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090855) (lf 5460866824533992112136) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 80999653353768227677749252) (lf 126455917895782) (lf 7305658333195195957270) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 131956697071640) (lf 8781541985277836836906) (lf 12819226795)) (node (lf 16040714439) (lf 1035951066443415616) (lf 16040714439) (lf 16040714439)) (node (lf 3162371) (lf 7969714090555602108424) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 131948912050187) (lf 828755800259641370) (lf 10403111059)) (node (lf 1414164371814563866) (lf 1117002670293975084) (lf 999913478834339920) (lf 1414164371814563866)) (node (lf 136904298930389) (lf 128657088397398) (lf 136904298930389) (lf 136904298930389)) (node (lf 3391789) (lf 8191246156226359771144) (lf 3391789) (lf 3391789))) (node (node (lf 15944730714125) (lf 1144034160575987723) (lf 972878685319921696) (lf 15944730714125)) (node (lf 125907571875973) (lf 126455917625430) (lf 936859780147445834) (lf 125907571875973)) (node (lf 1013431976446263456) (lf 1144042963514409066) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3514795) (lf 7305658327697637818380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 1008892087498440732) (lf 855785094202769428) (lf 4630585349)) (node (lf 32438747504683) (lf 1008906378532012056) (lf 101166210678822) (lf 32438747504683)) (node (lf 129206375243971) (lf 1117021362663014454) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856913457) (lf 5682263782215928414216) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 139275) (lf 918834384642424843) (lf 972878684648833046) (lf 139275)) (node (lf 11879686289) (lf 1116992773615435804) (lf 7969849220534656024624) (lf 11879686289)) (node (lf 101553901283135817486237712) (lf 1026932878648901704) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195149) (lf 7305658325498614562824) (lf 3195149) (lf 3195149))) (node (node (lf 810733704834072708) (lf 112155958018059) (lf 999900282681540634) (lf 810733704834072708)) (node (lf 35738356211743) (lf 1144039661221429292) (lf 7674737351848366751806) (lf 35738356211743)) (node (lf 122610245066955) (lf 1080992567657365610) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244351) (lf 1071931485487693832) (lf 3244351) (lf 3244351))) (node (node (lf 4228128799) (lf 126459139154022) (lf 7674737335355692335136) (lf 4228128799)) (node (lf 56630151028807) (lf 1144037462735044704) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 96766418878476) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 7969786150348663422988) (lf 3285391) (lf 3285391)))) (node (node (node (lf 188423) (lf 94567328645164) (lf 891794097059708948) (lf 188423)) (node (lf 129205167055019) (lf 16643522584) (lf 7969903258232626429990) (lf 129205167055019)) (node (lf 1495239061920104516) (lf 125358554169402) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1728691) (lf 6272568599774962565128) (lf 1728691) (lf 1728691))) (node (node (lf 1695879) (lf 918836583665713163) (lf 7674737329858134196246) (lf 1695879)) (node (lf 12349513906) (lf 1026943870812553244) (lf 8191327243009885143088) (lf 12349513906)) (node (lf 8855446076609906966728) (lf 9371927884122838220872) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3277079) (lf 7305703361494888349704) (lf 3277079) (lf 3277079))) (node (node (lf 12215050374) (lf 126458065379430) (lf 8191264180520473935898) (lf 12215050374)) (node (lf 175926223028272) (lf 109963242963008) (lf 999903577860980798) (lf 175926223028272)) (node (lf 105784551419033653416149022) (lf 139653278580822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293511) (lf 7305586270103599759372) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293657) (lf 136354878021734) (lf 1071944679627227168) (lf 53330676293657)) (node (lf 1035937878814244998) (lf 7379535399074901999670) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071983720075411622) (lf 108862389141536) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3506559) (lf 7453367388276404027404) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548869) (lf 14228185112) (lf 828744804740546580) (lf 548869)) (node (lf 1315075282931302404) (lf 1053928081825431576) (lf 909831583300042788) (lf 1315075282931302404)) (node (lf 57730333810761) (lf 1117002670965063734) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857656139946) (lf 13154189380) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 221195) (lf 12080119819) (lf 7010483406417541988374) (lf 221195)) (node (lf 3288719399) (lf 139646433148952) (lf 101166479114282) (lf 3288719399)) (node (lf 7449731147) (lf 119860995244096) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884026638398) (lf 7674539163777948139528) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14026940553) (lf 5771886603) (lf 7305631313796454940698) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 8043600165833586163756) (lf 909835988728627270) (lf 9076626847213796245654)) (node (lf 52232775721031) (lf 1117012568046256204) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162407) (lf 855758702970912776) (lf 3162407) (lf 3162407))) (node (node (lf 102814874558611) (lf 1008926172358901850) (lf 7305703374689027883040) (lf 102814874558611)) (node (lf 1459205866317692932) (lf 1080976072835465292) (lf 7969930297422576746566) (lf 1459205866317692932)) (node (lf 12986944728738332016672) (lf 1144039664711090272) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3473755) (lf 7305631306099873546252) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597575) (lf 139647037456408) (lf 7453205263087864905748) (lf 1597575)) (node (lf 8486322024707295297670) (lf 112162266251288) (lf 118754235842596) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 8486511180285328752694) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192058031) (lf 630578717038575624) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293082253) (lf 16644472967) (lf 747680008495218710) (lf 95118293082253)) (node (lf 16040583343) (lf 136354877718552) (lf 909820590197129258) (lf 16040583343)) (node (lf 44535523156041) (lf 1144037459110920256) (lf 44535523156041) (lf 44535523156041)) (node (lf 3293443) (lf 747672307484622856) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 139646432968715) (lf 7969759136447480545306) (lf 14161240211)) (node (lf 102816351084699) (lf 125358554054700) (lf 118759604682840) (lf 102816351084699)) (node (lf 123159866671304) (lf 1008926177526284378) (lf 123159866671304) (lf 123159866671304)) (node (lf 3211569) (lf 7969903241739952013320) (lf 3211569) (lf 3211569))) (node (node (lf 1279038238836817932) (lf 1035951068658057312) (lf 7231979448788838760480) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 139650057355350) (lf 8781623067663315697738) (lf 125908377182341)) (node (lf 15369789603) (lf 1117021365884239974) (lf 15369789603) (lf 15369789603)) (node (lf 3457383) (lf 8781397853597086302220) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483200005) (lf 1035913683047514123) (lf 936849887495585812) (lf 2483200005)) (node (lf 58827831861283) (lf 102258876825624) (lf 7969849215037097885734) (lf 58827831861283)) (node (lf 129207314800843) (lf 900822184887844922) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662138928) (lf 7010429355525432049672) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 253963) (lf 125356540485686) (lf 7305766419586253045782) (lf 253963)) (node (lf 1080961229026328720) (lf 85767678853148) (lf 7453367408067613327408) (lf 1080961229026328720)) (node (lf 114912858317001) (lf 1008922878186094664) (lf 114912858317001) (lf 114912858317001)) (node (lf 3211535) (lf 8191102041038283653128) (lf 3211535) (lf 3211535))) (node (node (lf 7822230220957683957892) (lf 125358016913484) (lf 7674701303260138422298) (lf 7822230220957683957892)) (node (lf 96111964126363120197550110) (lf 1144050656337707052) (lf 8781541996272953114686) (lf 96111964126363120197550110)) (node (lf 122060489244826) (lf 139654621462654) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375425) (lf 7010429357724455305228) (lf 3375425) (lf 3375425))) (node (node (lf 6375596059) (lf 131956697071627) (lf 7674755349754201849888) (lf 6375596059)) (node (lf 56630687883331) (lf 16644866228) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808136231) (lf 122055186694156) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457393) (lf 909828289194442764) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1237127) (lf 981879282806915083) (lf 909808495569223700) (lf 1237127)) (node (lf 8633913991695816810634) (lf 109956934729752) (lf 8191291208715307974694) (lf 8633913991695816810634)) (node (lf 1495239061920055308) (lf 1144016568389910586) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16712130743) (lf 7231799291609604079624) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 1008908580441292858) (lf 8781541974282720559126) (lf 1140957193)) (node (lf 1499191) (lf 1117015863359963164) (lf 1071953475720249392) (lf 1499191)) (node (lf 8855446076609906933904) (lf 8634112164368642523208) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3162395) (lf 792708308187611144) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768329) (lf 139652204838923) (lf 936833391868379162) (lf 18143619768329)) (node (lf 4765294659) (lf 123157382692928) (lf 7674737355146901635140) (lf 4765294659)) (node (lf 140202833862875) (lf 1144046255204073558) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260747) (lf 675616916899020812) (lf 3260747) (lf 3260747))) (node (node (lf 87046201075363972919787536) (lf 1080992562758418538) (lf 855777391849848868) (lf 87046201075363972919787536)) (node (lf 44535120453701) (lf 8264979114614571089974) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 13556596772) (lf 62129454243913) (lf 62129454243913)) (node (lf 126452897726475) (lf 7969885229540465754124) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 286739) (lf 119856096296984) (lf 8191029990041315360788) (lf 286739)) (node (lf 30239724199971) (lf 819749693805658136) (lf 909834881834975268) (lf 30239724199971)) (node (lf 114912455614661) (lf 1117004869988352054) (lf 114912455614661) (lf 114912455614661)) (node (lf 1957999) (lf 13556842570) (lf 1957999) (lf 1957999))) (node (node (lf 1269899) (lf 112162266251275) (lf 8191075027137100775446) (lf 1269899)) (node (lf 4228243495) (lf 1144034160575987736) (lf 7969849217236121141290) (lf 4228243495)) (node (lf 14027448523) (lf 139652204838976) (lf 14027448523) (lf 14027448523)) (node (lf 140203773386943) (lf 6125039683181291503624) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1204243) (lf 123154631229504) (lf 792718200034066458) (lf 1204243)) (node (lf 136901614297269) (lf 837764092986343468) (lf 108864000032838) (lf 136901614297269)) (node (lf 1540282755513507910) (lf 136354744336460) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3309863) (lf 7674728314962298044424) (lf 3309863) (lf 3309863))) (node (node (lf 837755303000948874) (lf 1035947767908483083) (lf 8191147090228696973344) (lf 837755303000948874)) (node (lf 117111747289283) (lf 123159530864736) (lf 8191327255104513048646) (lf 117111747289283)) (node (lf 123710025179297) (lf 9372026976508780085344) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244383) (lf 855760899175383052) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1335443) (lf 98966515712011) (lf 909808493555646484) (lf 1335443)) (node (lf 12416589961) (lf 15302295576) (lf 7453250308979743342630) (lf 12416589961)) (node (lf 1663051) (lf 1035953270835429430) (lf 1663051) (lf 1663051)) (node (lf 9372026984762366017742) (lf 7010393326728413020168) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112710479093893) (lf 139650057355275) (lf 7010555464011580047382) (lf 112710479093893)) (node (lf 62125695672337) (lf 139654620758040) (lf 891813893100847152) (lf 62125695672337)) (node (lf 62127843434569) (lf 1080990361923141696) (lf 62127843434569) (lf 62127843434569)) (node (lf 3383707) (lf 891787497707962376) (lf 3383707) (lf 3383707))) (node (node (lf 1243006692703223812) (lf 981894679258415176) (lf 7010555466210603302938) (lf 1243006692703223812)) (node (lf 102816283967642) (lf 1144008871808516140) (lf 130854232637544) (lf 102816283967642)) (node (lf 1117015867454554312) (lf 136354475966560) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3424567) (lf 7969930263337716285448) (lf 3424567) (lf 3424567))) (node (node (lf 88521223348365) (lf 1053965467436007520) (lf 8191210140623480274976) (lf 88521223348365)) (node (lf 8412670170696942895236) (lf 1080983769416859738) (lf 8191327260602071187536) (lf 8412670170696942895236)) (node (lf 15772442819) (lf 1117024664687607914) (lf 15772442819) (lf 15772442819)) (node (lf 3342697) (lf 7453250294686092181516) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10000343173) (lf 136349911965724) (lf 7305766418486741418004) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 1144016568389681176) (lf 7305793449980110340134) (lf 90068884532267569981440010)) (node (lf 8634058124478226456714) (lf 125356808339514) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507191877809) (lf 7969660047360073564168) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723245044590002182) (lf 1080963973643681803) (lf 8191210135125922136086) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 1053928081825726492) (lf 891809490222497840) (lf 12148170899)) (node (lf 123709085556937) (lf 136353670561864) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326223) (lf 7010528434717234380808) (lf 3326223) (lf 3326223))) (node (node (lf 30238650343447) (lf 1080976068271767563) (lf 882790196339834906) (lf 30238650343447)) (node (lf 105015911309487) (lf 1008906384169500726) (lf 909831585313407038) (lf 105015911309487)) (node (lf 1826911) (lf 136354072313942) (lf 1826911) (lf 1826911)) (node (lf 3522881) (lf 666609717644263436) (lf 3522881) (lf 3522881))) (node (node (lf 1318945) (lf 139653278580747) (lf 8781559994178788212768) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 136354878357606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526567) (lf 111060741341206) (lf 131407143526567) (lf 131407143526567)) (node (lf 3187075) (lf 7231979437793722482700) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271621) (lf 125355868651531) (lf 8191327227616722354196) (lf 13745036271621)) (node (lf 26941055131685) (lf 136352864206872) (lf 8781650069469870669862) (lf 26941055131685)) (node (lf 114912724033677) (lf 1144039662160953402) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144050661371723958) (lf 7969669054559328321544) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 2214731785) (lf 1035930178205564986) (lf 909809595080851478) (lf 2214731785)) (node (lf 105015777091763) (lf 1117019161894895644) (lf 936853188446388286) (lf 105015777091763)) (node (lf 14295916691) (lf 8855491107652069310536) (lf 14295916691) (lf 14295916691)) (node (lf 3293467) (lf 909828288926007304) (lf 3293467) (lf 3293467))) (node (node (lf 48930482233365) (lf 123151745466379) (lf 101165807468576) (lf 48930482233365)) (node (lf 13624713411) (lf 16644472896) (lf 8781541999571487998020) (lf 13624713411)) (node (lf 139653010940122) (lf 8855446081551400173658) (lf 139653010940122) (lf 139653010940122)) (node (lf 3457357) (lf 6272586616372495335436) (lf 3457357) (lf 3457357))) (node (node (lf 15033704604) (lf 1144042957541720170) (lf 93465468026916) (lf 15033704604)) (node (lf 48933703852103) (lf 900819985864589366) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 111062083518506) (lf 1925227) (lf 1925227)) (node (lf 85771235328024) (lf 7674755338759085572108) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 1106053) (lf 15301926936) (lf 7010456383720266088468) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 981879282806915096) (lf 999907975236206628) (lf 88859811120685952352403462)) (node (lf 114912455614601) (lf 1080980471016194102) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856897071) (lf 122060286967896) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 24740957921293) (lf 12080734294) (lf 792716001010810902) (lf 24740957921293)) (node (lf 11879702695) (lf 1080987063388209176) (lf 7453367404769078444074) (lf 11879702695)) (node (lf 13893198023) (lf 139646433148992) (lf 13893198023) (lf 13893198023)) (node (lf 2040049) (lf 7231844327605877866504) (lf 2040049) (lf 2040049))) (node (node (lf 10134659219) (lf 126450682822667) (lf 7453232287984164061210) (lf 10134659219)) (node (lf 1531963) (lf 125355868815404) (lf 999910180299456586) (lf 1531963)) (node (lf 53332287348761) (lf 9372026965513663807564) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244331) (lf 8781532959386884407304) (lf 3244331) (lf 3244331))) (node (node (lf 981886983751221386) (lf 1080983764853276683) (lf 882806692772347936) (lf 981886983751221386)) (node (lf 125907840344261) (lf 16644735156) (lf 8781650087062056714310) (lf 125907840344261)) (node (lf 15101272273) (lf 136354878750822) (lf 15101272273) (lf 15101272273)) (node (lf 3375457) (lf 76972793561100) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 85766202163211) (lf 7453250299084138692628) (lf 1089541)) (node (lf 12349390984) (lf 139650057355288) (lf 909828290939273254) (lf 12349390984)) (node (lf 99740291233317385788735498) (lf 1144039661892517942) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9372026984762097385646) (lf 7674476113383164837896) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7526974222789667537028) (lf 100064618348598) (lf 882806692101259286) (lf 7526974222789667537028)) (node (lf 11216124835161333678096) (lf 125356406439964) (lf 999900284157935664) (lf 11216124835161333678096)) (node (lf 62128917192781) (lf 136355548889152) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260681) (lf 6272640657369000624136) (lf 3260681) (lf 3260681))) (node (node (lf 99516339626117) (lf 1053952273028038728) (lf 8781442897289941483546) (lf 99516339626117)) (node (lf 35738356244527) (lf 8855446056262632734764) (lf 7969876249829001691198) (lf 35738356244527)) (node (lf 190221820583962) (lf 1053968770869837926) (lf 190221820583962) (lf 190221820583962)) (node (lf 3473723) (lf 972852293282758664) (lf 3473723) (lf 3473723))) (node (node (lf 86321998758028) (lf 136354475368544) (lf 7453367399271520305184) (lf 86321998758028)) (node (lf 43435608825923) (lf 1035951071677956192) (lf 999917871512141912) (lf 43435608825923)) (node (lf 1876194) (lf 111059801817096) (lf 1876194) (lf 1876194)) (node (lf 3457387) (lf 8781415867995595816972) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221666949) (lf 819749699509993516) (lf 7453376399873705295892) (lf 13221666949)) (node (lf 129204227498147) (lf 15301345304) (lf 7969885243834116915238) (lf 129204227498147)) (node (lf 44535388921925) (lf 8855337977568157040698) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 5682272789415183171592) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 1144014369366392843) (lf 7453367393773962166294) (lf 1695889)) (node (lf 12550824099) (lf 1117002669220233244) (lf 909823888732012592) (lf 12550824099)) (node (lf 132505178579089) (lf 136352864321608) (lf 132505178579089) (lf 132505178579089)) (node (lf 3326229) (lf 8191120055436793167880) (lf 3326229) (lf 3326229))) (node (node (lf 84023517546408279848181766) (lf 1144026464867303500) (lf 891797395594592282) (lf 84023517546408279848181766)) (node (lf 139650796044462) (lf 900822192135667770) (lf 8781587032269226901566) (lf 139650796044462)) (node (lf 69825498701911) (lf 136354475016278) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162439) (lf 6493929530858903093260) (lf 3162439) (lf 3162439))) (node (node (lf 35736342732817) (lf 1080990361923141643) (lf 8191327234213792120864) (lf 35736342732817)) (node (lf 127007486189767) (lf 136355549446256) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143297191) (lf 114359544709146) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 8191210129628363997196) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143286557491204) (lf 1080958477897957420) (lf 5903651740395191353366) (lf 9740205143286557491204)) (node (lf 1351106279510458380) (lf 136353132675096) (lf 7453277332776530870314) (lf 1351106279510458380)) (node (lf 114362968211596) (lf 9372026955618059157562) (lf 114362968211596) (lf 114362968211596)) (node (lf 16711884985) (lf 5903651732698609958920) (lf 16711884985) (lf 16711884985))) (node (node (lf 5436088337) (lf 1080966174479351866) (lf 936831192845123606) (lf 5436088337)) (node (lf 135802102669463) (lf 918833291573428268) (lf 1071961177267748926) (lf 135802102669463)) (node (lf 119311307530437) (lf 9372026963314640552008) (lf 119311307530437) (lf 119311307530437)) (node (lf 3490077) (lf 101164197412872) (lf 3490077) (lf 3490077))) (node (node (lf 10330573011789929414664) (lf 126450683002891) (lf 7969741125347505913888) (lf 10330573011789929414664)) (node (lf 14161600707) (lf 1008916279774150728) (lf 8191291225207982391364) (lf 14161600707)) (node (lf 1843297) (lf 136354744451162) (lf 1843297) (lf 1843297)) (node (lf 3211601) (lf 7453178237092054122508) (lf 3211601) (lf 3211601))) (node (node (lf 2885984291) (lf 139654620831870) (lf 972874282441244708) (lf 2885984291)) (node (lf 48933166964745) (lf 1008906378532094006) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545428901930) (lf 13960151120) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 100064886702104) (lf 8781559983183671934988) (lf 100064886702104) (lf 100064886702104)))))) (node (node (node (node (node (lf 90117) (lf 9328656408) (lf 5682272796012252938260) (lf 90117)) (node (lf 12013887651) (lf 85767678558232) (lf 122058139484196) (lf 12013887651)) (node (lf 57730333745221) (lf 136351656181814) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407411765419) (lf 122058542137406) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 900799099506311300) (lf 100067638165515) (lf 6125039690877872898070) (lf 900799099506311300)) (node (lf 11611226252) (lf 119852807929880) (lf 909828291207708714) (lf 11611226252)) (node (lf 7449747535) (lf 125358016397376) (lf 7449747535) (lf 7449747535)) (node (lf 210015244632126) (lf 7231817306008113594376) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 14026940557) (lf 112155286831115) (lf 1071939182069088278) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 6863008545114027376684) (lf 999906881764573252) (lf 7010591510958326464662)) (node (lf 118761551708308) (lf 1008918473160179788) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277089) (lf 7674701293364533772296) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 139647037456470) (lf 8191120068630932701216) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 1144024268595511368) (lf 7969903275824812474438) (lf 1613893)) (node (lf 1585320401457315920) (lf 1053967672163516512) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359067) (lf 6272613637970259607564) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1138823) (lf 131948911722507) (lf 828750302298767380) (lf 1138823)) (node (lf 15503581351) (lf 136350984929304) (lf 111057654333476) (lf 15503581351)) (node (lf 119311039013001) (lf 8855419040162426601526) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192090831) (lf 5534653800828964536328) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81000833945388945089052676) (lf 126455917625355) (lf 7453232285785140805654) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 16644866072) (lf 7674755355251759988778) (lf 16040452267)) (node (lf 16040845519) (lf 1053965465221333056) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 8191075019440519381000) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 131950724382784) (lf 7010528444612839030810) (lf 12013723795)) (node (lf 172627285327898) (lf 1026932876769853484) (lf 114361558171728) (lf 172627285327898)) (node (lf 136903762026697) (lf 131955623329878) (lf 136903762026697) (lf 136903762026697)) (node (lf 3457325) (lf 891787499989942280) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 1144034161448697946) (lf 999900283084193824) (lf 18143888187405)) (node (lf 125908377247941) (lf 128654940913750) (lf 8781587038866296668234) (lf 125908377247941)) (node (lf 15504023779) (lf 136355549839472) (lf 15504023779) (lf 15504023779)) (node (lf 3539297) (lf 7453232280287582666764) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409392645) (lf 1008892084880637963) (lf 882806691967041556) (lf 1409392645)) (node (lf 32438613270563) (lf 125356539822104) (lf 1071957877524906022) (lf 32438613270563)) (node (lf 129207314784459) (lf 1117024661197946934) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856716849) (lf 5903624711100845686792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253969) (lf 116560447463478) (lf 999900282413105174) (lf 253969)) (node (lf 16174686381) (lf 9371765730346996776988) (lf 8191210149419573297200) (lf 16174686381)) (node (lf 101553901350691461298487312) (lf 1117004871196311624) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3244301) (lf 7453232278088559411208) (lf 3244301) (lf 3244301))) (node (node (lf 954848892909928580) (lf 981896874993221643) (lf 7231979445490303877146) (lf 954848892909928580)) (node (lf 69823350956087) (lf 1117019162968637484) (lf 7969885257028256448574) (lf 69823350956087)) (node (lf 122610245001371) (lf 1144042962440667242) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277119) (lf 5534689831825006821388) (lf 3277119) (lf 3277119))) (node (node (lf 6375612447) (lf 128658162139147) (lf 7969885240535582031904) (lf 6375612447)) (node (lf 56630687899719) (lf 126459139489894) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 108861046964236) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342703) (lf 792710507210866700) (lf 3342703) (lf 3342703)))) (node (node (node (lf 319495) (lf 900814492802809900) (lf 7674755343157132083220) (lf 319495)) (node (lf 129205167022243) (lf 139646432968728) (lf 8191264187117543702566) (lf 129205167022243)) (node (lf 12248998395249496195084) (lf 136353670447162) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 135255098540210) (lf 6493929528659879837704) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695919) (lf 102260353220619) (lf 7969885235038023893014) (lf 1695919)) (node (lf 101167217918100) (lf 8486511165991677591580) (lf 972874283515314224) (lf 101167217918100)) (node (lf 8265082710607389065360) (lf 1117015866312753224) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293463) (lf 7453277314084833198088) (lf 3293463) (lf 3293463))) (node (node (lf 18143619768341) (lf 126458065109003) (lf 909811794104107034) (lf 18143619768341)) (node (lf 175926223028256) (lf 14228553792) (lf 8781650082664010203198) (lf 175926223028256)) (node (lf 105785658228184424395685918) (lf 1144040757645852758) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162443) (lf 7453160222693544607756) (lf 3162443) (lf 3162443))) (node (node (lf 87045020344130017658339344) (lf 1144040757645852683) (lf 855775192826560548) (lf 87045020344130017658339344)) (node (lf 1035941177416278150) (lf 954865387798216758) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108012517094375590) (lf 111061412429856) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539327) (lf 882782499758440460) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 14228217880) (lf 7010438369321756573716) (lf 155659)) (node (lf 1315075282931302404) (lf 1080949679992307736) (lf 972881979022753828) (lf 1315075282931302404)) (node (lf 48933703852041) (lf 9371846809433940754486) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857655943338) (lf 122059079008326) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 352267) (lf 12080734272) (lf 7305631311597431685142) (lf 352267)) (node (lf 4228259887) (lf 1008926169741606936) (lf 1071957877793341482) (lf 4228259887)) (node (lf 6375989319) (lf 128657088397376) (lf 6375989319) (lf 6375989319)) (node (lf 17114718431) (lf 8191047997842755108872) (lf 17114718431) (lf 17114718431))) (node (node (lf 11879587985) (lf 119852807749643) (lf 7453205266386399789082) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 8855256905078282829868) (lf 936857586492899398) (lf 9076653869361651826838)) (node (lf 52232775720983) (lf 8634085144969901506636) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211559) (lf 8781505937789120135176) (lf 3211559) (lf 3211559))) (node (node (lf 120407060603027) (lf 1008926169741606923) (lf 7453277327278972731424) (lf 120407060603027)) (node (lf 112713432342723) (lf 136353133527116) (lf 8191291226307494019142) (lf 112713432342723)) (node (lf 1585320401054597152) (lf 8855473106447699329120) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490139) (lf 7453205258689818394636) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 139646432641035) (lf 7969714097152671875092) (lf 1204363)) (node (lf 12416589991) (lf 14228553752) (lf 130849266532388) (lf 12416589991)) (node (lf 972888033719779464) (lf 8855446061760190873654) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 140203773485287) (lf 6124949611188743929864) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 112710479126669) (lf 16644472843) (lf 6494019608349008805910) (lf 112710479126669)) (node (lf 1450033) (lf 136355146186776) (lf 8781559999676346351658) (lf 1450033)) (node (lf 53331750412365) (lf 131956697071680) (lf 53331750412365) (lf 53331750412365)) (node (lf 3318163) (lf 765686706262540296) (lf 3318163) (lf 3318163))) (node (node (lf 7748434236364146507923) (lf 139647305891904) (lf 8191120065332397817882) (lf 7748434236364146507923)) (node (lf 104466155454634) (lf 1080980470345105452) (lf 1071975470918910040) (lf 104466155454634)) (node (lf 136354476007636) (lf 1035947775290556506) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309873) (lf 8191264170624869285896) (lf 3309873) (lf 3309873))) (node (node (lf 88521223397525) (lf 1035951066443415563) (lf 7453340377673756033056) (lf 88521223397525)) (node (lf 8412670172896167502018) (lf 1008926175378800730) (lf 999910174930747466) (lf 8412670172896167502018)) (node (lf 15772475619) (lf 1117024664419172454) (lf 15772475619) (lf 15772475619)) (node (lf 3178857) (lf 828755799320117260) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630683653) (lf 1035913685531148316) (lf 972878684514615316) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1053944574500093976) (lf 8191210143922015158310) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 116560715317306) (lf 129207314768067) (lf 129207314768067)) (node (lf 1657386792661942320) (lf 7305577260705321746440) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 385035) (lf 1035927978913873974) (lf 7453340372176197894166) (lf 385035)) (node (lf 12282405043) (lf 1008892084880932892) (lf 7453376415266868084784) (lf 12282405043)) (node (lf 132505178595533) (lf 125358554284104) (lf 132505178595533) (lf 132505178595533)) (node (lf 3244303) (lf 747672311913824264) (lf 3244303) (lf 3244303))) (node (node (lf 954862087519248516) (lf 1035940071326973963) (lf 8191210137324945391642) (lf 954862087519248516)) (node (lf 96114251527134608856825886) (lf 900819993112412214) (lf 7674755366246876266558) (lf 96114251527134608856825886)) (node (lf 122060489179290) (lf 125358956036182) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408193) (lf 7305577262904345001996) (lf 3408193) (lf 3408193))) (node (node (lf 4228112407) (lf 16644866183) (lf 7969903254934091546656) (lf 4228112407)) (node (lf 56630687948871) (lf 139653279023230) (lf 56630687948871) (lf 56630687948871)) (node (lf 1612349146718330950) (lf 111060607123476) (lf 1612349146718330950) (lf 1612349146718330950)) (node (lf 3482023) (lf 936849886958714892) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1368199) (lf 981879286095626284) (lf 8781559987581718446100) (lf 1368199)) (node (lf 8633913990596238000266) (lf 1008916274136809496) (lf 8191327237512327004198) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 1026943872825819194) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114783975) (lf 7305586267904576503816) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731789) (lf 125356808290315) (lf 7674755344256643710998) (lf 2214731789)) (node (lf 34638307581975) (lf 9371954881531346681884) (lf 882809992917844030) (lf 34638307581975)) (node (lf 8855446076609772716176) (lf 8855473093253559795784) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3195163) (lf 855785093397463048) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233367) (lf 119852807929867) (lf 8781587012478017601562) (lf 48930482233367)) (node (lf 5033730115) (lf 15302295616) (lf 7969885260326791331908) (lf 5033730115)) (node (lf 140202833862863) (lf 139654620758102) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293515) (lf 8781325796003048243212) (lf 3293515) (lf 3293515))) (node (node (lf 123705863938193) (lf 136355146424426) (lf 891806189405683748) (lf 123705863938193)) (node (lf 48933166964805) (lf 1026922981836144694) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621357445551800392) (lf 12349390886) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 16644136967) (lf 8191246158425383026700) (lf 16644136967) (lf 16644136967))))) (node (node (node (node (lf 548883) (lf 123154362794008) (lf 675621314945531924) (lf 548883)) (node (lf 10846928735012479320070) (lf 837764092583575576) (lf 909835981346619428) (lf 10846928735012479320070)) (node (lf 119310502125765) (lf 116560447062070) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856929895) (lf 118761215164496) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1400971) (lf 14228553863) (lf 720658410730946582) (lf 1400971)) (node (lf 7449468967) (lf 125359358738456) (lf 8191210146121038413866) (lf 7449468967)) (node (lf 14027448519) (lf 15301525568) (lf 14027448519) (lf 14027448519)) (node (lf 2089209) (lf 6493974564656153624584) (lf 2089209) (lf 2089209))) (node (node (lf 1543675923) (lf 15301345291) (lf 909811792090529818) (lf 1543675923)) (node (lf 16711622839) (lf 8855274919476792344620) (lf 1071965575314260038) (lf 16711622839)) (node (lf 1540282755513507862) (lf 1144039663368912972) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3326247) (lf 7969876220142187741192) (lf 3326247) (lf 3326247))) (node (node (lf 981870491076804746) (lf 1035947770391609434) (lf 792721502327144480) (lf 981870491076804746)) (node (lf 125907840311491) (lf 15302557876) (lf 972886378143219782) (lf 125907840311491)) (node (lf 15101321425) (lf 1144050659827368032) (lf 15101321425) (lf 15101321425)) (node (lf 3277151) (lf 891789696731217932) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597587) (lf 98966516621340) (lf 7453232284685629177876) (lf 1597587)) (node (lf 101166882275464) (lf 126455917625368) (lf 8781415882289246978086) (lf 101166882275464)) (node (lf 58829979623499) (lf 1053967669344944182) (lf 58829979623499) (lf 58829979623499)) (node (lf 9372026984762366017710) (lf 7231754255613330292744) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112711552835717) (lf 139650057461886) (lf 7453277321781414592534) (lf 112711552835717)) (node (lf 62126769446929) (lf 1116987276057215004) (lf 909828291610361904) (lf 62126769446929)) (node (lf 62128917192783) (lf 136354877718592) (lf 62128917192783) (lf 62128917192783)) (node (lf 3178761) (lf 909801896485879816) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626131) (lf 1008916276754251848) (lf 7453277323980437848090) (lf 99516339626131)) (node (lf 855786745484361882) (lf 1026940573351362604) (lf 7305793463174249873470) (lf 855786745484361882)) (node (lf 1794139) (lf 1144037464882528352) (lf 1794139) (lf 1794139)) (node (lf 3359035) (lf 8191291192222633558024) (lf 3359035) (lf 3359035))) (node (node (lf 720662262378037388) (lf 1080987063388209163) (lf 855771897110446112) (lf 720662262378037388)) (node (lf 8412670172895966150788) (lf 136354073051226) (lf 972891875701358672) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 1144050660498456682) (lf 15772442787) (lf 15772442787)) (node (lf 3359083) (lf 7969759128750899150860) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 1144000075715018763) (lf 7453340371076686266388) (lf 13221568645)) (node (lf 102816082665643) (lf 109955995140120) (lf 7453367402570055188518) (lf 102816082665643)) (node (lf 8634058123378647646346) (lf 1035930175722225722) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16174948529) (lf 8191020976244990836744) (lf 16174948529) (lf 16174948529))) (node (node (lf 1187979) (lf 136351656763446) (lf 855766399552307222) (lf 1187979)) (node (lf 12550856883) (lf 1080949679992602652) (lf 7674755358550294872112) (lf 12550856883)) (node (lf 132505178579145) (lf 1144030867007455304) (lf 132505178579145) (lf 132505178579145)) (node (lf 3178773) (lf 7305676339897124077576) (lf 3178773) (lf 3178773))) (node (node (lf 47832447000599) (lf 136353133158476) (lf 7453376403172240179226) (lf 47832447000599)) (node (lf 140200551866551) (lf 125356540854326) (lf 7969930293024530235454) (lf 140200551866551)) (node (lf 53332690034775) (lf 125359358738518) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 5682272791614206427148) (lf 3547567) (lf 3547567))) (node (node (lf 18143888220177) (lf 139653278687358) (lf 8191291205416773091360) (lf 18143888220177)) (node (lf 98531217821735768159698950) (lf 1080992565509881962) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 118757322850326) (lf 127008828350631) (lf 127008828350631)) (node (lf 3219847) (lf 7305766414088694906892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9739988966106397196292) (lf 1035922479140667403) (lf 972858890352525332) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 1144024264971190296) (lf 828759099868315690) (lf 26941055131661)) (node (lf 114362968260804) (lf 8855473085556978401338) (lf 114362968260804) (lf 114362968260804)) (node (lf 16712130777) (lf 8191029983444245594120) (lf 16712130777) (lf 16712130777))) (node (node (lf 3288473609) (lf 1053944574500093963) (lf 8781559988681230073878) (lf 3288473609)) (node (lf 101717107957911) (lf 1117021360918183964) (lf 972881985465417790) (lf 101717107957911)) (node (lf 14698569923) (lf 1117021363870974024) (lf 14698569923) (lf 14698569923)) (node (lf 3326235) (lf 936849886690279432) (lf 3326235) (lf 3326235))) (node (node (lf 48929945329673) (lf 123154631229526) (lf 909815090625413152) (lf 48929945329673)) (node (lf 14161584323) (lf 918844287226576968) (lf 7674755369545411149892) (lf 14161584323)) (node (lf 1144037465621479630) (lf 1117015867520712794) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3490125) (lf 6493947545257412608012) (lf 3490125) (lf 3490125))) (node (node (lf 123156108116112) (lf 136355549110384) (lf 855780690384781348) (lf 123156108116112)) (node (lf 57729796874311) (lf 116560446881846) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076604459) (lf 104465416306736) (lf 61030076604459) (lf 61030076604459)) (node (lf 94560952975371) (lf 7969903243938975268876) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 1138821) (lf 15301959704) (lf 7305604288900155785236) (lf 1138821)) (node (lf 11745419427) (lf 1008900880973791256) (lf 108858631045156) (lf 11745419427)) (node (lf 119310502125705) (lf 136353670414390) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438324327) (lf 14899019870) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 42333143965709) (lf 119858848129114) (lf 909809593067274262) (lf 42333143965709)) (node (lf 12819243183) (lf 136354475016216) (lf 7453376411968333201450) (lf 12819243183)) (node (lf 14966972619) (lf 125358956036160) (lf 14966972619) (lf 14966972619)) (node (lf 2040033) (lf 7305631303900850290696) (lf 2040033) (lf 2040033))) (node (node (lf 10403094675) (lf 126453166161984) (lf 7674593216869081333786) (lf 10403094675)) (node (lf 34638576050203) (lf 1080958476085624876) (lf 111063023288394) (lf 34638576050203)) (node (lf 48934106505241) (lf 1144050658485190732) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260715) (lf 7453376393276635529224) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 1080983766665396314) (lf 891813892027105312) (lf 1286173)) (node (lf 112713432342661) (lf 139652205281406) (lf 1071965570348154950) (lf 112713432342661)) (node (lf 123709622460577) (lf 1144040764491153510) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408225) (lf 1071933684510392332) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 85771235622940) (lf 765693307493105684) (lf 872488965)) (node (lf 101166882275464) (lf 837769590141796376) (lf 936849888703545382) (lf 101166882275464)) (node (lf 113813212455107) (lf 8855473083357955145782) (lf 113813212455107) (lf 113813212455107)) (node (lf 9372022478413690945710) (lf 7969624018563054534664) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7527046280383705464964) (lf 100059853537291) (lf 891813891356016662) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 136351522717724) (lf 101166881767472) (lf 11879702701)) (node (lf 62128917192777) (lf 1144046255204073536) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293449) (lf 6494001586253917896712) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670533) (lf 1080973870792310856) (lf 855785094605422618) (lf 117108525670533)) (node (lf 35738356244511) (lf 1117015864433705004) (lf 8191237178713918963774) (lf 35738356244511)) (node (lf 1558297154224209946) (lf 1080990368634110054) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3506491) (lf 8781623031379431981064) (lf 3506491) (lf 3506491))) (node (node (lf 87971467526284) (lf 1144037459715145824) (lf 7674728328156437577760) (lf 87971467526284)) (node (lf 47833655337027) (lf 1053965470187470944) (lf 8781650096957661364312) (lf 47833655337027)) (node (lf 15369781444) (lf 9127657480) (lf 15369781444) (lf 15369781444)) (node (lf 3506539) (lf 7010555458514021908492) (lf 3506539) (lf 3506539)))) (node (node (node (lf 882786900221427845) (lf 837764092583575563) (lf 7674737328758622568468) (lf 882786900221427845)) (node (lf 129205167038635) (lf 126450682822680) (lf 8191246172719034187814) (lf 129205167038635)) (node (lf 44535388921869) (lf 9371846811632964010042) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 5903633718300100444168) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1144014370239397942) (lf 7674728322658879438870) (lf 1433739)) (node (lf 12550824083) (lf 136353670201372) (lf 8781560002974881234992) (lf 12550824083)) (node (lf 132506252353737) (lf 1144024264971305032) (lf 132506252353737) (lf 132506252353737)) (node (lf 3162391) (lf 8781415865796572561416) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279781031942) (lf 14228185174) (lf 8781541976481743814682) (lf 84023517546408279781031942)) (node (lf 139650796011694) (lf 102266661683258) (lf 8191327250706466537534) (lf 139650796011694)) (node (lf 52232909938767) (lf 1144037459110920278) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211591) (lf 828744804203675660) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293661) (lf 1080990363735162982) (lf 972865487422292000) (lf 53330676293661)) (node (lf 127007486173379) (lf 1144046258828066928) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805189808295) (lf 130852219371546) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408255) (lf 855760901994168332) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9740205143287027277830) (lf 136350985707564) (lf 7010456384819777716246) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 14227783704) (lf 7969786166841337839658) (lf 97318390292621)) (node (lf 1695823) (lf 1144050657277231162) (lf 1695823) (lf 1695823)) (node (lf 136905708208312) (lf 6125012661583527231496) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5436219409) (lf 136351925231674) (lf 8191327228716233981974) (lf 5436219409)) (node (lf 105015642841255) (lf 116560313548844) (lf 891820490707484740) (lf 105015642841255)) (node (lf 119311307530389) (lf 1144050658216755272) (lf 119311307530389) (lf 119311307530389)) (node (lf 3522845) (lf 1071957875511640072) (lf 3522845) (lf 3522845))) (node (node (lf 10330573015638421438472) (lf 128649974693899) (lf 8191102054232423186464) (lf 10330573015638421438472)) (node (lf 15235342531) (lf 125357748813896) (lf 936856481612562500) (lf 15235342531)) (node (lf 53332690018385) (lf 1144039664308437082) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244369) (lf 7674539165976971395084) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 139654620864638) (lf 96764002959396) (lf 2886000675)) (node (lf 57729259986953) (lf 125356539904054) (lf 57729259986953) (lf 57729259986953)) (node (lf 199018785882154) (lf 14497022040) (lf 199018785882154) (lf 199018785882154)) (node (lf 102258473893899) (lf 8191327223218675843084) (lf 102258473893899) (lf 102258473893899)))))) (node (node (node (node (node (lf 155653) (lf 109960223064088) (lf 5903633724897170210836) (lf 155653)) (node (lf 15235113123) (lf 125354794778648) (lf 12348882980) (lf 15235113123)) (node (lf 48933166948361) (lf 1144014369366474806) (lf 48933166948361) (lf 48933166948361)) (node (lf 129207851638955) (lf 12751536190) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1138699) (lf 100067638861878) (lf 6493974572352735019030) (lf 1138699)) (node (lf 11812577420) (lf 123151745466392) (lf 936849888971980842) (lf 11812577420)) (node (lf 5302214727) (lf 1080976068271767616) (lf 5302214727) (lf 5302214727)) (node (lf 210015244501054) (lf 7305604282303086018568) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 10805715081) (lf 14228185152) (lf 6272613645666841002010) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 819749694476828716) (lf 107764488405060) (lf 9076653869361651925158)) (node (lf 117112082825364) (lf 136353132757068) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195173) (lf 7969849198544423469064) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897477251082) (lf 139646433148939) (lf 828759099197227040) (lf 85232590957989897477251082)) (node (lf 42336097181763) (lf 116561924227148) (lf 909835983359918150) (lf 42336097181763)) (node (lf 1585320401457315872) (lf 1080989269927788640) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391835) (lf 828750301761896460) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204359) (lf 16644104216) (lf 7010483405318030360596) (lf 1204359)) (node (lf 15503646887) (lf 1144008871808172056) (lf 1071967769371164708) (lf 15503646887)) (node (lf 972891882211819716) (lf 9371927874227233570870) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507192090799) (lf 5682227753418909384712) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 81000834017446539126980612) (lf 128654941151338) (lf 7969741119849947774998) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 139653278580760) (lf 7969903260431649685546) (lf 12819226791)) (node (lf 8781650092566125297862) (lf 1080987063388209216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3195139) (lf 720650714149552136) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 16644104256) (lf 7453250302382673575962) (lf 14161207443)) (node (lf 105015911276699) (lf 1117004869317263404) (lf 1071971072872398928) (lf 105015911276699)) (node (lf 136904298930377) (lf 16644735062) (lf 136904298930377) (lf 136904298930377)) (node (lf 3506477) (lf 8781541966586139164680) (lf 3506477) (lf 3506477))) (node (node (lf 1279039888305635348) (lf 125359358738443) (lf 101165808025632) (lf 1279039888305635348)) (node (lf 117111747289221) (lf 131953475846230) (lf 8191327257303536304202) (lf 117111747289221)) (node (lf 15772459235) (lf 1144046262049292400) (lf 15772459235) (lf 15772459235)) (node (lf 3359079) (lf 8191102043237306908684) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483134469) (lf 125354794778635) (lf 891813891221798932) (lf 2483134469)) (node (lf 58827831877675) (lf 136351656099864) (lf 7305766428382346068006) (lf 58827831877675)) (node (lf 120410416439491) (lf 9372026953419035902006) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129454063665) (lf 6124985639985762959368) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385041) (lf 1008906381149601846) (lf 101165136936982) (lf 385041)) (node (lf 132503030833297) (lf 837755296893321244) (lf 855780693203468336) (lf 132503030833297)) (node (lf 101553901350691461298454544) (lf 116561655021640) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293453) (lf 7674593206973476683784) (lf 3293453) (lf 3293453))) (node (node (lf 954862087519248530) (lf 1008918473160097803) (lf 7305766421785276301338) (lf 954862087519248530)) (node (lf 69823350956063) (lf 1117021361991925804) (lf 8191246185913173721150) (lf 69823350956063)) (node (lf 120410684874907) (lf 136355549708400) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309887) (lf 5682263784414951669772) (lf 3309887) (lf 3309887))) (node (node (lf 2080595991) (lf 128658162409578) (lf 8191246169420499304480) (lf 2080595991)) (node (lf 47834057990211) (lf 128658162745450) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029942616103) (lf 111060070252556) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375473) (lf 855785093665898508) (lf 3375473) (lf 3375473)))) (node (node (node (lf 581639) (lf 918828887084204043) (lf 7969903248337021779988) (lf 581639)) (node (lf 6862972516324592599178) (lf 918844280247222296) (lf 909818391173873702) (lf 6862972516324592599178)) (node (lf 1495239061920104460) (lf 1144030866067931194) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17114800375) (lf 828744803935240200) (lf 17114800375) (lf 17114800375))) (node (node (lf 927837190414745734) (lf 981886979388424203) (lf 8191246163922941165590) (lf 927837190414745734)) (node (lf 12148162708) (lf 8634085118581622439964) (lf 8781623053369664536624) (lf 12148162708)) (node (lf 8855378520966094717072) (lf 9371954905720602493000) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3326231) (lf 7674638242969750470664) (lf 3326231) (lf 3326231))) (node (node (lf 13745439023113) (lf 16644735111) (lf 8781559990880253329434) (lf 13745439023113)) (node (lf 175926222913568) (lf 12080300096) (lf 1071961172301643838) (lf 175926222913568)) (node (lf 105785658223678075989245982) (lf 136355146186838) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195211) (lf 7674521151578461880332) (lf 3195211) (lf 3195211))) (node (node (lf 87046200935750735069642768) (lf 1144040758518464614) (lf 909818389160312868) (lf 87046200935750735069642768)) (node (lf 1035941177349128326) (lf 837769592020877366) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720617126) (lf 118757993938976) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 9059893259) (lf 7453376395475658784780) (lf 9059893259) (lf 9059893259))))) (node (node (node (node (lf 286731) (lf 9060401176) (lf 7453160227091591118868) (lf 286731)) (node (lf 160531180961796) (lf 136349911056408) (lf 999903577189629988) (lf 160531180961796)) (node (lf 57729796874249) (lf 954875283403014198) (lf 57729796874249) (lf 57729796874249)) (node (lf 129207784521898) (lf 13288407110) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 614411) (lf 109963243479112) (lf 7453205264187376533526) (lf 614411)) (node (lf 3154468903) (lf 125358956036120) (lf 7305766430581369323562) (lf 3154468903)) (node (lf 7449731143) (lf 131955623329856) (lf 7449731143) (lf 7449731143)) (node (lf 17114718399) (lf 693629116385280008) (lf 17114718399) (lf 17114718399))) (node (node (lf 14027071633) (lf 119856096297024) (lf 7674566195271317061658) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 1116992774689177644) (lf 972886383511928902) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 1117015866581188684) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227943) (lf 7305793433487435923464) (lf 3227943) (lf 3227943))) (node (node (lf 120409073885339) (lf 125358956404826) (lf 7674638256163890004000) (lf 120409073885339)) (node (lf 117111478853827) (lf 14228553814) (lf 936857581124190278) (lf 117111478853827)) (node (lf 123710025179345) (lf 9371981940512506298464) (lf 123710025179345) (lf 123710025179345)) (node (lf 3539291) (lf 7969714092754625363980) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 139647305891864) (lf 8191075026037589147668) (lf 1335435)) (node (lf 11879637129) (lf 12080300056) (lf 828755801064947750) (lf 11879637129)) (node (lf 972891882211819656) (lf 1117015865104793654) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407411994831) (lf 6272523563778688778248) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112711552868493) (lf 16644472971) (lf 7010528442413815775254) (lf 112711552868493)) (node (lf 35737416605713) (lf 136355548889112) (lf 8781587021274110623786) (lf 35737416605713)) (node (lf 62127843434573) (lf 16644866112) (lf 62127843434573) (lf 62127843434573)) (node (lf 3449251) (lf 792708304429416456) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 116561655423048) (lf 765696606027989018) (lf 1220629)) (node (lf 104466155454618) (lf 1080958476085805100) (lf 122058139566174) (lf 104466155454618)) (node (lf 136354006204616) (lf 1053962173800071258) (lf 136354006204616) (lf 136354006204616)) (node (lf 3359031) (lf 909801898499457032) (lf 3359031) (lf 3359031))) (node (node (lf 88521223397517) (lf 1035951068926492768) (lf 7674701306558673305632) (lf 88521223397517)) (node (lf 7822338331541218279556) (lf 125358956773466) (lf 8781650089261079969866) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 9372026979807314968678) (lf 15504007363) (lf 15504007363)) (node (lf 3211625) (lf 7010528436916257636364) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630814725) (lf 1053928081825431563) (lf 999900282278887444) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 1080966172666970136) (lf 855775195645329446) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 102260353269818) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194321) (lf 7453151213295266594824) (lf 16175194321) (lf 16175194321))) (node (node (lf 647179) (lf 1035927979182309430) (lf 7674701301061115166742) (lf 647179)) (node (lf 12550840499) (lf 125354795073564) (lf 7674737344151785357360) (lf 12550840499)) (node (lf 123709085573321) (lf 1053958874459881544) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260687) (lf 8781397851398063046664) (lf 3260687) (lf 3260687))) (node (node (lf 1237015) (lf 1035940073810214988) (lf 8781505947684724785178) (lf 1237015)) (node (lf 96114251527134608588390430) (lf 116560447832118) (lf 7969903271426765963326) (lf 96114251527134608588390430)) (node (lf 120410617757850) (lf 1035947767908483158) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473729) (lf 7453151215494289850380) (lf 3473729) (lf 3473729))) (node (node (lf 6375596055) (lf 16644866187) (lf 8191264183819008819232) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 1053968768722354278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1612349146718330918) (lf 87970996813846) (lf 1612349146718330918) (lf 1612349146718330918)) (node (lf 3252619) (lf 999900281742016524) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 1008900880973791243) (lf 7969930269934786052116) (lf 1630343)) (node (lf 8633913991695749628042) (lf 125357747929112) (lf 972868785957175334) (lf 8633913991695749628042)) (node (lf 114912724082829) (lf 9371954898024021098554) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114783927) (lf 7453160220494521352200) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473613) (lf 125356808953914) (lf 7969903249436533407766) (lf 3288473613)) (node (lf 170428463505446) (lf 1080989265364385820) (lf 891817192172601406) (lf 170428463505446)) (node (lf 14698586323) (lf 1117019164847685704) (lf 14698586323) (lf 14698586323)) (node (lf 3244315) (lf 882806691161735176) (lf 3244315) (lf 3244315))) (node (node (lf 48929945346057) (lf 119856096297046) (lf 972862188887408666) (lf 48929945346057)) (node (lf 5033746499) (lf 126455917625408) (lf 8191246189211708604484) (lf 5033746499)) (node (lf 140202699612367) (lf 1026943874973302874) (lf 140202699612367) (lf 140202699612367)) (node (lf 3342667) (lf 693631310845132812) (lf 3342667) (lf 3342667))) (node (node (lf 10805805200) (lf 136355146457194) (lf 909820588183601188) (lf 10805805200)) (node (lf 57729259987013) (lf 8486340043499488362550) (lf 57729259987013) (lf 57729259987013)) (node (lf 197919140266056) (lf 111061815083046) (lf 197919140266056) (lf 197919140266056)) (node (lf 16644104203) (lf 891789699013197836) (lf 16644104203) (lf 16644104203))))) (node (node (node (node (lf 548899) (lf 123151744958475) (lf 5903651739295679725588) (lf 548899)) (node (lf 10847144907794593103878) (lf 94562295316504) (lf 936857579513495588) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 981901279213862966) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574827) (lf 122059750096976) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1663115) (lf 14228553867) (lf 8781370837496880168982) (lf 1663115)) (node (lf 7449600047) (lf 1035951066443415576) (lf 855777394668585002) (lf 7449600047)) (node (lf 14966989007) (lf 131948912230464) (lf 14966989007) (lf 14966989007)) (node (lf 2089201) (lf 828750301493461000) (lf 2089201) (lf 2089201))) (node (node (lf 1812111379) (lf 15301959744) (lf 6494001596149522546714) (lf 1812111379)) (node (lf 16711622837) (lf 1116994973712465964) (lf 936859785516154954) (lf 16711622837)) (node (lf 1777753) (lf 8855473095452583051340) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 8191237149027105013768) (lf 3162411) (lf 3162411))) (node (node (lf 981886983818403978) (lf 1053962166686400523) (lf 8781442900588476366880) (lf 981886983818403978)) (node (lf 125908377182403) (lf 128657089003626) (lf 8781623065464292442182) (lf 125908377182403)) (node (lf 123710025113761) (lf 1053968771943579750) (lf 123710025113761) (lf 123710025113761)) (node (lf 3318163) (lf 909804095509135372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 819740903416971292) (lf 747678908983590932) (lf 1597603)) (node (lf 12349472934) (lf 131953475846168) (lf 7453277330577507614758) (lf 12349472934)) (node (lf 99739700883462732043010058) (lf 1080989267109216310) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 7305541231908302716936) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112711552966797) (lf 837769590141796363) (lf 7969786155846221561878) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 116560313417756) (lf 936849889374634032) (lf 11215908654132681342992)) (node (lf 53331750395977) (lf 1144040757645852736) (lf 53331750395977) (lf 53331750395977)) (node (lf 3211529) (lf 972852292208590856) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 1035937874518523976) (lf 7674638252865355120666) (lf 117108525670547)) (node (lf 1564735) (lf 1117012565898772524) (lf 7453367415764194721854) (lf 1564735)) (node (lf 52232909840411) (lf 128658163007594) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391803) (lf 936823496263729160) (lf 3391803) (lf 3391803))) (node (node (lf 87971467575444) (lf 1080987065200279648) (lf 8781505950983259668512) (lf 87971467575444)) (node (lf 8412670172896167501956) (lf 1144034164200161370) (lf 8781623070961850581072) (lf 8412670172896167501956)) (node (lf 8634112179769926238370) (lf 1144050660901109872) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391851) (lf 8191120057635816423436) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 1144000076588236828) (lf 7674701299961603538964) (lf 10000375941)) (node (lf 129204361732267) (lf 5771886616) (lf 7453376409769309945894) (lf 129204361732267)) (node (lf 8634058124478159274122) (lf 136351924617274) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507124760752) (lf 666607518621007880) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1187975) (lf 136351656796214) (lf 8781505945485701529622) (lf 1187975)) (node (lf 12282388643) (lf 136349911351324) (lf 7969903263730184568880) (lf 12282388643)) (node (lf 114912724066449) (lf 981894675970048072) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195157) (lf 7453250292487068925960) (lf 3195157) (lf 3195157))) (node (node (lf 84022336846697872777953286) (lf 136353133191244) (lf 7674737332057157451802) (lf 84022336846697872777953286)) (node (lf 105015844192430) (lf 1080963978207559734) (lf 8191291221909447508030) (lf 105015844192430)) (node (lf 53332690034767) (lf 1035951066443415638) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195205) (lf 675616912335618060) (lf 3195205) (lf 3195205))) (node (node (lf 35736342732825) (lf 1053968763756265483) (lf 936836690403262496) (lf 35736342732825)) (node (lf 113812943986883) (lf 136355146793066) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941383) (lf 93468823470106) (lf 135805726941383) (lf 135805726941383)) (node (lf 3416479) (lf 7453340366678639755276) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760533807327459983364) (lf 1035922481624170540) (lf 999880488116797460) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 1008918473160097816) (lf 7010555475006696325162) (lf 24741897609229)) (node (lf 114362968260748) (lf 9371981919621785370682) (lf 114362968260748) (lf 114362968260748)) (node (lf 16712130745) (lf 675614717875765256) (lf 16712130745) (lf 16712130745))) (node (node (lf 5435957257) (lf 1053944576715079738) (lf 7969930271034297679894) (lf 5435957257)) (node (lf 105015777091751) (lf 1117024659453116444) (lf 999903583229689918) (lf 105015777091751)) (node (lf 14698569875) (lf 9371999941716876279880) (lf 14698569875) (lf 14698569875)) (node (lf 3375389) (lf 972878683709308936) (lf 3375389) (lf 3375389))) (node (node (lf 48930482233353) (lf 15301959766) (lf 972865486348124192) (lf 48930482233353)) (node (lf 15235326147) (lf 116561655791688) (lf 909834883848290372) (lf 15235326147)) (node (lf 139653010940110) (lf 1053967671760863322) (lf 139653010940110) (lf 139653010940110)) (node (lf 3539277) (lf 7010456379322219577356) (lf 3539277) (lf 3539277))) (node (node (lf 15033704592) (lf 1144046255204073483) (lf 891809487940616228) (lf 15033704592)) (node (lf 44535120453641) (lf 100061330014262) (lf 44535120453641) (lf 44535120453641)) (node (lf 199018987479114) (lf 111062486171696) (lf 199018987479114) (lf 199018987479114)) (node (lf 12080701464) (lf 8191264172823892541452) (lf 12080701464) (lf 12080701464))))) (node (node (node (node (lf 1204357) (lf 126452897726488) (lf 7453178241490100633620) (lf 1204357)) (node (lf 12282290339) (lf 125355868651544) (lf 936859778536783908) (lf 12282290339)) (node (lf 119311039013061) (lf 1144030865799495734) (lf 119311039013061) (lf 119311039013061)) (node (lf 110620845065368920025317422) (lf 130856782774366) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 42333143932933) (lf 119858847760395) (lf 972859988789985302) (lf 42333143932933)) (node (lf 16040468655) (lf 1144037459110920216) (lf 7674737340853250474026) (lf 16040468655)) (node (lf 16040714443) (lf 136354072313920) (lf 16040714443) (lf 16040714443)) (node (lf 1974497) (lf 7453205256490795139080) (lf 1974497) (lf 1974497))) (node (node (lf 12013707411) (lf 128649974513675) (lf 8191102050933888303130) (lf 12013707411)) (node (lf 172627486793770) (lf 136350985093164) (lf 1071967774337515594) (lf 172627486793770)) (node (lf 53332287234073) (lf 119860995244118) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309867) (lf 7674737322161552801800) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 136354072682586) (lf 909828290536620064) (lf 18143888236565)) (node (lf 125908377215173) (lf 119858847760470) (lf 7969930299621600002122) (lf 125908377215173)) (node (lf 15101272225) (lf 1080992568731107434) (lf 15101272225) (lf 15101272225)) (node (lf 3440993) (lf 6272640659568023879692) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409359877) (lf 918820090991050763) (lf 7010555462912068419604) (lf 1409359877)) (node (lf 12349472904) (lf 100059853537304) (lf 972878685722574886) (lf 12349472904)) (node (lf 120410416455883) (lf 1117019163639726134) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 8190984947447971807240) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980976582794) (lf 100064886784054) (lf 909828289865531414) (lf 7527046286980976582794)) (node (lf 132503030849709) (lf 6863008536317934354460) (lf 7305766433879904206896) (lf 132503030849709)) (node (lf 101553901350691461298487368) (lf 139654620758080) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 3326217) (lf 7010510420318724866056) (lf 3326217) (lf 3326217))) (node (node (lf 117110136348821) (lf 136352864723016) (lf 909828290133966874) (lf 117110136348821)) (node (lf 69823350956091) (lf 9371954890327439704108) (lf 882809987549134910) (lf 69823350956091)) (node (lf 190221619118106) (lf 136354878619750) (lf 190221619118106) (lf 190221619118106)) (node (lf 3522875) (lf 999873891047030792) (lf 3522875) (lf 3522875))) (node (node (lf 2214846491) (lf 1144037459110920203) (lf 882793494874718240) (lf 2214846491)) (node (lf 56629748359235) (lf 1080987067951743072) (lf 1071975465952804952) (lf 56629748359235)) (node (lf 15369781444) (lf 84671790792716) (lf 15369781444) (lf 15369781444)) (node (lf 3539307) (lf 7305703363693911605260) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1105927) (lf 837764098019508268) (lf 7969885233938512265236) (lf 1105927)) (node (lf 102816082649251) (lf 128649974513688) (lf 891803992664358950) (lf 102816082649251)) (node (lf 42336231399437) (lf 8855355991966666555450) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 675614713312362504) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 102258876825611) (lf 882787997316579350) (lf 1695883)) (node (lf 6863008549520194945170) (lf 1008892084881113116) (lf 7969930285327948841008) (lf 6863008549520194945170)) (node (lf 123709085524113) (lf 8265123239698251857992) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211543) (lf 7010555456314998652936) (lf 3211543) (lf 3211543))) (node (node (lf 100065692762246) (lf 123159530496096) (lf 7674755346455666966554) (lf 100065692762246)) (node (lf 1144019321196298414) (lf 1008908583192756282) (lf 972881980096708670) (lf 1144019321196298414)) (node (lf 69825364451415) (lf 131956697071702) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227975) (lf 7010438364923710062604) (lf 3227975) (lf 3227975))) (node (node (lf 35736342700049) (lf 136354877988966) (lf 8781623044573571514400) (lf 35736342700049)) (node (lf 927851487757353094) (lf 139654621200510) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1108016365720846534) (lf 12349341728) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3441023) (lf 8781505939988143390732) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9731907717) (lf 1144008871808172043) (lf 7453178242589612261398) (lf 9731907717)) (node (lf 11812577450) (lf 119860995244056) (lf 792726999885283370) (lf 11812577450)) (node (lf 5436465227) (lf 125357747929152) (lf 5436465227) (lf 5436465227)) (node (lf 2089087) (lf 6272586614173472079880) (lf 2089087) (lf 2089087))) (node (node (lf 9731940489) (lf 1144016568389681163) (lf 972859989864153110) (lf 9731940489)) (node (lf 105015642841239) (lf 1008905284121002028) (lf 909834889216999492) (lf 105015642841239)) (node (lf 117112149942421) (lf 981901280690257996) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 7231979435594699227144) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 131948912230411) (lf 828755800662294560) (lf 1269787)) (node (lf 14161633475) (lf 1053952276047937608) (lf 972885278631592004) (lf 14161633475)) (node (lf 53332690018337) (lf 9371981937213971415130) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342673) (lf 8191048000041778364428) (lf 3342673) (lf 3342673))) (node (node (lf 11476983971) (lf 774704900767711256) (lf 104465953177636) (lf 11476983971)) (node (lf 48933703852101) (lf 1035927976698970166) (lf 48933703852101) (lf 48933703852101)) (node (lf 1630363545428901930) (lf 15973417070) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 102263909990424) (lf 972854492306014220) (lf 102263909990424) (lf 102263909990424)))))) (node (node (node (node (node (lf 286725) (lf 109960491499544) (lf 6272568606372032331796) (lf 286725)) (node (lf 1017911383730471075) (lf 1035913683047514136) (lf 130854232637476) (lf 1017911383730471075)) (node (lf 57729259970569) (lf 1026930678417653814) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857656139978) (lf 130854635290686) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 106507) (lf 12080701504) (lf 828750302432985110) (lf 106507)) (node (lf 3288719403) (lf 16643702808) (lf 999900283755282474) (lf 3288719403)) (node (lf 6375989323) (lf 136353132675136) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884026638398) (lf 7453178234893030866952) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 11879456905) (lf 9060401216) (lf 7010483408616565243930) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 954863188103839788) (lf 1071964475802632260) (lf 9076653869361651925142)) (node (lf 118761551593620) (lf 8265123241897275113548) (lf 118761551593620) (lf 118761551593620)) (node (lf 3227941) (lf 8191210127429340741640) (lf 3227941) (lf 3227941))) (node (node (lf 85232590957989897410068490) (lf 139647305891926) (lf 7010555469509138186272) (lf 85232590957989897410068490)) (node (lf 11953832472922519257092) (lf 1008918478797406284) (lf 8781560015069509140550) (lf 11953832472922519257092)) (node (lf 1585320401457250336) (lf 136354744500320) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440987) (lf 7010483400919983849484) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335431) (lf 16644136984) (lf 7305631310497920057364) (lf 1335431)) (node (lf 127005875298467) (lf 109963242962968) (lf 999917870841004068) (lf 127005875298467)) (node (lf 7969930299079227113608) (lf 1026943872557383734) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735783) (lf 5903588682303826657288) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112709673787525) (lf 131953475846155) (lf 8191102048734865047574) (lf 112709673787525)) (node (lf 16040452263) (lf 1080990361923141656) (lf 8191264189316566958122) (lf 16040452263)) (node (lf 1712209) (lf 136354475016256) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 8781370829800298774536) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 16644137024) (lf 7674611231267590848538) (lf 12013756563)) (node (lf 105015911211163) (lf 116559775973420) (lf 999917876880851032) (lf 105015911211163)) (node (lf 1117015867454554312) (lf 139652204838998) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178801) (lf 7674755336560062316552) (lf 3178801) (lf 3178801))) (node (node (lf 1279039888305635340) (lf 125359359090784) (lf 1071957877122252832) (lf 1279039888305635340)) (node (lf 125907840311429) (lf 16644472918) (lf 972888577166475338) (lf 125907840311429)) (node (lf 15369789635) (lf 139654621593726) (lf 15369789635) (lf 15369789635)) (node (lf 3424615) (lf 747674510937079820) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630618117) (lf 1035913685262712860) (lf 909828289731313684) (lf 4630618117)) (node (lf 58827831894059) (lf 1144014369366392856) (lf 7453340380972290916390) (lf 58827831894059)) (node (lf 129206509461699) (lf 1144050657008795702) (lf 129206509461699) (lf 129206509461699)) (node (lf 1657386792662138960) (lf 828743704423596040) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 647185) (lf 1008906378532012043) (lf 1071957876451164182) (lf 647185)) (node (lf 16174686353) (lf 9371783744745506291740) (lf 7305793455477668479024) (lf 16174686353)) (node (lf 101553901350691461164236816) (lf 981901280421822536) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3162383) (lf 7969741112153366380552) (lf 3162383) (lf 3162383))) (node (node (lf 954862087049461892) (lf 125358016397323) (lf 7453340374375221149722) (lf 954862087049461892)) (node (lf 69823216705591) (lf 1117024660526858284) (lf 891817186803892286) (lf 69823216705591)) (node (lf 122060489244874) (lf 1144046260975550576) (lf 122060489244874) (lf 122060489244874)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 131956697260144) (lf 891800694129475616) (lf 4228112411)) (node (lf 56630151012419) (lf 131956697628784) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273252903) (lf 114358605185036) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408241) (lf 882806691430170636) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1122439) (lf 94563771711499) (lf 8191264177221939052564) (lf 1122439)) (node (lf 8633859947400709554314) (lf 116561654906904) (lf 8781559997477323096102) (lf 8633859947400709554314)) (node (lf 1495237412451287052) (lf 1080966172667199546) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712130791) (lf 7010438362724686807048) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 981886982677020730) (lf 891795196571336726) (lf 1187857)) (node (lf 12349513876) (lf 8855446047466539712540) (lf 8781650074967428808752) (lf 12349513876)) (node (lf 8855446076609906966672) (lf 136354744303688) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3424537) (lf 7969786148149640167432) (lf 3424537) (lf 3424537))) (node (node (lf 48929945346069) (lf 16644735115) (lf 8191291202118238208026) (lf 48929945346069)) (node (lf 1597507) (lf 119858847760448) (lf 7453376426261984362564) (lf 1597507)) (node (lf 123710025195727) (lf 136355548889174) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244363) (lf 7969669056758351577100) (lf 3244363) (lf 3244363))) (node (node (lf 87046201075363972919820304) (lf 1080992560946429963) (lf 101166478606372) (lf 87046201075363972919820304)) (node (lf 1646665) (lf 8043618185729653817398) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 10738270240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 123154362793995) (lf 7674737324360576057356) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548875) (lf 119855827861528) (lf 7969669061156398088212) (lf 548875)) (node (lf 1368103) (lf 1144000075715018776) (lf 104460584468516) (lf 1368103)) (node (lf 57730333745161) (lf 1026932877440942134) (lf 57730333745161) (lf 57730333745161)) (node (lf 1071985919098699946) (lf 114362765934666) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1155211) (lf 112162266734668) (lf 7969714098252183502870) (lf 1155211)) (node (lf 4228243499) (lf 136354072313880) (lf 7453340383171314171946) (lf 4228243499)) (node (lf 7449862223) (lf 16644735040) (lf 7449862223) (lf 7449862223)) (node (lf 17114587327) (lf 720650709586149384) (lf 17114587327) (lf 17114587327))) (node (node (lf 14027202705) (lf 123151745286155) (lf 765696601867190298) (lf 14027202705)) (node (lf 12416639157) (lf 9371765739143089799212) (lf 999907981276201030) (lf 12416639157)) (node (lf 52232641372183) (lf 9371954907919625748556) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260711) (lf 7453367386077380771848) (lf 3260711) (lf 3260711))) (node (node (lf 120409073868947) (lf 125358956437594) (lf 7969786161343779700768) (lf 120409073868947)) (node (lf 125907571876035) (lf 119860995981402) (lf 8781587036667273412678) (lf 125907571876035)) (node (lf 15101321433) (lf 1117024664016519264) (lf 15101321433) (lf 15101321433)) (node (lf 3211615) (lf 8781370831999322030092) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 720657311219318804) (lf 1597579)) (node (lf 12416508041) (lf 123157382692888) (lf 7010528451209908797478) (lf 12416508041)) (node (lf 972891882211803272) (lf 9371954895824997842998) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131407411994799) (lf 6493884492663606050824) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 95118293049477) (lf 139650057429118) (lf 7453250300183650320406) (lf 95118293049477)) (node (lf 62126769446957) (lf 1144046255204073496) (lf 855785096081817648) (lf 62126769446957)) (node (lf 53331750412361) (lf 139653278580800) (lf 53331750412361) (lf 53331750412361)) (node (lf 3482023) (lf 855758700152127496) (lf 3482023) (lf 3482023))) (node (node (lf 10182728842672787832836) (lf 109960223178824) (lf 8781415875692177211418) (lf 10182728842672787832836)) (node (lf 104466155389082) (lf 136350985273388) (lf 1071978769453793374) (lf 104466155389082)) (node (lf 136354476007624) (lf 1144034166347645018) (lf 136354476007624) (lf 136354476007624)) (node (lf 3408183) (lf 8781559980984648679432) (lf 3408183) (lf 3408183))) (node (node (lf 86322065875085) (lf 1053965465221333003) (lf 7969849211738563002400) (lf 86322065875085)) (node (lf 8412634141899923931268) (lf 1035947773143072858) (lf 1071967769371410506) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 1144050660230021222) (lf 15504007331) (lf 15504007331)) (node (lf 3309929) (lf 7305676342096147333132) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9463472261) (lf 1080949679992307723) (lf 101165002719252) (lf 9463472261)) (node (lf 90068884532267570048622602) (lf 136351924568088) (lf 8781505954281794551846) (lf 90068884532267570048622602)) (node (lf 8634004080183119200394) (lf 1008908577555349562) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194289) (lf 7674512142180183867400) (lf 16175194289) (lf 16175194289))) (node (node (lf 647199) (lf 1053942375476805643) (lf 7969849206241004863510) (lf 647199)) (node (lf 12148170915) (lf 1035913683047809052) (lf 7969885249331675054128) (lf 12148170915)) (node (lf 132505178595529) (lf 1080980472224153672) (lf 132505178595529) (lf 132505178595529)) (node (lf 3293455) (lf 6494019600652427411464) (lf 3293455) (lf 3293455))) (node (node (lf 30238247673875) (lf 1053954470104891403) (lf 7674728324857902694426) (lf 30238247673875)) (node (lf 96114251522628260181950494) (lf 981884786405228598) (lf 8191264200311683235902) (lf 96114251522628260181950494)) (node (lf 999919527894007962) (lf 1080983764853276758) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506497) (lf 7969660049559096819724) (lf 3506497) (lf 3506497))) (node (node (lf 6375858207) (lf 139653278654590) (lf 909815092638990368) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 1080990366486626406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 104463671476246) (lf 131407143526599) (lf 131407143526599)) (node (lf 3449251) (lf 101164465848332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 1008900883859898412) (lf 936830093333495828) (lf 1122313)) (node (lf 1417261) (lf 1080973869248479256) (lf 999890383721447462) (lf 1417261)) (node (lf 112713566560397) (lf 136354744188986) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 7674521149379438624776) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 1035930175722176523) (lf 8191264178321450680342) (lf 5435957261)) (node (lf 170428463505430) (lf 136354743943196) (lf 909831590682116158) (lf 170428463505430)) (node (lf 14295916739) (lf 9371981927318366765128) (lf 14295916739) (lf 14295916739)) (node (lf 3277083) (lf 891813890416492552) (lf 3277083) (lf 3277083))) (node (node (lf 18143619751945) (lf 123154362794070) (lf 8781650062872800903194) (lf 18143619751945)) (node (lf 13356277955) (lf 131953475846208) (lf 891820485338775620) (lf 13356277955)) (node (lf 123160269373646) (lf 8486511200076538052698) (lf 123160269373646) (lf 123160269373646)) (node (lf 3375437) (lf 6125012663782550487052) (lf 3375437) (lf 3375437))) (node (node (lf 123156108116112) (lf 1144042956669141003) (lf 972870983906312228) (lf 123156108116112)) (node (lf 40136939708425) (lf 1116994974383554614) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621357445551800392) (lf 104465013653546) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 85770966892568) (lf 8781541968785162420236) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154631229464) (lf 6272586620770541846548) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 116559775629336) (lf 972886377069330468) (lf 10847144912193109417990)) (node (lf 119311039013063) (lf 1008922876978135094) (lf 119311039013063) (lf 119311039013063)) (node (lf 69826572574823) (lf 130855843250256) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155085) (lf 12080701526) (lf 765694402843934742) (lf 1155085)) (node (lf 11879702699) (lf 1053965465221333016) (lf 8781505956480817807402) (lf 11879702699)) (node (lf 16040730831) (lf 16643702848) (lf 16040730831) (lf 16040730831)) (node (lf 2089185) (lf 7010483398720960593928) (lf 2089185) (lf 2089185))) (node (node (lf 1812127763) (lf 126452897726528) (lf 7010510430214329516058) (lf 1812127763)) (node (lf 136351858475188) (lf 9371783753541599313964) (lf 972888582535184458) (lf 136351858475188)) (node (lf 53332287348809) (lf 1117024662674341964) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195179) (lf 882780300735184904) (lf 3195179) (lf 3195179))) (node (node (lf 8043618171440365453450) (lf 1053962168901124186) (lf 855785095008075808) (lf 8043618171440365453450)) (node (lf 117111747322053) (lf 131955623886960) (lf 999907975907491910) (lf 117111747322053)) (node (lf 15101321377) (lf 1080990369707851878) (lf 15101321377) (lf 15101321377)) (node (lf 3342687) (lf 972854491231846412) (lf 3342687) (lf 3342687)))) (node (node (node (lf 7158066364012550996100) (lf 837755296490422283) (lf 7010528441314304147476) (lf 7158066364012550996100)) (node (lf 11812520072) (lf 16644472856) (lf 855785095410728998) (lf 11812520072)) (node (lf 99740291179273090748661770) (lf 136354744156214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372026984762365821102) (lf 7453115184498247565320) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 6346382602072256233604) (lf 837769595577647158) (lf 855785094336987158) (lf 6346382602072256233604)) (node (lf 11216124826914795126800) (lf 1008905283047260188) (lf 972878686393663536) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 136355146186816) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227913) (lf 999873890375467016) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283283) (lf 1035937872303685643) (lf 8191147086930162090010) (lf 117110136283283)) (node (lf 35738356244535) (lf 1026943871886295084) (lf 7674728344649111994430) (lf 35738356244535)) (node (lf 190221820584010) (lf 16644866260) (lf 190221820584010) (lf 190221820584010)) (node (lf 3440955) (lf 8191327221019652587528) (lf 3440955) (lf 3440955))) (node (node (lf 87971467575436) (lf 136354475335776) (lf 7305793446681575456800) (lf 87971467575436)) (node (lf 1630279) (lf 125359359426656) (lf 999913473465630800) (lf 1630279)) (node (lf 15369781444) (lf 104462731952136) (lf 15369781444) (lf 15369781444)) (node (lf 3441003) (lf 765688909446594572) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221601413) (lf 98967589584907) (lf 7305793440084505690132) (lf 13221601413)) (node (lf 102815948431523) (lf 123151745286168) (lf 7674737338654227218470) (lf 102815948431523)) (node (lf 1679437) (lf 7527172404258653405242) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 8781316786604770230280) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 1144014369970962486) (lf 7305793441184017317910) (lf 1433745)) (node (lf 12282388627) (lf 1144000075715313692) (lf 8191264192615101841456) (lf 12282388627)) (node (lf 132506252353741) (lf 1008916274136924232) (lf 132506252353741) (lf 132506252353741)) (node (lf 3227925) (lf 7674611221371986198536) (lf 3227925) (lf 3227925))) (node (node (lf 84023517438318590189256710) (lf 1144026463994478603) (lf 8191246166121964421146) (lf 84023517438318590189256710)) (node (lf 139650796044470) (lf 136351657132086) (lf 936853183077679166) (lf 139650796044470)) (node (lf 69825498701915) (lf 1080987063388209238) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342661) (lf 6272568601973985820684) (lf 3342661) (lf 3342661))) (node (node (lf 53328528777241) (lf 1053968765970890854) (lf 8781587015776552484896) (lf 53328528777241)) (node (lf 127007083520195) (lf 1144042960293183594) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941351) (lf 111061009776666) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359103) (lf 7969849200743446724620) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205138888510980100) (lf 1053936880133685292) (lf 1071938082557460500) (lf 9740205138888510980100)) (node (lf 26941055082509) (lf 1080976068271767576) (lf 7305703380186586021930) (lf 26941055082509)) (node (lf 112713499443340) (lf 1117024661466382394) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905775325369) (lf 8781325793804024987656) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288604689) (lf 1080966172666970123) (lf 8191291199919214952470) (lf 3288604689)) (node (lf 105015777091735) (lf 1144050655263965212) (lf 104465953521726) (lf 105015777091735)) (node (lf 981901281160872082) (lf 1117024662405906504) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3473693) (lf 999900281473581064) (lf 3473693) (lf 3473693))) (node (node (lf 10330573015638421454868) (lf 126452897726550) (lf 7453232291282698944544) (lf 10330573015638421454868)) (node (lf 13624729795) (lf 109963243077704) (lf 7969930296323065118788) (lf 13624729795)) (node (lf 139652943790286) (lf 1080989269525135450) (lf 139652943790286) (lf 139652943790286)) (node (lf 3178833) (lf 7305604284502109274124) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 1144046256076603504) (lf 909823886718533668) (lf 2617548835)) (node (lf 57730333745223) (lf 981884780365217846) (lf 57730333745223) (lf 57730333745223)) (node (lf 199018987479082) (lf 13557497930) (lf 199018987479082) (lf 199018987479082)) (node (lf 100064618266648) (lf 909804097522712588) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 1335429) (lf 126450682494987) (lf 7969687075554907602964) (lf 1335429)) (node (lf 15503515811) (lf 1053936877918584856) (lf 972888576092618788) (lf 15503515811)) (node (lf 114912455598217) (lf 1080963973643943990) (lf 114912455598217) (lf 114912455598217)) (node (lf 110621361578709332567638062) (lf 15972810856) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 42334217805837) (lf 123157383012448) (lf 7010510428015306260502) (lf 42334217805837)) (node (lf 11745452199) (lf 126459138850840) (lf 891806191687614506) (lf 11745452199)) (node (lf 14966972615) (lf 125359358738496) (lf 14966972615) (lf 14966972615)) (node (lf 139654621692128) (lf 7674566185375712411656) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 14161191059) (lf 128652189450304) (lf 6494019610548032061466) (lf 14161191059)) (node (lf 172627486793754) (lf 1144008871808335916) (lf 972891881070067792) (lf 172627486793754)) (node (lf 123709622493385) (lf 123159530176598) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375405) (lf 7969885227341442498568) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236557) (lf 136354072715354) (lf 936849888300892192) (lf 18143888236557)) (node (lf 117111478853765) (lf 123157382692950) (lf 8191291228506517274698) (lf 117111478853765)) (node (lf 15101206689) (lf 136355147186282) (lf 15101206689) (lf 15101206689)) (node (lf 3490145) (lf 7010510422517748121612) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483101701) (lf 85767678558219) (lf 7453277320681902964756) (lf 2483101701)) (node (lf 1400875) (lf 900819985864507416) (lf 999900283486847014) (lf 1400875)) (node (lf 120410282221763) (lf 9371981917422762115126) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913489) (lf 5534689829625983565832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980775231620) (lf 900819990092513334) (lf 936849887629803542) (lf 7527046286980775231620)) (node (lf 16174686383) (lf 819740898383806492) (lf 7453340386469849055280) (lf 16174686383)) (node (lf 101553310987325458780586000) (lf 954875284610973768) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178765) (lf 7231871349203642138632) (lf 3178765) (lf 3178765))) (node (node (lf 117110136283269) (lf 1144024265575612488) (lf 936849887898239002) (lf 117110136283269)) (node (lf 35738356211759) (lf 136354744074284) (lf 7453376422963449479230) (lf 35738356211759)) (node (lf 1558297154224209946) (lf 1144040763417411686) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211583) (lf 8781650052977196253192) (lf 3211583) (lf 3211583))) (node (node (lf 2214846487) (lf 126459138850827) (lf 7453376406470775062560) (lf 2214846487)) (node (lf 47834058006599) (lf 136354475704416) (lf 1071978764487688286) (lf 47834058006599)) (node (lf 1876164) (lf 87970325725196) (lf 1876164) (lf 1876164)) (node (lf 3244399) (lf 7453277316283856453644) (lf 3244399) (lf 3244399)))) (node (node (node (lf 73735) (lf 94562295316491) (lf 8191246162823429537812) (lf 73735)) (node (lf 129204361715875) (lf 131948912050200) (lf 7674755353052736733222) (lf 129204361715875)) (node (lf 44535388872717) (lf 1117004870256787514) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 6124994647185017716744) (lf 1859763) (lf 1859763))) (node (node (lf 1433735) (lf 102263910039610) (lf 7453376400973216923670) (lf 1433735)) (node (lf 101716973740181) (lf 136349911531548) (lf 936845486496284720) (lf 101716973740181)) (node (lf 132505178546321) (lf 1117012567777820744) (lf 132505178546321) (lf 132505178546321)) (node (lf 3227927) (lf 7231916385199915925512) (lf 3227927) (lf 3227927))) (node (node (lf 10134634630) (lf 15302557707) (lf 7969903251635556663322) (lf 10134634630)) (node (lf 35738356162593) (lf 136351925567546) (lf 8781623061066245931070) (lf 35738356162593)) (node (lf 69825364451407) (lf 16644866134) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260743) (lf 7231799293808627335180) (lf 3260743) (lf 3260743))) (node (node (lf 53328528744465) (lf 136354877718539) (lf 999887085186564128) (lf 53328528744465)) (node (lf 8486430125394151096454) (lf 837769590544482358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846502) (lf 104464342564896) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3473791) (lf 7305793435686459179020) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13490004101) (lf 1144008872681259052) (lf 8191048005539336503318) (lf 13490004101)) (node (lf 96768634470540) (lf 123159530176536) (lf 8781442906086034505770) (lf 96768634470540)) (node (lf 5436465223) (lf 136352864206912) (lf 5436465223) (lf 5436465223)) (node (lf 69826438225983) (lf 6493947543058389352456) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805715085) (lf 1144016569262653498) (lf 8781623039076013375510) (lf 10805715085)) (node (lf 100617327796375) (lf 125356406571052) (lf 936856486981271620) (lf 100617327796375)) (node (lf 119311307415701) (lf 1008922878454530124) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211553) (lf 7305766411889671651336) (lf 3211553) (lf 3211553))) (node (node (lf 50031738724379) (lf 16644104278) (lf 7010528447911373914144) (lf 50031738724379)) (node (lf 15235375299) (lf 1080973873812209736) (lf 999906876395864132) (lf 15235375299)) (node (lf 53332689952801) (lf 9372026973210245202010) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424599) (lf 693631315408535564) (lf 3424599) (lf 3424599))) (node (node (lf 12013854883) (lf 98966515712024) (lf 111063023042596) (lf 12013854883)) (node (lf 57729796874309) (lf 1053942375476887606) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411962059) (lf 111063425695806) (lf 131407411962059) (lf 131407411962059)) (node (lf 9060220952) (lf 8781650055176219508748) (lf 9060220952) (lf 9060220952)))))))
set_option maxRecDepth 524288 in
private def p36501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fdc34a8c23055e0a045845543aa864464175907caa8702240e3953f2a8348d491890a31f460a2c18d811704e6061c12794c3a9861bbaa9fc1c70112018c14882eb216639b48578f6301e60c6c0fd803b04e6094438c87170e3a1f343e987950d6e1b2439486c500e601dc06882b7056a028405281d507ce11ec31e84b108ae4234875810d09c954f63ca8744984b0a4403181c729de3094a1d54d9a876061ca6c8710984b1c343e6874097cf152c5fb8c25067a0cbc5f3553ba47254e617590bc8edb1d1c3b6553789a611caa9ac7d10dd154ce04380ed04ee011405055318f9a1c1c10554bd802e52f4388552f8226058c0aa552d80660ecaa95c091158954a608d8036aa4f171ca1f4d0b88b2342aa44c3f3291152a6a548250a7a7024c9e953d980a64f62a92c2a30c75079e2bc80fd009e019c0f3819b01721344041552380c60852a90c0fb09020342366c6cd01a1538e03194e2aa3f043c24980e4958b043c24a80e4957b2af41a18ac4aa3b07dc109551b857e0392a8cc2eb2875545e3ac86b2aa2b1d4c3a88364aa27514c3ad5511833607b2a79c36d29e5543e0038072a8cb5194068550d851a50eaa85c75b0ecb1f4c3b2550981260a5c0724451812a1142a83c10101c9541616280e4a8cf0344a33815688ab025422a5501838e0224a80550385d6512aa80c11705d6527aa7fc25100220602a7ec03b014953eea508718a9f31ddc2605445a88a0342368c6d101a153de06886c70fa21acc03b54f580be05a40ab54f38be610e2a78c6c701a150fea1f8214a9cb539406854ed80be53b2a77c31b069101ee02f807aa9db00fc03954eb82d203c4144944aa9d3017c020840700e9539e1af82b8a897017ca3b87950e22084c0088007289551de02f86bb0dc651daa32d465042d539636687438f821d0aa71c117038a022c18d82eb03025344a3486eca89f005c068944f0d4953863ca871ca9bf04640af54dd81c613a20afc06902bd536e08c94aca9b31e5437854d78d920342a28c31b01a251440c054d5a946078aa69d4a10d85534608b815484970c6c12554cf8aa614e2a66c29b06b1532e045824aa9930cf41b054c78fb61cd63ea8734a98b51a438054c38f821c6aa60c2a506b152fe38e87950d8952f63ca86a8a9771f6c3c2c7d50f0952e6a348718a96f1b3c06847818f021e843f0540b8e2a502c15a549183f61ccea48943a8d630d843588732a96b156434254b3868e0c7a3e4c0ff0f9152c624b80e4a95f03f435554ad80d20bdc0ae54ab849a52a6068944f0e2d529e3e88714a94b1f3438654a38e0252863e686b6a927018ca49549f80c20344a33815aa93b1f64399549b821a52662cd81f4a92f0dc423c54718e2e51c415b549580a25002a49c03d00e51b063e986c0a8ff022c03181fb28fe5246126948f8e1652363e98716a8cb5194386548b80c651faa31c1bd033e034405186c70fa21afa355c08f009e02da351c7090e221a8c35586b30ec2518a365c6cb01a1518ea318076a91303441e786cb290f1f343ae548580d20bdc0b0548386d251fc1e794818e221e543b0547f83f60852a3ec1b103d951ee1b6850f07a551e6072802b02bd51de039800502a951d605082b528e71b04a38c7d30e5151be04a946d89220392a35d46701a151a63e686dea8cf1b7ca32c7cd0d951cae355872aa8c700241e747c9811e06c43e454618fa21b6aa2fc061007e03c40b4945d80e650e606894390d65516e3e086eea8b310441d75457838a0552a2ac7d10e11514e3e986ea8eb31f443ac54518dd6513e3e986c8a88b5114367419581220652a26c6e10f821c3aa25c15500e6512636d87d10d65511e37f86d58fa61b52a1ec0932879511610994438d561c42a20c7db0f6b1f543da543f8e22034435586cea87b0a84134419981220662a1dc1fb042506660908198a8731f4436347c980aa02da357c6af0f9150de0488198a86b0e5c280420183fe080433150e9a1d242842e290e6a86702ac23c543182fe0692a17c10d03e550b60f08a1ca8570f0c288542985960b8aa13c3590e93038c2ba46b18d621d22a12c1e106c50bbe177872d8e921f64396538f8c2e0f0c9c7542382a60bba3c1c7830fb21bd2a10c78b0f421ceaa0fc7d90f051ab6356873105dd50763318031006616d2a0dc2050546099aa0cc51902a6144aa0bc29f04cd50561d184728faf110c23944eb8fae1f643e244e189c203642755413803a00cc1d653e186ee4f82a08c09509320ddc22a540f82320502a06d40d1e620fcc78f540da8063cd41fb8f1ca8171f443935409893e15baa03c06d0cc6174c1f2540581b207baa01c40907e23c8a1eec06d07b95006033810501054ffe3af93fd8f821b829fdc2cd05c14fe606e80e1006d4fde036849907b94fd6033810d0846020a9f9c10503d94fc625180e4a7df047c27b53ed892a15ba9f5c6670cf54fa608280670842020a9f3c49509d14f9608582c8a7c70a7431c53e1812a126422653df892a15ca9ebc09506e24f5a9eec49300da10441b783dea7b7019c249841907bd4f660338109083e020a9ebc46b092211329eac49308320f729e9c2a304d14f460fe8264a79f047c09481b4a79b1f643eb53cb8252064a9e4c4ef09e200da9e3c33706394f169b193450b92492a9e1c1fd053e08a29e0c5530a6d343625b84bb1a19) (ReplayFast.packedGroup 6 0x10643e9934b0e52191415b43c5878a44cc91a9279216602240e3831b022e0a440fd82eb04a21c6438b871d0f9a1f4c3ca86df0e7e1bc437794ef030207540cd93f323150f1614584c30d561b8489290af1f6202240e3811705d647b4076806300ce07dc13b804504261c4438487950fa21b3c35486c50dc61c9c0688017014a056c15b8367078a12b494d93d525451b86145808b03f61b8483e8f630636094438c87cd0e0e09cc0fd909b0e67011410546e185d607ec045806305161b847bc82730e651b8617581fb0116018c145831b0e891aae14592312232428c7d1808b038e0c6c08b8273049e1c743ca86f10302066c0cf93f322ed130e145806701fa013c261806324a644948578089038e0bac37080830d56460407b816b254a108c20d92a923da4a8c94d81f708fe549a355c06701fa013c041811700c650ec355871101f61e5495186e327ea10640ad92a50a1a4a6a355c1170112018ca1d92a90e221c243ca87d10d9e1b8c378872701a2056c23d86ab033606c40c190390a66156c0b392a7254a16442b746ab809e019c07e8083011e1aac05c826f056e19140f884d125451b8617586ef0dc21f04387828b2877018ca8e91eca4a70a2c929907d05d607ec045806328761c343e6871928cb09341389112a4a707ec045806305160c6c12887190e2e1c743e687d30f2a1c3439486f124a603eca8c81fb00c6013c07e828b00ce43ac04190f1083208549f6c5c721bd494e18d81c700c60a2ca1d82eb28ca235c3aec0fd04fa1aaa377c1c700c60baca6844c3809e03f403392312232428c03084c3018e03ec07b925f22ee4fd493086ef0e321f343ae808327b20f9c20c925324aa14341b483cc8ddf0c6c14586e88db716549f644c3a146045c0e392310636022c14584c30d8f066c0c086ef0f821c6c36d44c3809e019c07e8083011e0a2c35580b90dd209bc38b87d30e520ad415b835f22ee07c493284d10c8a497a10cc2191bfd07a6a9084810afe1b1c3e886fd0eee07a415784c297ef02245fb4219843237b2612c67d0ae11ba604586db84a207e48f24385822e071c079805f0636022c14586e9030e06040cd855f24c61b6c0b4917701fe0e1236dc1c701e6017c18d828b29a21b6c3e886b300be022ca3b87950e3a543c128438582da0e14930455f984a527c0ad855f0dc654f41a74c258aba156ca72834e8dd3017c04586ed0dde1f343e086df0e365344127816902ca09bc8bb87c92065086610c82910dd20bac83e90b31cda42bc04480f3063607ec12887170e3a1f4c3ca87290de23094a32d08d06be0ad47dfc271213530960e380ff03da235e044819b0362060408a900c8dd30a4403186e91d0e44cc892907d01e6022c0fd81cb29d650eca25910b0e1a05943e6901d0e321f24137824c8dd30a44031808911ae071c1489279215e3b54a7580f32302512c0b68165254a40e435bc1b10b3a07c21c2c59103dd08661c286e90432309491a92311d8644648518fa30516022c18d805f01e6071c08b803b04e6093c38c87170e3a1f343e987950d6e1b7c36486c50142066c0cf91771f7e498c0f885910b2a498492f816d081601d27dfc0f300be0a2c06895210ab6497c0ab816d03e2166c9304c2585d654fc83e4219870a30941c286e90112071c10c923524623b0c8518fa305160c6c02f80f3022e00ec139824f0e321c5c38e87cd0fa61e5436f873f0d8a53440ad834f014205a40b6855d033645dc93092630e8316440f84219838e022403182910e823b8c93c90b31f7e0c6c0fd811701d200ec12887190e2e1f343e986a70e1a1b2400b821901a20f1e1b383c70b8211ec584d2cb07cb01b41f247418522018c044874111af0c6c0fd874584a21c643e6870d28751d0614881c7011214cc8578ed51f6253ac0799181289605b49528745038e0a44079944b02da4a94a75918100764a9c46b859d254e1d041488063038e02240f8819b1612540423d848b09024a6c9518695021a105c2744b098ab6154c06886c70d2a1f4461586bf055e028246bc0f32922071c148944b02da4a94a75918100c60224a4788d70b364a8ca9084810d8e5404a3287d10a1e1704359929b00ee0f9c20083e106de4a623a2c591161215ba3a0c1170522018c0e3808929220d343a087450f9a1e5436f86cf02b6156c06854918522157c2ae9500a91f0a44a4795010abe1554617548f8aba154c6174385a48e4afc8a3928f1e02432c7ea8063051202240fd80f3038a045c01d8273049a51fc38c87170e3a17043e687d30f2a1a9c35b86c90e521b1400b807701a20adc0528385077212c499a933f27ba4d2a374d5430dd2309688c91331ef244940318291010e09cca4846e9aa8602240e39541038e022414886e924f242cc18d81fb022e2fde0c38be7a98609425efc5910ae92c26031847b093e128ca32929b0b924aaa374c291038e022458486e917be03cc6128be7022e53aca25918102da4a942c881f103ea066c06c81830aea1bac33e87d30e7e0d325efced506360cbc5ef46e98522018c0e3808906be2f9c08b8bf71daa3ec48c080f3289600ec0b692a50b2207c40fa819b021a060c95186ed0dd61ba43e687d30fa21adc36486bf00ee034425480a297ef0a4403181c701120c6ca6c4be78522018c04490af1ec60c6ca1d8273291e093a584cbe70a96)) (q (ReplayFast.packedGroup 6 0x79e17480ff03f6022c144806329261c2ca2194a5291a1aec128824d063609bc74387c901e64074929817322be079c36581cf22c208562c881f483cf03fc0fa859f0b224574240916081a3093c10c82e9078a085c127821905d2034410a9181251e03f40278083224a022407b81bd06be0a2403191ed255207dc109870f288651543818743296e1c9c1a6847b0e661f4c33e92a70c8a4a8c0f38574842b12b410a91468987045436744ad83f60a24a49870b291a0944126831b0d91034612782170986432c94780d1228d085e127821905d2085c1e2d2bf226649e4147831b03f60d26128830b8e32529410943038606196c1854217809e03f4127806304320ba41448349224a4a3c04481c701060f9c10b81f5287615e4389944328aa4aa43be94b70e4e1ccc95385952546191415b84c704de115c05d421787ce0a2406380fb25464f6420c929925524a6c1b485c7042e0e16a4083ce8693093c144821905d207eca49870b291a0944126827106920c6c8894349809e03f4041808b0959093e10c82e92232491c918923506360a3c1a48fa304e603b412787190e365234a7094a10e861ca4362949f06be45dc1c28ec300761ee4050819b03da043492f82b7096e01da1c2cfa301da48c4139911927e647940cd81f90e190d2688c9247038e48c4147831b246a086417483c51d860e148bb835f06921cfca4686e8870b1d141c281b120650e163a2803d2232045407f8385214603cc02f81c7051e0c6c044819b03021bb43789453294254f4a6b81f502be01cc03b834f08f600cc092817307ce19f41ee854d24c249542bb859b09160fd493443c5a232491c0e39231051e0c6c91a86ab22ee4fcca419033022a0f120f4c0fb03d1157e0e7855ea66b0a1c99a470d851e1c32a1fc08728e9079e04781e6a807018ca1f47d981d6518a351c0650d451f560df945e8d9f0a3c367424b8116092a3e9c28b29cd1f4604694f28f9f121ca3d47cd837e54ba3e5c06d2a3d1f0e0df94f48f8306fca7547b9810e53f23d9c28d28fd1e9e205940280ef017c03b407380be01ca03cc05f00f101d602f8074830302240c0421380c6084a052c08701490936045824c830702240c141878112061a1e7c065079d028604380a0886f023421b43cd80ca0f321e9c06507a50f4603283d0830b02240c2421780c6085a0adc06102b5055e030815682b301840ac415580c2055221ac08d0869028e04380a284a3022c1284439811a10e2127c08b049d1e863e787a68eff1f3c3bf47318f9e1cc2373c7cf0dcd1c863ea87208d4f1f3435347078f9a1c1a36bc7cd0dad1d8e3e894f08d431f4435047538fa21d8a3a8c7530ea11cf63a9873c8df71d4c37d479f8f421e7a3c5c7a10f151dce3d087728df31e8437c47b18f961ee23d4c7cb0f511dc63e587708f5f1f643d947a58fb21e923a3c7470f851e5e3a387b08f2b1d1c3cb477d8e8e1df23abc7470ead1e4e3ca87ae8eab1f043c947038f821c0a352c7d30d491c163e987548d531f4c38240178d52005a353c6a7002d1a9635280168d431a8400b549f8636071c1478348a923017c0de80f302de00f40ce9490a927018ca865457822e0184a2b5477837a51daa0dc0932835505e0499416889b025422640bf811e02fa05dc08f0175113e04a844e88a70254229422980d608a2136c09304d90996049826484cf024c1334269812609a29e8c09327a109ae049826a87bf01b41ef408380ce020a05cc08f017102de04780b6817b023c05e53cb81224f2a0c9c091032506460488190832f02440cb43e180da0f821f1c06d07c54fde1bb93f6a7d3014c9f453c380d64f0aa41c1b10e89502e15494b0a66b502c12644ad895a0f9c1448063018e03ec9a593d908324cd49a8933f0b8e520aa48d4d500e5523e72681a11c6d51de0448115033a06020aec06902ba04445f354658b6200da9eac1190e111c8e3e587228e2b03cc0fd808b051605bca4986b30fa21c54a32525381e6524a5f3c0ff2a221b3a3a2c0ff03d908660b082188e67120424592a308324a6a38ed5310e311c5e08881190d9e1c46388819f033a3d32388cf8b034240a2386c08b0636094438e87950d8a1b3c00280a0842b07ec045828b222609c410a824c8e1301a40ae42b5a33a067482342158e2e1f4c39487190f9a1c3402780fd00c60a2c0348083042a0ad407d80f723921bfe8e784190b8e46fa15ac28b056a0adc1af91cf0b8e19148df841923911bae126871d0f2a1b14a8880a08dbf09cc1388f9482c301a40b046cf8116071c18d8be703011aae1af80f706360a2c35546c781161c0c37f87c10fa61c6c37594fe8d57022c8f281f904e2502c12843c581161b1a10cc219078a491c95f9147251e432c144808903f61b3c8d580f70d563f54139819f049a1c743ca86c50142011490446aba28e1b3c068d1ab022e071404486c9009e03f407b828900ce51fc068816b01064d3420d86ab26a11b26138920881a307ec144806300ce0934a3f87190e2e17043e687d30dbe1b24394815701a20adc1e5847b267e0f8c20c93510c8a4d2a367c0890d9e3f549048289011207ec139824d0dc31c643e687070e651b3e082828900ce013c256920901064d4407d8271269651fc20c86ab8b8e4cfa256c04f020a07ec14480672412020c9a8827128fe171c126933f0e2e) (q (ReplayFast.packedGroup 6 0x52dc24084832a1e3fd23a0c08b04a21c6ca46945b29ae0604240819b0e823fd2a90c1fb050e54bc7e482732a42529c126552f83f60a1ca8e95211e9a0594a93d4851ec5548635986bf01e609cc01d87b9014251c403b81a1096e418aa8fc0f3050e5474359807300f600ec7f8840d1fed54760fd9455294e5466109825105d20c641aa55018de2005c6f680d12a0203cc0fd82870dd654647e481fb00c6022ca6d81f51ec615e40e2816d1fe6166c2c88ff11fea1204a5b86cd288653843aa821304a20ba40a983190ac619f41ab551983f61bac07982871f92018c04594db03ea07b47b1819b038a045ca2682e91fee543403d86b328c254d4a2a876302ae060c0c0948b0ab60c642e28ff506ae543e3488ff8aa1b103c2068ff30b363fc2a3ac0f303f60a1c3d9824d28e21c642f49474aa031bc4a8046eb81e60a1c045827300761baaa80c1b903d953fe299819b030553f61b491bea9870604a6182508de31bc46f154bda392120c24091d10d224732378c0171bda034407f86f1297a51f407f904702e64c5ca77c59d03e952f607f81f503da06c4a4294bd02ca05cc2ce90eca97b40340b6859d20c951fe250943f86de0f7a38ec0f3050e09c4a1f46f181fe07ec14381f50e3a1acca2a94a70426094417483190de11c7607f81ed036207d4079925300f6093c831859d081641921c2c38504e237a21c2c0f303f60a1ca1f824d20621c64a509252802f37b400b8de3070a03ec0768e371fe24f647f081fb050e1b7c7ca824d009a1c721c2c3851b714fd69d187b28dff1a441ac4385820a07ec14393f30dbe066c12694e10d8a0ac401c80a11b890ac6a7a8082855b3fc4a1d921c802f37b414380171d3a03f4027808307ce0ab406380fb23924f6420c91b9239e46fc1b485c7070a522a156c0fd03f645cc8e782710f6651c437f86452391005e00b8ded01a20ac407d82ad1e4e520c7268ef101fe07d42cd8f2902ce2882156c2ad01a14fb69d385c727054e8e98d85c726110ab602780fb01fe4fcc0d882ad01fe07d4027808300ce03ec04787b31916134413e80ba991b4fb48784c8ba742171c2e2938129e64e8a158c2b11b712886a428e6c856303441588dec8ef307ec0458779262928561b494bd29151de6823931b217a07140b3931708364c242e382b388fe500a158c0ff009e020c0fd828727e61de40d887b3049a51c4a3d871928fe524200bc01701da0ac47c58e3701da03ec7f8827f0dbe039c9f981f5142a06e4159949509b62882158c01701f6039c6f682b11d3a47248b982710f661bfe02786ff01050ac615880fb1e4e039c127461f8c3e3cba1e5c49307c90ac615881b127e50ac602780fb01ce0f2c156c26f04e20ab415880bb009e48749fa84710a0e3234645864d0c151ca698d85c50e2a4c721e5c0e7079607d4159827d0d3a28821e5c27d1429005e6f687291bc607ec0318287011653f471b82730f6609342e0871929c251a4a5286c504260ba4a7793d51cda071408b8157296e0f2c23d8f1b07ca0d9c1b78017008e3c3aa77ce37291e53bc72654fda9e2525408281ed033653d60fd86df28e20a1c12687b3292250ec7fb871d0c8a01347f893d91fc153ce15484a101c953c60dc93f2a9df010c05047299bda0344394948304fa45cc50fc1fb050e09c41268a1f0e325294305860d04261a3432f82e906620d5a394c7291bc551c61439471049953ae13794bf836a52ba394cded01a252fc39494e784e23acaa72c6910ae9536634894d585520d6a394c1fb050e093438c94a504260ba4a468729056e03fc0fa859f0e2a3c9c3218f2ea97f52fc06887791bd95136a49944d28ad534615480e48ef3013c07f826f0176115c13881fb050e488c0fa80830b3e15e41f3921d0c8a131c3bd8779294a5234109948b04a20ba42e28319244a0aa41aa54bf9bda07ec14387b3049a0a1ca468729056e013c07f808328f65204a48d2230c8a171c90e8419242552060fd871928ff1c1c0248208a8f741a432285c720c6106482c5475a94201eaa31d4a100e5517e0818471017549962069264a87f07e401f824d29f601caa1dc04503f250e605094bf04994cd6045827103f24cd23e9d44900e51d163a883628e7f0dd41b986628e6701cca2494568e2b0aa4346835a869b0d34039470d83f20862378c69706ad093e2cf81f484331c7412640d18432093c068913324f24afc0fd828f06361bb617483488dd3068426143c58f3e160a185c0ed008a09dca1f40d181a237c210bc10d09c5079ea1c925281a3093c0fd828901a2086417481e71ef209cc1268719294a524a0f3c1fb05120c2c128824d063609cc7ea40d1849e086417483c501a2093c10c81e7224a4a3c76a821723020d7ca48903905d21f04364d4df215d085e94781c701120ba4a419039022a085c0fb91ec8d570f9c29744ad8b22166c953848125450ee6929834d8d6a1b540974217a90640e401e80f30512018c109870b28861aeca5b847b00ee1a941f3836707720f7494d41e7849e034410c81e71bfe07ec14482e929261c2ca46825106363a1c88587150f82407410ad4df20f9079e0fd808b0512018c17480ff03ce3c048a380f329261c2ca2194a5291a1aec126826f0f92414c08a803d24a61a9403b8173269a085c36581c9042a4d3a10bc3e706ce11ec1dc83dd267d) (ReplayFast.packedGroup 6 0x1d8ca3b82870906120418c80d725561bfc95341e781e64494044828900c6023c07f8287290a42bc0e2816503cd0ae63599252850f1d7423f806d2535078e6eb82b9020612f407b8ded01a2078c1c294db0e8205a487894db1f7e07ec143824d0f6651c438c85c10b8e17a4a5090df00ee4f7402090d8870b1c9c1c242b99bae0ae407f91531bda034425981e28e3b0dbc1ee44b3837a039c0fd80631c1e536c38e816921d612cc84d471d9c221c7490e5299806a0eba707ce0f0e4e384670880e701ae0a1c206807b23ef54743595153802e442a15cc38701a212f415c8e8723ee4074a6d907d02d2454a8fbc16f22a71c7488942b9897a37b406881e30572007402a94ad070a05bc0b4900c89670a1c0458271007e0934a388719291a5284a6b84b100ed0ae625994db057243c40b4871d24450ae6a6d81bd01ee07ec03182870116023c3a0816921d61034322947104de02ec22b8a1f08f611fc24190df057243ca3a0c71d1bd112ce70881d109661c9e0b78169290a4032259c4b328e912f66f6838701a2005c743910b03da520c0cd901d290a00f483e816502260ee21c3c4bd0e4e48d493c828d009e03f404193d907ce106496492d923ee4b2c02685c706d21ecca45826f0e1602ec3828457070d1c9e25e804f01fa1c9c91882890e811df62be850b03ca53140ab474181064f641f3841925324aa48f6929b009a07dc2e383692a461c2c38283888e4f12f402780fd1bda1c9c041841922c6444c8a982710e1f171c3d944bd81a21d0491a92d3011e019c07e8c8d2266022493c828d03f64b6425e918b037a03e46459402897b03f402792d901060f9c93c828d03f644cc033808f27e607d40d8819b0af2521481f90b3022a0714a61831919161ecca45826f0e1e1c4c05d93fd0efa115c64684bd0c7e4b6c15480e506aa128c25082e925ae4b2c912c50f02b5323623d848301ca0aa496d4c8b8b8a171c96d94f325951d063a08df0943f1d8ca7c475d88f6120c07282a925551d06393911922ba07ec07d916322261914a8f472780de078a263c2a90c7112ce137950e83d312cc0f241e3802e37b406881e903c6035c07e81031e4e015407b81bd03f6018c143808b098e1bf6a5b944329c25462263d4db1cda045c0de81fb050e12042418f2b1e5e1a4437e82e929261c2ca4684c68dfb0d7418c833129860b3416d819b0281131ea73824c83c703446f6801703d2078c11b44c188f611fc2418f1b1e5e0ae603694d083c7536c02a81bd03f60a1c041875d03361bf4a61831903c60ae420c842309821ecc138909b02d6487a260d3ed02d6323215cc3e7011e03dc0fd8063050e022c15c948b0e8252dc3b194e10eee0934137827101764874a4884c0857303dc143870b0e265154a46877d0e4e093413782710176488c90e84570c8a131c0f082b88e83287c03380f703f60a1c109948b05d2322c23f84830e82426c909816b0836487a3a0c1fb04e251c43a08356943f120424590eb270205ac20d939c8e83322c32293af0d224eaa0f1c19b010603dc0de81fb00c60a1c04581e308321d04a5b940329c20934138947a8e830a1c0fd81bd08f61d0412682712136484ca26848d05d21c549124741833603dc14387190e365294381948b03ca15e4a3d81fb04e251c431e84e7016a287a0f1c6fd07ce023c0de81fb00c61d040f146fd83f60a1c002811721360866138821883c703dc143808b296e1d8ca7086fd0eee09340f1826f04e20abc05d921d0983115c260474180ce07ec143847b0e820934138921d09065344912474180ce03dc0de81fb050e1c6438d94a528b61c0ca45818303ca14cc2aa87410836322c23f84b32426547e1389470a753163420b856f07ba0de42a64a21837a1c6ca46945b0e06535c0c181e508f614cc2aa85790ade3caa3a0c57908f603941548741090616049d447418ade4e7a0f4c1bd03f60a1c0f480fd1c9a067408a94c306321d040b18a208e83035c3a08354a903120479786911e551d0617482f7289a39b20f4c1fb050e07a43a0824d04e240c40b1948521351d060fd82870e32529410982e90e8239340b181611cd91d060fd82870e32529410982e9009e020c3a0903102c6058484d41e983f60a1c0f4824d04e209bca408eb2aa1f06d405b548183a252fa0f4c0f7037a07ec031828701161c6438d948d294a516c38194d70426522c17481e9290239340ce811528ee07940c183190aaa0d5c79586912a033cbc2e28f2ca9030a1c38c94a52916013c04184190e8251ee91185c724251d061438719294a522c07b81fb04e251c4a40947a83d307ec1438719294a084c174806301ee022c0de948d29ae1c6ca2d81e91c9a3c9ca3b848109060c6479595011e5d07a60fd82870e32529410982e929161c6ca2d80f7037a018c045804f01061d04a38826f04e202ec8189223243a115ca3b85c503d20c6491292212a031a441ab4741850e1c64a52948b00c603dc04581bd291a535c38d870328f606740f284b31c1d1bc61b783e4802f378c37880171bda0344a8080d7021a03cc0fd82872a3e1d0498a8fc904e600ec12694710e325384a5086c500ee12dc3dc4741aa4203cc0fd828729b6547435f86b30e8209cc01d87b928e201dc25b8e0e8e8307ec031808b1fe23d8c0e2811702da3fcc3a0831906b20d5417494932886)))) (q (q (ReplayFast.packedGroup 6 0x538c12881110e32529495492cba9264b261748708a55308c485e5153949637b40fd91531e0238dc367811528fa39328a9ca4b1bda0a340fd91531faa0c6c36794e304a204447b192358e321c24375d4a50dd5454e00b8231149637b40f681b11f7f4bbc0fd86cf022a411a525c0171bda0a340fd808b00c6292c8a99133246a3c0471b831b1f7d48d691a92a784623f2291ad13303360a340fd808b00c652bc137824d291a48d4a6b527984624bba91ac067011e11ec072518b851a08c48ff92fd009a1c328a9ca4b033637b414681fb0116018c9f98f011c6e0c6c0e38fbf811e094438c948d28d2535c377847b1cda3b8e03480e49497066c6f68017053a07b47718f0106360cbc3058a4a9dc744cc14e828d03f6022c0318ee31f7e3f547fc871106360144128948d29ae12347f2841901053b8e14e828d03f6018c7df8ee31fe13efe0cd8fbea267071c0de91aaa16751a4377503f833652bc05b8e9d00aa06747264fbf857652ba771c08b1faa3fe418d81c7090652a2708c4570145383e07184e29bef042c6fac59f09c537a62ca81f283030c6c1479535294e0604008825083030c6c0e38180991b0d641ad82d306611cce399923899170a6c5624b0983360764584860b14b92c26027810701060a6ca5780b9058628841cb84730d1a13243ae4a218286052c08e82e08ebb18e431b820b8b561832000c1f904de093438c948d0e0e535c000820a8e830da41e646238c460392399c231002d1ca624594028e4f1d1c389470380d2502a37fc15f00660f72375c2e929251b8639f83b08dbf548c00a83ce83c7128c0f146db85121714320861c8daf0aa49f844bd893e0f8a259c5a50c1912b636b86c2877316ac2f14017802e37da1c3d49329160ba43944385a9460792159c36f050f127c1ee41e983d2019c0458063217a046438482e92926510ca5b847b01ca0aa498e8483091a4c5420c930883d307ec045816b262e106c21193a326120acc98a41e38d22131a00bc0171be9034613a943a802f078c0688ded002e07a489281fb05123de4139824d0dc2444a0f4c1e91be20a240fd8dc500760a1a156c4930e3907a607b81e91f62067c156804523d90ac622f80a2855b47b40fb8277070907a60f482b101ee0a241568e3704e6067ca1d8eb2855b001401c82ad033e03dc1398289287637a2158c1fb05120a1c71b9527051207ec14381631e9a014408b82ad9f2a07ec0de80f7051209c499a824d03aa1c64a6182b1294a0c6406b949304330ba41aa41e983f603dc0e8828900c60ab410c8039077207a4084838729b63d8c041819f29e90ee671b8e6d0086536c72641e981ee07a4a6d8f6304e6067ca1d909a83d303dc0e881e8855b07ec07b828900c6086401c83b9055a042404186df056210643d9819f078f3f942e38ff6870f0a2438883871f2a010c81843b9822e022407b8e3704e6067c510824c855b07ec07b82890dbe51c41dc819f28760ab4322922287733fc47ca827128e219147fb41e98e220e1c0f480431f2907a60e88711037a022407b8f4d20c609cc12694710e36523438181e929ad0e1e138943b00923d3210cc1fb05120a1c7ca81fb05120862143c0f7033e09cca1c40179bda0a240f18017224a3de488581fb04e603b4126871929c2528436282871d0e00ec03b87b928e212dc375810d22b90a1e9f99113033650ea00bcded0512018c0f180d1002e3ec48c080ed070e3b541dc83c7011207140b692a529363ec401d92a3095a1d8c359828700ed12b623d84ad0906120495594e5254d0ee61c38ed501da0a241dc83c7a90a42ba1dcc03b00e61acca30808900c6071408b873302ae1d8c17483b9254604340fa84ad0b2a4a9428592a68773120c24092ab29b24a9a1c3c0ed27e647b40cd81f704ee01141c2c0a103cf54c436141e381a20e1c0f19235226649e4771838523160ee40f383c725a50f2624983dc878f0ee407881bd01120f2403986b50daa0f1c85994db207e04540ce812e878f022408b83c68793040c14681fb00c600e402092c908e202ec137824d0f661c64a4685c12942535c9ee807b07824b2a1e3c28d03f6018c03986b328aa1d8c35083c729150ee60b78169207e536c85941e781e206f404783b92166536c81f803d01e206f4044828d00e61acc0f380d72a390ee608b80890772010496483c90d6601ec20692d887930a3403194550ec6522c23d847f0b821bc496543b9851a07ec03180730d6651543b186a1291611ec23f836707910e168999279290a520c859903f02ca00f404481c5070a0ee496c43c98b822c221dcc0ff051a023c1dc80790d665154a8e948b01be322a1dcc0ff07ce101c20783fb25924b5496584710b36124c271438581fe023c96981e781ea0a3403180730d6654743b180df1919078e1c380d103c648c48928ed50512022407981e72072536c85781c5022e520c8c091ed02d2018c0fb94ed007e1f5435986b50d4a11eca30945506ce055ca9183c90b820f9494d4287881a4aa20f3d125022a00f40f39181033a05bc1dc41e783ce4a8c081803d224a045407980890512018c0479485215e07140b2873324a60ba435995350ec60a1c955848f254e165436d94ff03e50a1e23d82a901ca0d6c03686912536122c95341e781e64494044828900c6023c0f39181037a05bc92986b32a6a) (ReplayFast.packedGroup 6 0x7ec06280e7002e0ef48d591c90636094438c94a10e0e5294a4587c903361b3c19780050ca601e452685e9239d1f2602a80b722e609bc01f8208877b07ec3e481b104de093438c9469294a524c17493d5077a2c262cf81f0877b4d2c37790ea870f00040248ded002e0e1c07a80f1018a0ef481491c9007a1b4e14d91cf0da6023c1fd87cb237d1b4e8fb8078877b031407383bd0da6411a386c4e1016a0b22369c29b018a547401e81150da61c340cd812e8e1b039c0f643bd853654743699485077a544401e8115025d1bb639f83ac877b187480643878002012407a80f11bda07ec06080c500c60e1c8d5902923920c6c08a803d04a21c64a5094a50d4e0d9c03c948b07ce0ef42e086c7237d0e1e00080491bda039c07a824f070d05760fd831b0dda0572363c49307bd0e1e0fd934b20c604540ecd5110d9d012600b92d30002039c6f6801703b201241c386c71c6e03ac74e8ef129b6487a363c231018a3f248ff8555808a09d43864387809236e4a6f80c501860e1c118829b03f6155485e4387846203141c3919d04622c221c3c1b1070d01260249279291e1b1c96b5279846253c410c47bf81d63f2210ccfc901d64672024c0e70092393493c921d1de2039c06280c324f23a7408a81fb29860c6414d94851cda0864965461f818e031407387190f7e093413782c90c7a194430f52799de2521490fc61d1cd91c0e8ce80f92629012607380c5216608c4047829b03f601248ce80f9262a1c0c3e594bf04de09343d987190e365294a2d949305d20d5418c947720d6172482c4049818203148ce80f9262a47fc85e81fb022e411c024921f0e3253ac126521f83f6018ca5286a729160d9c2e093db274542ce14d8c8d207f1a5c0fa4387846207eca57826f049a1c64a52838683b307648598ded0002031400b903f03f63c0418d82510e3252946f8921ea07f08c497781fb018a0c6c367825102221c64a52949305d21c24a9c4a4b83f60c6c1288719294a292c6f8d49305d24f520eccded0002039c00b951124f207649538e3683b3005c6f6800101ce42cca88832f03b23bc406280e72a2240fc137819b00aa02e4a889279033637c408c814323160e5c04141d984623c0474e831b03b22922859cded002e000407390b327023efa0c0d2ef03f606029c0cded03f6005c00080e72166488e11884c39e02130c726521f83f63c04736831b0dde52e412850b3a43e544415a4df183f637c47e494af04de093438c92ef216642f290fd51104624876726819d1d3937c67808e6d05d65132000c0011be1484e0cd819f2302484608581ec9f2b0b2c170420d8836020a01cc231250500066f680170002083401c8f94a0631acc24087629f2b0a6c14691f729da01cc01d8f94807300e4359945529260ba414681fb294e093413782510632040414d82c90d2a0d5a01cd4ed00e601ec01c8041007a40c2878c40d21e140c61f39213242240c4911836f081e103490f921d09fe11c41d65213a4260fec91143c18b2a07d2106c001078237b40fd911329da1ad4354803f04194cd6a6980a2830306047e453199f2a1ba481843c18782071c6ff43c19bda0f0400052d9853a193c16443c19bfe0a340fd808b00c60c6c1288719291a5284a5294d729da01cc03d948b08f601041f383c10b824844a1f921283031ba482340019bda005c0c092d3051a07ec00081070202042c0878e371d3a3c9c0cf81bd25b24b6e7368ef129b60bdc7268319022a530a96cc1bd05360a340fd808b00c6045ca61831906aa0d64174945727fa1b342419480800300046dc52d79cda521477852a9833e48860688eb28c3b544436340018002187414682310e8f1d1c2664c8b8b4a16da3a3c19f23391876146823127e6066c266c0d123fd0006000861d09990bde14d82f706a9187600092a700ce0a6c04780e508f60a3491081bd0392473436b8c8b093e47448e491bf0b92522c38987470c3a18fc8e7522180ce0a6c04780e508f60a340fd808b00c612ac36594a529260ba49ea81b4899b4a9c04782fd00ce0a6c26647778ca20b22266c0e508f612fa17ec1bd038a4232000d2a9254e07d42bc806705360a34047804f290a0394041847b07ce1334a8e8777097e072496b82fd06620d642b5800124414b5e1aa87090dfb048c19844bf851a07ec04580630df9000614d808f01ca11ec045931b262a12fc26284570c7e02ec98e80010dae4b560e49318a5534fcc0cd92a90d8f0a6c14681fb038a155608b94c306320d54174944c8957019c045808f295e0394137847b295506066f6828d03f6022c03180170aaa041c080810b021e3a1c7808e9d1c6e44cc793831b033e1b1ca61825103020794002948d0d7e535c25580a28aab005c2aa92d3a2a63a1a965c0630f9a1b8ca219492a2a708c489e45559bda005c2aa915324f236e414680d1046247fa93cc28d03f6067c8d5831b04a21c643839173008a09d41045153851a07eca8891531e020c6c37494e304a2393473687190dd64f528a9c28d01a2482414681fb06361b3c12881110e3252949658a4b846254eca4945559bda0a340fd808b00c6005c5259153226649e47808e371d3a0c6ca71808f0d8e094473681e50e365234034857928b6535c0c2847b0a661554795940901ca3c6c14e848d1e5d49e66f6801724f20a340fd831b0d9e)) (q (ReplayFast.packedGroup 6 0x44cc14681fb00c6022c261831b018a1ba4266811702d20bac5fb855f23991ba60fd84c32266018c06286e902d23742374c1fb051a0c6c128871b0e8611ec846811705d62fdc1a785330cfa15da261d1ab02d2432a241c1e90e66120ca42828d03f6018c89986ef018a11ec18d810f03d201a4261816f02e61ba48e58f8b142a023c8e680e5091e0a748e844c3a2661bbc062847b063607a4814817520ca285426184170dfd28562c6815f0ade044446bc53317ed120e03181fb051a1ccc0f4948522661bbc24180c48e2f472424091cc890711ec0f480690e2e05bc37491c91f16120c047810123a20a74072471788f607a40349063090641ac0af829d0056541c38b4733a08e05bc8ce46efa0a605bc8d541e983d242340b7900c83d305940b4902881a3060417c828d0002005c0f486ef203a042c0f6819b03623de406891128ddf042c0b2803d02e644f483e915f03ea166c2c8915d22c21bbca4291468ddf120414680630116073c36594a100ee10348b1424d83f60a3418d82510e32529412641e9802e000417c818103d21bbc14d8c8d021640fa377c10b051a07b40cd81b10e660a340fd831b0d9e094408b8719294a37c47b180d1213515ae875848321e507a6085824f03d1130e829906720b2071c24580c483d3042c14684c303d20a6c0fa8c8d0ad63f2401d951d0d6601dc98a840d263515ae377829b011e3b8c23d856b25aa1d1e14d84be8ddf42f40b290468987042c0f481f505360a34a4284c321d6403401e951d0d6643c403b44c3838a05940b6906320ca164425f848120cd07a614681fb03d2130c8298fd503421cca261c10b03da066c37741e982160a340fd806303d2130c829817329de4d32261c28d03f6018c18d81c7018a094423d87190e365294a2d824d09851336875848121dd130e04781ed01ca01a446b424d85d6524a0f4c10b053a07d40f4905302e616749a641e9838e03145f3811520c6120c835418185f20a340fd8001002e06040f48e871d3a0ad47788e87049a06f42618f0129b639b40b58f29053612fc23d84cd1e5e123c2468f2b27523c6a266c29b0ca21a343ae44c1851a07ec031808b082e107478d8f0f0b8e013450a424d9e4e130c780828d049a0404260424d851a06f412684c1a55238da126c28d03f6018c045808f0982535ca5b948d2886093413792d92a02548a261c4ab29be39b2255c1fb051a0c6c128871b0e86045c17586cf03aa527a15ace9d037a393490e816325b6130a0f4c2f90002005c15a9153020e0a3426680510462020c20c804903d2023c255470f9f1645cc8e791bf04ea1c3a0f4c107046207a2394d1cf237e47342e381c90e51012614681fb27464bbca45831b00921c2a266c28d04621334083804f01061064a7593f48e23411c8ce8171262d0ad600b8231227a005c17c82310e22005c00082f9020e0ad4118808f0e8e07a60288083051a46740de81e88e8f0ad40838051010608c4899810703f6018c97793150e8e031420a848323164c7413792d88e8f4bbc98a930908fe0312388c28d09571d1c7e442b5a2a606d4083828d04620ad414d84ab099b1c4426644ab851a07ec031919d037a12aa15ac2b51f7d060617c828d0002005c0858181149615545264f4d85360b223bcc11705d6157c5fb455585f2005c118949527b2106490881b11e9a15543bc918b222609d47bc4f4d82160a6c0fa84db059209bc9fa4a4b82160a340fd8a4b1d0e3934908819b098607d42cd85951e523cac0b381c925b537b60b38f289497454c0859211033608c48598fbe8303005c08582f9051a06045258a4d83da066c0d892211c6d292e00b823105f20a34908819b036213362668fc88ef30a345254555851a3f542aa92088303005c17c8001149a3bc400b800105f2293489e801700020be4526810b0ef242cc0c04779802e000417c8a4d2422066c085828d011e013c04187791b720a6c6468ee303ea11ec2b592d5097d36e67df82f8949b2934584c2311d0d293630e810b03f608c472681ed03ea066c261829b290a39b40e281671e5216447958481097d1cce7ea80d124111bbe3679319022a03447a6461d9e4e08c498a42f980021ccc761861d22ee05bc0b4903329be428a179c2f305f21b0e1bd83790cc518763998ec30002005c30e80f501d2497c7d186c3070e40ca361c10b02e65264930461da472005c00087331d861874819810b0da63e8c361925f2422066c526924729b61bbc0fa4a4d851e03448f246ef8b36428c0b692608d871ccc76180170002187481986d31f46042c0f6819b23ca00ec13a80a10d86528493280768da7042ca3e461d8216017c88c811502ca05cc91c90a324c207b40fa819b0b36164492f9263039212041de9485248d0ef6045828f28a10316045828f063652a2024d48d04a1000600080e70092031476a80f101ea460412792a2818b005c01c80498002039c02480f101ea0314885824f22b90e1e0d88b08818b000402480e901e203140738ded002e0e1c7c583bd0da63f547e494db0c3a3d8a369c1fb0636094438c9469294a1bbc6f88f62877b3d3408a83bd1faa0a6c01e951d0d661b4c03c47c984de17043d946d39fee54340fa43bd83f607621c3c001009203d407880c501ce37b400b8387077a51f48e49173007e1b4a1dec3870002012407a80f11bda) (q (ReplayFast.packedGroup 6 0x26444bc87850aae145c36247178e2e258c1d189be8e8702d414247178706021c046894b0e2e258c23387750df604b40448087035221241dac13d11450eae1d5802107691c5e49b871712c51cce34c89d88e53040c05d471b8cbe16f238bc711132215544f1808d010e141c28184c112f21e142ae879b0e2e1c644d585710b064e947fd84b508de252a38cc69b13bd1c5e28d881e8e2313b4281470f859a0cc229fc55d0a7d1c3627685048e1723bc383c33d06411c0e0c681b888c7023404384c10a0a0e0c1ce83a3126e252c25a84628dff0e8c28246c98d9217e237ec65d0b711bbe3d7871e8dd70e8c2de46e984b60cc22fcc6150bf11b4e2d286068d9f110c2a346c98f5e1dba362c79b0b051ade0c685488d4f16a401b468d8aae14ea260c089011a13b4260461f8bf6275230ec2a106b1175609d85048abf16a42d380368aab1a4c4ef44c389da151a15ec2bd2a09130629e8990897f07ac07244ab827a0b92254c2af04f1123e39187388907527437a447b84b618221c3c5a50b710d2e12d832a86931dc43c442fd811a021c17cc4b908c90bde044808703b6069a179c7710ded0bc60318761290e510c365800d2a450ad604684890ec509461b7841307b9093e02b80b884331144a4b8454839f073c0e28218839f073c83d81cd2295073e0e581c7039e41fa126c10d1bd108660e481c721a10856360875a84270db41fd81e9879e545c03b41d980c2143c3e793ff02b5074e2d58606832b545c03a41819ff217247f2415d809e02e2068c29d0ca2125c31a40c58b5618da038c127059a0642024c11b0356064201cc0ef008e117c05240178322065409485468003005c0008049246200e476a8071230205bc0b486c92071030e07184e480e34a0c01c8ed5018601c407a80e925460e1c7d84071818600e476a91250da63ec401d80c5215e536c9ea9213251e0ba414891ed03ee084c038870b288611ec36086bb014601dc22b83e7095237dc95140c580723b54085816d29de4a92061c0391daa40e40b992a5021653ba038c08900c60a440e394448093000400b82f9018a039c02480f101ea01c407480c323923e2c8ce910b051a07ec03180d102ba4234a6d8119098505760b691cb049a46ac14d91cf0ca619e42cc82c90d3e09bc34687b30b8a4742068d10b03d240a40b991cb01a246aca5686fd05ed034608a808b06361b3c128819b0e321c1c3539173041209bc05b801d00ae0bc4a7e91b88187093c7f89315018643ac0b2816d20c61adc9ce40c3a2ba0a34a42815d2695012600b92d30186031417c8001002e03440c081d31de2031407382f900a2020c20c804903b21efc38741d9818a039c02880830832005c17c829b27461ecc13780bb09a60b220e9c0e7051a07ec1188e9d01d607740e981df1c6e076473694db02323c0418d82510e361d0c964949e83b308c408b816b09563ca4780829b1e5a3acc26081d90ca6166438641d98b322b2a0c0c28d03f60ad4118818108461c420c0c0e70106013c10c40d18186031400b8703042a08c407c8f268187034406181810aaa3bc20c0c0d129be0602068c0c3227a031400b80d101ce42ca068c0c31de24fcc0cd8db881870be414681fb002e2c2406180d127aa536c11882e906923c02068c017018a0be4061948501a1030e0c080c50186039c17c828d03f6000400b82f30aaa39b408b81d9053607b40cd8c8d298619f418c861f0dd60d520ecc11703f6076478042f385fa52641188ded05e506060628017030203e430e41818302005c24180c501ce53ba0c0c0c50002005c0c0834b090708548ce434b81ce0d2c0f681b1262a03bc7e4434b81ce08c479380ef28fa38da0c0c18105e60bf40b382311e510bf61188e6c85e708c4726421584623a72068c0e703f603420c0d317208e059c85e40d183da066c91140c58002060406880c5042a442a178c4170e120bcc1e4421582de40740b48214818b03440c082f90002005c24182f1018a0d2ca6f82fd0536043c146855f02ea05a487690ef2a3a12fc35f847b091e122c87990df0ca21f2c20b82c909ca023c13784570f723d8a2afc2fd0536043c14681fb011642348e6816d239612fc394847b091e1f2c20b91d1005e19441ef87c905910d2ea6f849505360bf41a5817502d243b425f855f0d2243cc24693a921bd0d2e846874702da472c2c684950aea1a448e8848d275246fa062c01700020be40c080d105e2120c1a580c4898746ac18d923504a10316a6f9133021e0a340fd806309860c6c062825108f6538436285d502ea05a487690ef091e122c87990df053a19443e58417011e13947b184570076067c05145d586360a340fd8063011642343bc91cc8697034400b800105f20604178834b09050ee631c83b90c6d0d3e2d994648697537c24a9133051a07ec261831b04a21c6ca2d8743069e05d40b490ed0b1a157c33e834b03aa06142b5c5330add157e2c684cd892a15d21a7c1fb051a0c6c128871b0e86423408b816d05d62fdc8e5834f0a66163461242f18abe120c17894df05360bf42b58169099a12fa2b5c29b0e2e12fa178c48329be157c14681fb05fa1d1c14d85d502d242f42b5869106b60d6417883308bab11ec17e829b211a52f408b83590aee0c6446b455f8abe120a2e7c5cf0baa198a2afd4df0abd0d2618d83488abf) (ReplayFast.packedGroup 6 0x39cc0b18e52a02301a4816816f202145ee070857522f6037c034802500320d6c45c9239205a05bc9379010a47301a40338e7305d63c1a832c06900ce3a8c816909091974194462869301c215d48bd806d00d6019c9119239119649849318651047549a677b90c302ca4132465c0e10aea01a44655065918a1a4c070857500d249a433c92232472232e465906512ed40b606a8025003205940b481f5205a49be18a8146a2f70354035806900ce3b24853816903ea45ea934c0e101be01b403585c10c724996931926f24b6170c9385263a4c64e5c2e29398a4c7171c2e493bea4c301b403593b72716171c934525f89821e6291cc0e101be01b403586670bc6179434c80c4918b1a4c46292230fee204c34988290a2a1ffc1a192358d0a0f161e287e0a447037c0358069060619a418482d306b148861a18685243f0d8490ec7510fc5231618a87f4917323140f088b8920324cc40281e11201484e4b781e1120d48460a990832126171c84551f780da01ac31385e492bb47dc1d84905901225740f08904a413207440283c310191c6e38d82e0a3ff01ac03482cb061147de036806b0b46178a35cc6b90ebe0fd41e6800900e947ce30186050bb947b61449402a3cb1a8ca9151d18e5a0d8a8e7c65d0cc2081a8e6c2d3065946e60fb82932a45462e02780fd010546069fc83dea2ef12841ef51738b56183a8b1c0d903e9458631685ab0bb9457e237915386e2113208ac1150342060a8a1c535030d056e0e2811702b544ee1bf8662a2670354069837100b200da88cc059075e0ecc27f842ca22704943845111893a17fc1bf844e8f131ec43c4510f82be0c32885c06928f11e0e3c181a6879710ac1e5842ea20f148ca1a50f3a8821a02859c719216543c62218476a1df168c2db50db88f2432e2cc8500a17b0b4409b82e4a167155c29b50af816a0a02851c38f074200da84dc01d2a5941fe1a18362a0fb015c05f420b812a024c105506b812a024c32b860ca0cf025404984b31399261e13b8faa92e712dc323496d92da25cc2ab89869ecb0254048854a9ebf419c7b284591ebd419e22d845d21b541960a990c2a0c74f343415053812a024c259808f005e006c8295059868e1c2a829c47708ea13441d85047811e024c140503f8a3e140281cc08f012206e2819cfdb04ea483a814c27504e23eea7c8cf9104e647ca7a3c095011e135c23a4f2f81263cbc7a3819f034240827a3cf2f011e024c7a3819d1f053db60478093012205fc04f8f6d1ee609c47b85017886614da801c55321f53fc604a80911fe13d0e8018f43033e40124b3c99f012a02442a684ed12cd40360478091036d3db6047809301223db4887827322213fc6276854c9f7f023c04982829f0f05fc89d4f498f621ce2797c08f012602447b891050346405a794cf2911b60cf445e4f29866e3bc61a3892a842712141094e11811e02446edcddb1b7b36f481281a11f0d1ab635687dc9bb7376c8834df189d211d26f6c615229937a601587089bb740640d18f749b7b06740cf8f489b73155c4734155a9d251240aa4c2580ae02ea5fbc203040a198a5f3c7850f361612584c48506da0f4ca8584388d43043c273406380c607dc350448989120db42e483d2959746a40cf9142949b023424387629497116422f8fd4942b0c9c0c849e3821603924efd30108024c7a4ecc4a107c506560ca83cc93ab52ec29c49bf8a6a10d24d5c5d9045121260228848932303a401d824d0b2a138c0cd8e1092f3012c097496381260a84072494b824e50da49bc6a50d692466030946691df53eca6548d783f6532a451c1f904ea532a439c66f0cc5212622d8277014a51cc15b47bf82421c2238bc4990e2d05660df946b02b111a604f846905e606a23a3c5f7066a08fc19547198f121ec430a85f48e17091430a92968c3f02d40dd44c1a79a1a021dac79f0fc1052e08d8190828b052c00e814484f30ed43dd861f076a1eec3de86fb0112021c13c8849035204b43b984c112c5187e37c808704f2212404481a70c3e1d1c4d5461f8f7e277a2aac3970a0d0ed6046808b0c3e0e1c4df427984f21c644d5427992c60234044855513c609e44c8868d0f121dc438583b50981207e28087c98cba16da260c4c1011a021c2838383072e119c4a5470b84f2264448c89df0e1626ac3dfc52112c51c2e2aa89e30a2a022404685570d1a1e143cd87bf0b0909e64ef89190d3626ac2aa89e30112022c13c870a8f7f078440f427993be1a6c4d582790f7e0224043818d1b791de627694348e670a841ad471f89da140213cc9df0e66277c2aa89e30112022c34d8279135624640dc818d0e1723bc19e83210e7a1f8ca5a897888c71484388427993be15544f18089011a022c34d89ab123209e443980b512960bf43b7949d0f5e17e44ea8779031a1c2a13cc9df12321a6c4d5808701160abc13c871f0e4a507c3b989bf08c6258a3dfc55513c60224046808b035e1de44ea87bf13b217e430a87bb0ee60bf44a587c9087a18c46ed47c9a24a459415186328f7f1a644ef477993be1a642aa8089011a022c3bc84430a9a152c892865d0c0e0a8c3d9c4a30c711de64ec8579011202344a584b91bb2375c24887758206139a3a3c1d7103d130626089628e2f0ddc1ef44c1926e277c34d89ab0d32276425d87170aaa278c28084ed0982))))) (q (q (q (ReplayFast.packedGroup 6 0x4174205840d272541769c4840f271905ee036806702f6392c82e905b20bf1034830505d82f60564033806d1c96417c830840f20ba1634839c1e9136d05ee0ac83e701c20354035817b07ea0fec1fc907320de40d483a858d09d247dc4d485c90f3b193483b417b80ce394c1f3817b03d21aec2978e5082f7019c0348e3f0f3a390c499817b1ca124ce0b588c38a1a20323cec5910b2a39441f88e4e82f716343328e4e82b30f9c07080d500ce15e4355815903d205ec7278e5309d2019c0358e4500da392c72a91f70b13171c4ee417b8b1215e40f4815907ce01b4033817b0a5e3c7a2c4c579214905ee0f4893302b21aac0f4817b118638242c4879c9c131844036806b0b86178448bc81d03c2245a2c4c5c90b11230e1f381e901c203540338e0909d2230c7984e0987ce07a42978e089e330fb47884e0d9e820fb478c4e0980ce3cc43268f3a8f3b01ac0338eca8b1318440f4806d00d617844ee417b8b121e74373817b104924062d185b89187240478883ed1e691f6604487d88bcb0ad435941598bca1aac1f381e902b2488c70488c31266484a461c3e701c203541fc93b311864ee2704d22307ce07a44808e0d07de3822706c06d1c19488e1f381e9081e0fec297921381c2035403693912712230e46184e882b317941f380d500da0564909840f080e488c92d81f52385496e0f4806d120248e68bd91b6a447101c1f381e900da01a4911890123fe435a911c40f03d201b403491ff21c5484e036806921ce07a48bd91c723ff05a4412415987ce07a41f783fb07f20564297937c82b30fe41fd85e507ce07a406a890102b207d48ed415987f207a41f385e512020fec07080d50d564ecc27184711ffa03a423593a7090a0234035926d277201a41f791ff00ba05a44ee83c30b9205649de94e526b947fe87e890121b9179635583e703d2038406a806b0bca0fec837903520ea13a48fb864d20ee17244ee51f781c2230a2f2c6ab07ce07a407080d500da416c83084e3081e101c82e85e520ad230e46185748bcb0f9c4e583a30a6117862f286570bc145ee06a81f4a14b07a44994e279c4e103c1fc93109f1342e40b491989c4f4c341fd932892c3258420383ef2621258697d83fb26092416329823a895b068c25641a1920a44240d08f88920b068c0ce8f768d572414206840b0d560f9c0f4806d0a5e4e4a4adc4430c0d0566175829102b124160f489051267145c4bf490580da1aac0338f1f07ce2412497c0b508f124160f4852e8d5707a4355490189fe14c2355c06707e60fd41f886ab1e71230e33591f6900b542c21a47ff8ffe389c0d08e788fff068c0ce8e24895b028c256812e8d4701b40338eef07e63be2332c06d00ce39541f98e4a83d31ffc402917b03d219940a986a30a4622fc45cc3130d26488a351c1e90ffe19940a980d503ea009400c90a5118519968bd8805125e148c4ad41e98cca45ec06a81f5100a01ec0f489010a4624120f4c0f501c201b403580692122424c84590830aea11fc2e386a3000e22e4a914007802a001c0f448b985260a4484a869121111996070806900ce19949388e728ccb45ec06a87ff03ea2014036806b00ce22e41748153125e241c4b792130a464a947528e911d3619942e382eb12c224cc74b48b981aa07d40708067117249c475148b9a2f603543ff81f5100a009400c89011172148c852d0a5028e0c4c0a8517b80f60384938917a905301b403480671cea0fcc73547ffa3fe1a4c91180df06b603843ff857510521fdc1a192f4a3ff19e440247058e0a1ad20a8c06900ce48e20a7c151029e513a8bdc06d00ce44049cb840d1e4144061fa83f31e79429e1fa930e900b440403d880524f201b40338f3707ea4e42402c07b094e429c88080d500d220148bd831303ea240445f908f02a624ba880c07b094e1aec853c06d00ce10b2852c669062247fa4bbc06d00ce3cec2e48f1e80f749e403d4933a9b21792462d09d1d6a05a48ba479380d601a40338ec7214a05a48bc46bb8d761e4c4b7851d125d1e4e28c851b12651aee40988050a2e2032332c0e10cc901ee462806b00f649ac03490fb25464a9c4bb80df01aa07d48ec816906261fdc17592a926b501ee46292a300d2496c87b92a700d201b487283f901aa07d484880f102ea2404404806900da439403590a701c20354033807b0856440435d83970b8e1e4c273863d0bdd496e951850d118a4a9c0b68977062601b4035925b01be1fdc175934525531a4c1ad52a780da01a40338f371ce6143479052a392de4a8c483880d254b035403381e103ea3a8a062c5e3018a1792951c96f120e4a8c40680d500d207840fa9090a5472314483896f01aa07d440681e102da47624bbc8c524f201a4036806b264e4c3c861923f0a1a19ec33389770b8e4cb293cc0e124e31a4c2ba517b81aa01a48bd927102da05d40fa9086a4e345ec06a8069218205a40fa91a08ccb19942ba517b81aa07d48bd806900ce498e77a816b1cc9231607086930aea231291cd0652472391c034806724c3058c732523980d241948bdc0671d294196832816902de4022832d02302ca421a816c165217d231633c88c501c2035499090118d3213a2465c16923452316462869301c203542918575119640440fa9064a02303842ba8025003240440a3831122f5404603480672022) (ReplayFast.packedGroup 6 0x1b40348e6b002a0bc474d81630ac6209429088088ac7019c03680691cd63c7c28585931e41122602180eb09590bc6033806d00d239ac2ca859b1e42142c78f41df8cba14120bdc7c90a09056600a806700da01a473583e701aa1aec78f852f03d2056478e817b03ea3a6a0bdc1632595056603680670d763c7c29781e90aa214a40348e6b025a038406a84e322f63a6c0b188130aa6203c276854708d6141200ac3e701c203540ac84890ac605ec72084e9002a019c036917b1d363c8c0358ec10c9a3c942e2806d00d6178448b89a8802b0f9c07080d509d201b4035806900ce122c0ef8ebf1cd23c5c8bd81cd0a1e171c74c80151dbe19442f08e0d1c1226a200ac5c7051203dc17883d3001e00548f641df87ce122c07080d509d201ac034806706d20fb473a850f22f607347528ecb0c9a01b403580670bc2383402e82930b9226a440e87e907a6521c0ef86ca9c8312242b18e409e333a6474f83e91d35390603680671cae39047864e579c9a3c5c1f48f349c833c741ff8f2282f7158c244806d00ce05ec83a8eee82f7158c244817b00da019c7208f0d1e4601b403383ff1c9f166478e4e4182b205ec24485630b32393c2878e409c9f01a40338e6907d239ba726c3f31e3139060bd867912fd260e73483ed1ce9158e0bd85630b320f9c244817b00da258433c852e8ac7260c20384010ac601b49c6438582d20e1403949838ac6122403689831c4346ec9b4498380da12242b192fb02f601a486b89831c4205a491c4e218cf220924c1c06d0912158c97d817b20ae01a486b80250032166c8db8169104a148493747b980da4dba2b1c3fb07ea0fbc244937b02f6260c2cd87b907f60fbc244856302d246f24c1c7b907f60fbc2448069130605a486e4983a2f646f23dcc15909120fbc1fd85630f3b143c40646658f2a1b922b1c06921b912260bd815907ce038406a8069005200644c18489075a13fc2b183f507f6404c837850f09c6166c4068169205d158e03383e7005200641d684ff01c203543328e4f0b32138a244d21302f60f9c90c8159130605ec82f84890f3a158c1fd859920dd158e28781cd0af2115c24580e101be01ac033805d1c9e391482d8e5508d611c426b859b0b8e39347108e430f9e0db4075875b0ebe521c3b287550d9610dc2b182930be219f431b8e568f3b019c034879c8913019c4c1815900d21224287879d9c7e0fec8094489a0be05644c183e71c820fec72084570916038406a806b00d241bc81a901308d611c427481cd20d23d441b687b909121e723dcc0e9011a01ac81a80df00ba009c3ad94870eca1b0436584370f720a342f8826f04ce40ea720c06708ae122c035806900ba00947278e3f1c8a11ac2388e4d06da39542e387cf0eb61d9421a85330a6a39040c9917b0375417e4c1806707ea0fcc72a505b810e0234710846f1c99260e036806713064b3c82d905f1c954b3e909817b07ce486627f86790a5926ee30b85ca931b185c4c4c3430d05260e0bd859907ce05ec0ac855101c2035427484e308d614a427c8547130625bc4c4855d0d2a26ea4c1c17b07ce05642a880e101aa138c235852909d213e42a383a3131a155c2a986951305484e1f3817b01c20354035806724261664482c90509d1484e0339213259e486477952cfa4260fd4351521380ce01b4777921326154b2e2bf8812a593438c20790e6a4534b3c20792d082f705ec91452a78a16203292dc0df0d2e0d6a914c06b00ce08da7fec3f708063c320bdcffd02f5485e036806720e6496a7fec15907ce038406f80d500d2194c27484e505921a6c2cf845704de485c96492a307f60fe423891db21fa48a49538ffca59305640348067259239c4287897ea59301a403383f71d4a24cc73a521781aa0f9c07084e500da01a403392171e3e39ac285897ea42f115c036806920c211c4964840f242e470c87192a71fd14b260368069238e486c8738fed254f03c40b4803f29da534c0525061a0c24dac207936ea0c3101483052a387de0fec1fc937c82f701b4033817b0f4e4a9c9518f1ca54f0fdc1fc8f3482f74a9c0bd92a2a54f01b4033940d1e7149e60fd9402a0e70fe40bdc3fb07ea4eca0acd07302b249e40bd52a5851a522a93cc06d24f24a8c2c99391081e4e5a951c06d20b949e61fa83fb07f24ee42c993b2a4db072ca81417b82b201b4033817b281a3c8c036806724b7503479c806d00ce50341f88f3482f741cc0ac859302f5488e79183eb1e2d47fe78f90779e260fb479c417b80da019c79b8f2107ee3cf20acd0730b320564839806702f641dc79e858f20e538e6793845d1c7147de0c691cca0ef019c1f9858f1e6505ee0ac907300da019c2c78f2082b341cc0bd815900da01a483b8401080e0fbc8fb852124464e2c870859123fe4702911c06d244547de1f78407080201b48fb92238b1a4e5a8fbc06d00d2009400c938b21c216440a191c1033603c40b481bf23ee485290cc3fb2645484e2069310a0ef41cc0ac817b0b1e41da8ddc40d26dd42968db83f5237541de03690a50b3a166483b50a5a14a01b40348025003203c4909936d21ca13fc0df8143033647dc90c521387ea0fec2cc93b6a3ef0e14a7650a580da01a42ce85990b1e41dc0b490e507ea43da83bd1d307ea471283acef907da3bb2839c15920e541862039392a0bb)) (q (ReplayFast.packedGroup 6 0x139202ec04b07ce038406a806d07ea0fec02e80e901e2258471393231f9e4694238859b09c5017600a803d00e6012c1fd83f5002a00f41f380e101be0354036806b00d2017401386b30d6a1d4c36089611c4e4904862932300f6166c08984e308ae11ac238931b1f9e12141b68437014a245c2f8826f04ce4a2203dc6b328c21ad400a803d00960fe409683e700d601a402e87e5033a01ec8d090c1247a12043e681bf02264c5c242836d01f1067600a80690fca1acca3086b500960fd401e806b00ba467c85f923b0f9a06fc089815707760efc07cc0f90d4901ee00a806907ce1ad4360804b07ea00f407080d50b32138c22b8471052206742a8807b10490a4684387e91eb5067600a87e50d6651840258113033a468c108c1cd0a1e055a0cec01502261acca3086b5007a012c035805d0f861f340df83bb0a1e0efc352923f01f308443b1404b81f2012c0368291033a48a40ce831901f20054025834d00da0f9c07080d5052637d482e434d869a0594079812d07ce038406a806d00d6017482e847d090212b4207925d270a0a2492986b30d6a1b044c88385272d12b60b280f301c20354036806b00ba49649c1828924a61acc35a86c113220e149c844818052006423593d70e220eb223ecfed081e3fa21c2c1cd14990d3603680692591067600a804b01f20ae414880df01aa01b4035805d033a059408987e5069a45ec0f6859103360e142069257259a4e2c14480f324a60734359944b28c254d43b182e902ae156c1aa8183101e06348aa438582ca01b4035805d24ba4e349689397051203d492981cd20610d360ce806d00d60d3492e938d25a24d1c14480f524d90d36036806b081a495c9669341051203cc936419d80da01a40ce431981f2012c036906105720ada178c2af06c90ae62cd917a856f3884200840727190a4603683e70522417407080d50b3e194c2744293a0ba11c483042918b3a45ea07cc0f900da37820ced0e1081a439a07cc0f9056a012c206819d002a03c401e829305210ad62bc82b6852301b403490e681f3067407c804b002a01a403690e1022605bc078803d0699067607c804b002a05bc07880d500da01ac03480250032066c0d1819d056a495c8708fe722aa06fc05b819104de0c64148827b242a4a74a7681f7051a23ba148c02503220c64034806d21c201ac92b92cd0522494ca8186b32682529c50a88d725390ad6025806d00d21034873804b081a01b4035925d002a066c025840d0572068c0368fed004a064c025801501aa006405c80b705e209ec206840100da11f4240846f070a486c94f808d0569120620684010f7111f6036848108fa0e14237854326d90e16036938485e306fc0128191081a05bc078806d052212b41c282f108fa4e12256c29101aa006405c8025032606fc200816f01e201b42378543258e4db43e0857f0902540c17482f12666496c3f343858116023494d83272a064cfa148c06d004a0a24148828d257a285493b42f1837e05bc078803d00ba517215cc19d00da456215ac28d0fa90a4e0df838483f70adc4204159837e03c41c240f981f206fc034806d0386439402580150b2601a4036816f01e200f41f380e101aa138c22b90e7080e435c03984710d6a3d8436087e881f3012c00a83e701c2035407c84e309d207ec0ac845702de03c401e806d00ba194c3268293080e01cc35986b50d821fa47de8fef1fbe0a2423582b51fc90a4e0b7803d1fda4b443f494d324a5056607080d507ce13a4271847108da05bc078803d00da0174329864d02b20a4c15c840726ce179403942b9852605bc078806d00ba4e1496882b5057107ee07080d507ce138c025806d002a01ac0fd8fa108e24944203925c83f701a4036806b2142044c07080d509c6115c0b780f1007a12b20acd371080e4e6a07cc04b002a05bc078803d01f2518c38040f98af2012c00a816f01e2079400a804b01f2068c0b7806900da3d842c98feb0b324a9c7f440f9833605bc06a8019017211c409685990a0e2022025c06d00ce00540ac82f11e3e1aec74d804b1c9e15e4033806d00d239ac0df811302c6055ca3487010dca1e5401280f903ca066c0ce8e85032614cc2c78f2109021582025c06700da01a4735801502b21aec74d81bf0226058c0ab94690e021b8c39586dd07ce012c78e80f9056e07940cd81a303f638d215bc57f0d5507ee07c806700da01a473581bf0226058c0ab86e30e564ff40358ec101aa017400c80b704de07ec76982b704f612ec2588ee10fce0a2436641fb81f2019c03680691cd606fc089816302ae51a438086dd291a01ac760802501160a340fd8919299612bc18c81e503220674742404b80ce01b474d80e101aa138c274863d0daa2074021804b1c6a11c4786481d88ae1b04033806d00d239ac089806b1d8201743f48e3508e23c3423682b71e363b4c1b58916856f035400c80b704de01ac03680671d8209ec770828901ee0ada3f4c1a30fd11b5622b86d50d82019c03680691cd63a6c0b181130336207471a847112f23c3248bc08b03f61a9240ec0430fd303ac05146bba2f6019c03682f10b3a3c7a178c06700da01a4735816710190566033806d05e23c740ac87a71e3d0566033806d02b200540348e6b0d76058c2ce8e9a8d77056435d852110491aee1f385638d3614b2178c15900ce) (q (ReplayFast.packedGroup 6 0x19c43314ecb892213a2760c6670bcd2a4e0ed81d5152539ae3498bc89caf04d401b4e4f874616fa726c669062619ea720c455092211e23eac7d5159928260ed8a089c4f0254280850306e254a26a5c5591a9517561d285d49c431414706c11b0281382612885e09beb1a645e44de1802a24f23c2c031006609b407184548d8b1e143624dbb873224ba6aac4d501c934e60148d389a830b0c1424d3f828e06e269dc0330042051a69cc0e108a934761bf845499d312741518ce899e317ec3c4853c99df0dfc50a4ceb840a16e2674c26d006a1152633c7b1066a203a526c10d09d128561b885b693ff127431b4995972a26545cd49e3873216fa4efc5a3132126ae3da87c70c8d26a630b8680932b2e3c5cb90b31721260e4c18d409323199c2ee49838c2e34e24bcd2b5230a15fc95c496f8c2a186c67549618c2a186c6c5495d8c2a186c69d49338aae156468e492d8c2a186c5e742b98586195215ac2b5057124662ae8d54922f155c9e24907a79a1b52482c9df1de923bea0f879891af009c06f826c9187184c69f488d8786172a2fec61b0bf9211e19e8c66869b0d34678484189aa20a61cd8478903b17e430a88138f62203e3ef8682901b1a645cc4809874e16f23f7c6170d051fa61d384788fcf1cd49e347e5802a22323eac1d714b11f4e00a892c834b076c0d247d183c227fa14fc1fd053e09b23e7c2c105091f367a485fc8f73531c34147a7a05641b42bf90708efb0a8c31b41c383861df21dec1c707791ae607a86b88f3f40a47c841d9839a07621ddc4a707751e761fd8e4c8f2b4a8c830472b8392450a158c0ef05611c0614d89e284970a3c12546e5890a1f42371c0650f9d0486090815e8dbb0a9c4d546d586861a1235dc2cd06551aae300941a8d4b0a7c9e8455b8ab618c405d46a388a2113c27683710a0918ce11886548c63007c01085e584ce038c2274595831a152a2c4c18d0ac3152433083308ab7035c06c8267006a113a258c4a305460392179c2fd05e60bda257c08d12f64f044ca44ad831a0a42079c65f0bc5001e079800689030b34196447d893a0a8c3018634800f001c8f24437821e042c2d043bf8bd236621ddc3f5056d0e161a68cef0c2633d21a6c6170c2a33a218cc5a30bb90ad615a940c85730ad479a87a71e710ad6839905c82bb03f40ae429384b20a0a148c4ed0a910846331873f03f716bc01b41a386620d720cec1fd282d04a60948545286d03e624d85430ae5029609094ac80f716c4220860680e718c4071863280bb096c13e404b80ae02da01ec089022e0714a2740198a3234c200ac0690096006400a803d07f20fec87e403d80d2019c73883f71ce9005603480670032012c00a803d1cb60ae403d403d87f601a401e82b92125005602e80690032012c00a812d07ce074405283f507f601cc0dd90f900d2038406a806d00d613a43268f692152440c2f081a30b92211a039c3e707de0fec034803d00e64372052c015003201a403380a51c46068c0e8805d009604b41f380e101aa06ec0fd8e6f09d2019c034806b1cbe01b43268e750bc2171c42340a580ce0064034804b00f6019c03483e700e6260a02ec59900d2019c00c805d00f720a4737405d8096006401ec06907ea0fec87c4019809601741f783f507f600649bd807b0572005402e8165009601ec1f3819d002a01740b2804b07f60fbc01e801900f6044c1f385790b1a46f407880f90149017600c807b002a012c02e816300ce395c25382b905220fb474c405d80f6012c1f3805d033b0a4c297405d803201ec02580671cae20342c6850f1e2a0fb479e4019833a01ec02e804b002a01ac0338211003205941488679056a0c642c48e90863301ac03382b90b123b1215ac16507ce01b403585e101c2035403382b522f63a7c32684e8856b16642ce8e9e8523019c79a82b91d49006603d804b104a006429082928033017403d88250cee0f9c025802900320a42108c07b07ce08442bc852f042215e400a816300960a4e3ce81e8842300540b1807b00ba012c1f380290032204c10886770a420a464ae9208842300540b18824833b012c03383f507e636ea0a8c6210bc102960df8113014a51a438081e503463f8a07cc0f100e61f4c052c21126fd01ee02592170096029400a807b02ca1e742c9804b07f60fe49dc40a5802a01ec0b2804b0f3a01ec00a816503d2209203dc01500f6012c0b388c280f701ec0338015025a0294750806b1d8e017402583e701f20ba41758f0502a23ce41f68f1300e638ec0d181bb0fdd05460338ea11e620ad492d881281f31fdc1898824814b012c90b80670096035403d80a503e60f9c07084e301f238ec0cd845709d2129c0e881511e6e1a542ba4151802a010c089804b0a1e08444b789070dba1b0405180ed06ca162c3cf874e81f3019c1f3807320ed029603385950f3a3cda03dc04b002a019c0b18ea1242e167c8bd405d802a019c02e807b014a05940b38ef4814b01ec025806900ce39941fc90c080f70054096805d02a2019c025806900f639941fa82b9205901ee033805d002a059409681510572029202ec06700ba01ec052c6a31de501ee033806b07ce038406a890500f6017402580670b36165477a8ef70a12203203dc06700d20174732804b1d2a24cc4068ef50a1e163477b407381c2035423884e30d3a) (ReplayFast.packedGroup 6 0x4e042a646fd8982063416693aa898313043498b730cee1a4c37e488f8d5e1d32362c10d03e9162e3628536898313044f186770b161bf45b9458b8cee1aec34c858a8d770b3435d479b8936114235dc31505c113062608b730cee1f4c35d46fd92ca1aee166943b1a724b542dc458b970a2e3c5ca84331329130633b858b275a1a646f8888f07261aec5c8858b275a1a646f8888f07261aec33b8afb172a2dd45cb8b9b171e2d8c25d8615055e155c260864a8d774a24166833103124fec3538311004e1aea2c5c58b0cee33fc33b858b1a0233f465f85570f3215c42948e188b1719dc2b885290b16347c6998d2914fe33242ae851b1c31162e22b867728720b349e8817d0b161bf425a87990f364e7c2198d208f371e649cc939f1266349a3ccc5170a3a29ea37ecccd19a610cc8598699199d1aee1668d39006e494406f835b0d75162e33b9439059a32246968cc71a5e29f40f084b50a3a162c3cd87990f461ed49e687510e8e34ac37e8c1506c550ee09c82e4a8732e3c5ca84330d322652a0dd3c5282f015c0dc53a9831a2dcc33b93a905a6505c85453af8c2a2622447d3ad111e4eba37ec5a30dfa42a2399c3310e660cb2324c2af0c914e9600f80312749505e27a9143003e4e92a06c353221d1e963d287c4a81754543f154098c263632681c55d1a054ffe14b832a898313043e253f581b215d29f9c49b089d156e0c6855b0a954fc611f85f6a7db087c2f153db83c20d929e8d3a92286007c01a83ad0b754f160da81b901fe02ea9dfc01f006a0eb2439c5a310e54ebe2db92d58b52169c96a47e981621fa29d6c02101620e9c72053a98cbe16a48a153a5828e4b329d1c43d08e537c6047809501a603746f8539d8122008c984533fa766476c2bf93b8a63b4b3c19552a3804e081c12e80e480332a0400c8d24a51333ac928d31d25a934e6048802d22852dce33b8b98911f035444748a582be0c0a447c0e11a7213a42394677a6ce223c34985bf07460e74447869909c222941d483950ae24cfc928934b113607a493793b109f213fc81c92d5254619dc990488fa6ce16fc1d1839d114a223c34a84e1072a114c5df852f27464a2444d939d17aa2e2c2198bb2914b13b4256818d0a9a126c95c489b897212ec5b9488f8b7e0e541d1845307520e742b88bbf27524d2c9d192d70a5e4b3c9d2889b114a10cc44753a98b7e0e741d18bbf275205f49d5d14319d60cc29d4d3a326962e2c5c084b527522e745d1843327314ea69cf8bb2a7472e0428b8ba6a5132e945c48bb117a62dfc21984b525114e7ea6785530d894e6e30985f6a733160c477853aa703126c2ba53718bd22f429b6c5e30bba088c31b5367859a12aa937d26f144e14645bb526f8a3a145c516481f8a46207a928d34b26ce49bc333941124a149be5c48bb117a62dfc219926ea6974d2c5da855317514d9e5d28b8917622f4c5ed8bcf0aa649b29a5c5590aae2e7299fcbab173e2e1c5dd8bc1177a494e2199252a63b037c133531989ce10a298bc5570c3610cc9d65309865a0cbc04992cea5b70244049832ea5af034c0fa900ca5ab4b3c01b8189228546c696a93550b0246c296ac57d0af646b2969c57f25b94b468d793530afe4d6a967c2d905b600da966c1b5037203fc0fa4e419c8211da965c10309d14b261578360a58f0a5c13341e5870200da097c12f288e079295cc3a3254f0dc422752a385b216a4331529f886642ca944c5530d8a4f023a3c61b0e8e1a0a937c4b5273d49b62199070a4bb178c2ef925b89420f72928c5a324a1495e19a910ea4a7157438c8536a4a3277c2f1849d054e18da887c66905a60cac196819d0312443a920c3a321dd48ee1698353065948e61698353065534fe32e85de8ab7162469f855aa4531e1c3bf9418a4370dc422945118a2248663bf8786a42f076c2c241a58d3206945ea52158a5e1402909c63b0ca9069634c81a49a97155c6a55209868652d20d2c69d0d2a06928f6c0b5050506965df81a517662f742ab843120e22f444808bc8a3cb16bc33151bb80aa040405b51858aba155c6ac517b816245561d28478a2870cc419682a104cd44ee204840307ee4da287cc65f0655439e27685010e221a8e1b8863180b20eba0d2c80d09da15240be8f5b095a10c45e481a50d3a2dc455d8bbf12021a543518bd117ba18c437b41a597922034276854902fa12b421883a30a0a43bc0968b7115762f4434e8bbf034a1bdc3d885e521c31a545ee46a3834a04b428286a307520dc49fc90dd8b5216e286bd3f70bc1204e30d88130bc942a616986690cc541de1ad832aa0eb0b4c19950718bca510483850738b5216f2838c61b0d0141be2ae8d52a0db154c6b05069961e2cc40a98a24a0c3099c195505f8cb6197c2ee505d8ab21a0282dc61b11191a9e2df85b9074e1a9a82bd21f131134fe7ad843d031a16242a4865d0cc20cb42de82a1074e099c69f802712c540ee3378308a06b1a645df4fe38b4619bc7f14d3f815634fa818c69917a940b6151832aa0530b1ca8d4fe983b607545174fe786fa44ea318c7b10bcb186c2fa455b8bca18c42ad818d1a7d179601880330bc93f96155827c9fc708942f14fdf858609f27c8c2ab05013da611e8f6182ba0a127adc4f5031e15227a8c491089d3b861bb8499089d1d163a287e2982b30541a18d2e9dbf)))) (q (q (ReplayFast.packedGroup 6 0x48643f28036a433023c04a8476a3ff1e548ff4ceb8e2e1b1c2394c8da7724e441fd8f368ddb0e9c2df42178122024c06d8c8d2739009686e821705863f7c48085bf0b720a14049865f0cae169c2d2805701521a743769419004a4fb490c8ceaa8e703f405d54018b4e0e542db42c7a80206ea10bc9010d3a43742df8b9925ae22a4a33839520c60b1c5cc838728ce13fc10b51fd867a47f210bd4730376085c06b9476a8cf0ea42df42c7920216fc34e947528ce0e1ca2e8b99072a0ea496b82c7026a22a49449479006d51f6115830ca8f7197c32b8306858f0ea41639476a8f316a410e8206a8ef02ec0fa81baa8eb0afc1638b990b7e16e41d485a904520c5c0418238a8e702ec39491eea8e3175c3314a3b867a28eaa35d163037551a633785e2a8cf1a741c384c0a4bf0ea492f546589da13c4a1b53eda7da00daa31c11f037118a6310862904d9484e06b81f4842f458c10b9212a8c301640a352e185ae50da63dcc7b19794b5601b81892611489e0dd81b70266489a930d0651d2a4984723527b872a13bc28252738c421822913c091006d479e04880930661261e939898723cd47e697593030cfe4c1a8f7d2d50ca947a63cf92751f5a09dc8f4500fa86e06da7e0c095201d3e5e7cb927b1f8209d48fc4f979f2e09c413b8fb29f2f3e5c13991ee9ff7489c7fd827725c12c0e1a1833d1605517e266854a942b062c50a545d852e09a2a2bc5750a95515614b829d0c114b4e14b8264a3fb1d143414d65a55e3f1413b91fc9aa34b4c8c742b1808e0ac267fcd5119fe3592807c371006d33be67784529ca351448158e5102d2403aa28d44f1ce205bc847544f82c60594750544d854209b29d6d3ad1601512e1be844ca893057c1844d73a30a35442ac8d72a88f19742a65445855218ea63dcc7b066e311aa1fc33d06c550e68ec935b06be4b82a0cd3f9006e138c06f9212a2ef1b1c8bb8654a81b4bcc993867f2655502627a818b2812502e9f9854ca813151c2a4844f03164fe29f6c135256f062496647c1a1823bd495b923d0f824682935c66f2512198a5f7cbef24d52f8619e8be0a7a30dbc9c041258612049433153c181ae0d629d6cb5f048a2f529d5c3f3081a3bba9d4c5b90cbe0b829d2c60d0c4a09929cfc5b90cbe169c2d482e5273304cc01b5381859e0b4401b525f872a497a944c2d525114b9e02b945ea5ab035c06c863aa5130b5c01b525f827a4942675cceb24be1952935cc55068e300a545d2f10b02465a499c9331515497e707826ca4af0cf434294c70641494685e82e5059e00da914c13d05cd48661518ceb04d9443e2e3926aa0c74f2401b81350a05415e05a84748f730cf43dc832097cb0cf41a18be49a534bcc95b835f2341294619b8a509517347c2ae8d2895072a0c545855d15092a465488c4b8aa62a225f9cc4b068e2fca5f7c343067a2fba68cccf9096a34626bbc6691aed386608e811f0cc535de16b83049aeb0cf43f74a1589ea15222b0c5a504b6182450a818d0ac20cbc1548691191928566ba8a1497132e2425a8b7e9aeb096c8f64a1584b616943068609093a28542264d55893e10b26a7c6610a0134e66928a810a363342699d1a525760d7c97b4d2f831a1532696c1ab0e6534ae06b835a9a430dbc1f04d0189b610b267fc4331a0933f614d835a911b184c4464cd38d3a1302667c3430e8a2622666c69b098127562ae89d50d012bee06c85768a730d0c5ff44c1898214e457d8bc8998f155c4ea86d495f70b342558afa998b1974277925c83f716b40fd4cbf872e54da64dc5af27d9324e0c6832c99130e44282451382a61b543c08512986707840a99086984f0d6c15482a50bc13056390874a95f714e42608d368ea71d4c35f4689858e137c32a44618692118229cc5390982327c34c8d8515f635b460a8689184d1f1683187c48d1314e42608d83281a362430a8b37055e354c887855d066a487c344477f86221dfa60ac5390982327c59b86991b0a0abc6c186931b120d0c30a905697ff15744ea868497cf0abc90f4b418aba14fca5d86d4966702c40dd496192c250246c84aff85b6450a546c55303c21e3628c8be727811dfe09e82e28d770c5433d45398d7605f434c869315f613043c68d4b0a7232ac6bb8d5d299e1e2c3f086d50d0a495c61a453989822bec34986bb02fa1a643c68d4b0efe2a3429c878b0fc21b5434086850c2a0cd48878c32951b352c5998a8d1aea0abc0f0861528161a023bfcd4b19261dfc64d478d995e36945a08d611af6533c3c6875105e207845524585a4be16123c3c5570ab2353a3bfd4cf0f0e1e2c3bf87e1296a1a0419a8615221e2ffca0c8a5c8d7713043498afb0d760b4c34c82cd15fd2a0e2ab855915051bf630a82af25cd1aee34c869315f6130437e86690d762bfa37ed2cd066206748a180310d262bec34c84c10dfa04f457f815f06260c2257fcb6b15fe2f2c5e38b5326960abc9104afb8d262e5c33084ed15f52e5e0c689950d6d2bee0c68afb27f60c443994b85887a15d25b9c2c9046d2bee9d2914294fb04f40dd4a7b82a6154ca6792190a2513262648d548f131e242fa46fda2860cc401886fc94cf154c91494ce8f331b0c1f246fd806a13dc5fb4677836a06dc02a81468ab71e64662851914cd130637e8b7309821a4c0c686770ab64ea43998661132b) (q (ReplayFast.packedGroup 6 0x3ada021c0951e560db424280911d16023c71e806501a600bc00d83d3079e14341f383ed191a3c541d783b108ae1a6c27f8e53008607d43ec8ea28137199c2e08095005e006c04980910916143c04d8e871daa0c6c147815b07a60f441b483e71e1e0ec47f8869b12d9056e04a80931daa023c71b875b291a228c759409b8b82023c04886e30eb6514c0ad809b1c4a0c6c08b872a82b71b8c3af875527fa143c24581cb0126024473e81170a6a056ca6d83470ac9026e2e086e3290e122c0e5806501ba036c0428091051e026c36580ed01de39fc744822b0bc219441dc41578b8202540478085012602447188f011d023b440a78e6701363c1a0a7c69b013b03742ba409b838a045c1b684850a1e14d40ec86e316121d6c3af94530eca4ff43958183086a055c1238249013602740a747618d32036c069808f012608f4354c28305910c3633383132a41082606e80db01a60824337830c8413549ca8989fb0b82136c46a892706860254780836d090a024c768808f1c6223546f488271cce054c1e9875b0ec21aa4a2192a51d7a08ac757879f008a07e41045527aa2627eca93866f2a41549e46a892706863baaa90c2250bc6197c182430d844a178c32f910b06191c3e04980910e1d544e34989cca9b7024c0488e7d1cc23b6437195130e553b3e43c89e9048a23e2755ce2d1d5609dc7674f2581ba15da78dc31b1dfd136e78d89cc861700bc00d84db1e8e10b418584289e37024474280931da6025478d80dd01b61a4c34d86990eba15d42a58f250c16536c2f98996aa3f037406d951d8d261a6431b551b8a461552a8cc7170d8e11d2a8bc03500660b72a8ac2372a23462c14241df8746077c37551e58cd6479246bc283050a235ca84550f832215328aac0ad05060a1412b810f22aa00da14dc29b01c95436883839709de3902a85d50b04ae4c72a85c037031e4c222b3c43d0ace151aa83c093012a12caa82c3a90b79540e12d805d2a030a0ca7fc101017153f62d486ea85df054c1a182ef06c14896a8b9224a9f707dc1449522a9f302b414254f794aa11caa7ac471049d53ce0858284a9e300bc1f24a91820206ea541ca8315222a729e3c66f06191f9e3f3874a9fcb0cdc9e38361047e3f92a77c0a905090496184812502bd51ce0a5854ca70f095c1985299803e4a62939c055017d499e1d185008b2b110c2ca488d8bd22232185c3b30a3e0eba0dfc03b247904be1af828b0615009e01a802d004e007c98e4113822606fc097404f809e51ca931c0590a010c761a3831ca4ab18542fb523789463ad2896c5ab24e542d61878f9489af135c239502ba5da171c91b4c53811602248964bfd996a314c1a38bfc901f0a8c13645f5901e1ec42fa502789260f8a358d3c7066e1ac264ad21d20fd211e64a88471ad1407e80f92550b86499a80fc5c70b8a4e1a7a5d0271e953d3e7a7901f033e40aa813d027033e406a75ac2a90c6d398e931817502d2430272ece5d02ea05a485a4e5d9d6a398a440ce5d02ea220275ac16b1dcd397675a816b1cb953b60188140958b169456254eb9c320502a74c11703052b16a2a8ac4a9cf2fdc13254e58936150c8a954e3864e005aa6dcf210a6a3c6a809c169202553662998192a9af18dc2ef54d3875e00cc0a054cb821e1392a62c411055901d601d8074a54f12449534ae3803a2b8aa61c08b01123dc2571c033075d2b3e01a803305ba1cfa503cae3140e078456752d1a3624b42a5fc27b040d503e028940e95d701440a34ac9820a07d252ac49906ee0f922f5c5c523721c4c3cb85ea940729540f081db1405295652a81d71591283e5078ca914c6075c56b4a0f941e2bac0ea8a9c941f07840ed8a0ea97b52b42a685490b760dc49f954b9a31608ca591c4430a992be657c8b2516464ea618a93a8a96f197c2dc54ad8cba15242a6837f27e51dfe165877ea9574f2428054a98f521f7aa53c44b0a8d528e2ec842aa9434f0c11a49ab935617d23bac46d0ee9527e2e485c52621001e14480068d5b1ab4342549984c2094c260546d81220434a365481835e064a91ec05f29ed404634d9010a44b12141b683cca323073491251898c061df2454d1912312143c84248978c565202443c5a50c1107a60f4897f0d26225a440c16921391fd691e82eb25e507a644b869303d21fd23fbc06b00ce08e20f4c1e905d2227c06a81f5062e22020f4c1e90fee221c3f288a91127148c4494887913e146406a8887292f07d40f0806d00d2423c28791c28fef1fdc45c8824a92716ac23d509182ca05bc84848af8d5a52d244bc8af112e07a2a48c16923b1225e44f8559112d30ce90e943e83d307a445448cba186232c77b488180d2221c6198880a91f0fbc9bd50d580da01ac03490d5213e172486449b782ca058c752489f913e26da49bc93700ed227e0358067113e522e18a82388027143c00954838cc613ec172548180da01ac2f0540788f6096c87c4ce9873a43ba3e1c0b508ed1ae63018ce8832b1b0ca03414f80c2053a009c1690d720fd49fe87c3002600140ca5479858608f2a09c0592826050aa3bc05101050eb602c83aca8eb412c77a8165218150662ab86848fa7035c06c86368bcf182435285e6804b00942dc865f0d3a50ec172813d25ae1f4c9cf539d816a3502012c0250dda43745cc83a3280216dc32e8505026a) (ReplayFast.packedGroup 6 0x3ae2123c1a3012623c4466891b13ae21d412283371da1082600080d301b63efc04d82c92a0e334c38781d9005a08a4047802b003602440a081ed0412246c42588210ffe07547214209811e024c04881cf048e171c7698eb10412392a123c08f0126024475c8ea91c8a082613a87ff105d076604780930506036c0168229046207649d4870f11aa23ec4f081a30412249a0ecc0db01a60b242dc865f03b21a6406d8355005a08a446a892711f62784104c3372055076606d809301220764199409b8136068c38780db03b30d6c34988ac834306847a541cf9c6a171c71541bd811e024c0c3ceab030e38a41388e2e830f09cc13a8eac822b045419b85c71d79026e04d8000822b024c0488ed31e363a1204dc09b25b6061c08a81bc82af023c04991e8822b541c06e80db012a023c049802d01221a6c3498699050215d431b854b13be08a408a88db13ee21fc4f88337055e055a08ac33d022a073c4378875122e21aa08ac0931d9e276c08a89e8839f0cf404982af0e164b0c4d88557132d06f60c392db2a0e037406d8095011e024c04888f50d361a4c34c82810aea23a447f863711f221742a58db90df9061e96d88df117a411c4309507123e037406d809501261a4c34c892b12461d7482c4157848a49d204dc18711a900060008157013627320c3c927030e0cdc96d88fa830f023c04981868347036c1aa418784fe47a443d40f38cb603ca04dc6990135056e3cb871281371a4c04a8091013619640ad854d1e49056e04d80950cb202442a7906b0cce023c34d815b08ea486420f8df082b701cc0c3409b81ba036c04a80930122026c34d875d0c1615d40ad854b030e006c06d81bd01ba025404d80930eba182c069936d0cbe0b840d141c991fe268c4ac887f1eda21520dec09b01a6006c18a81a38106148c44a409b81b60d6c06e802301a60254047802f0056006c049802d012219ec18a822f0d36020c04d83b90aea4c24305854b05ba16d433184f72a1a061a0abc0012a26273434c866901ba036c04a809301220c4c34d867b0eba15d4305854b02ae056c0c3c185129202540c389f7136a27a498b899a830f274c4d389c5253e263a0c2c9db135a275c4f28993253e25320adc095011e11d42118df082af089404d41158c364a5a075c04306b1026604a80932536171c9184001aa260002008c67d05d202540498ed51da23b6c24283010d22398476c8117038a143c29a85650cca4642000c01101ba036c04a8093000203ac4f089e511e20d6448d833d1e021a6431c809902b503ae000801109b6170c06e80db139a274c4768359122a0cf478586990c710006000804385a6479a000c01109b6036c0ab81150b8e000407589d700860d6c96d404381b60d7402140eb812a024c305400193ca233406d802d0452037404a808f010a024c04886110c7617c40a780010cbe12140d18333123623c41a191fd1c623a0476881bd01d60a3493c411581b600b411480dd0126024475c8e7b022a18ec0a7865f03463af4199831b11be22dc1a188fe822b036c0168229012a3b0c04981151d9a170c0adc60b13ad055e06d802d0452055c0ad8ecd0b8627020adc5c71381055e0ab85c70d2627820abc02b01b600b411481570e12397a0abc0db005a08a404a8ec306da12140478e2b012239ec0498eb90cfa019406e8085022e07140ab8ec90d223af4147831b12ea1434763815b0ade14cc0c386f328b61db4366843901da03bc2f88ebb01a23b120adc58d0b223b1474880ef033e0ef20abc0911cf6071404a8ec306da1214017801b0a1e14d42b287910f1e521c3b283cd086a0f9c1f68457075e3afa0a7c09501261832021cde901b600b411480dd012617c431d8043013204542e388cd13ca0d1c47841159d7217cc76640999da217cc785404381b600b411480951e0239b4761901f05d62332008c0db01260244a8980110086196c33781a280870044a8980db01260244021809b022a177432f8098822b544c02180dd01b60254049875c8137037406d80c48087053c08a804300220cd4a8984db02ae1a642d585c1012a023c0428093012227ec4cf89ed130214342878f2b1c7a3a2c76c848506da17cc21981c51e7e25542e88f471d9226e4146809b2469055e00895130bc6055c17d8c2682af024c2f180112a26036c0488098829f544c00880db012a024c048854d0cb2197433085e3013308940d140438022544c2e084db01ba0254047802f0036024402180991c4639b408a85331fe215d42a686590cba17740a78e6907620ecc1859053246d053e1b6848507da117440283ce822b544c79240998022544c06e80950056024438485770602511ca344043808600ac0af40438b82136c04a808f005e006c0488e591c4639cc7368535091607241b68043086a1d9c3b4948728b60f4c1e781150a120f9c1f68e3f1ce239a427f83b0808739cc04a8e6d0122396429a808f1c46116c73780431eca267a021c0dd01a6115c34d869909cd0046a8984db00ca0254047808501260244104830d1bd2055c0a781cf008639647118e611ce639b429a848b06da004437284391cee17c4a8f4011851e14d418d876b0ed21db4a70945b0da21cac0c280990022092a04dc06501de5222021c30d0ec237a40ab85c1011e024c048809b1c7a3a2c76c831b051e010c3ad948d1146))) (q (ReplayFast.packedGroup 6 0x20a121c3f507d23c5a10bc3ff2711082600f8035076107e679983fb271507be09e903883931d44a6441bd844a08ea0d1c245055e1ac20a3c30f285103ae1d192188133147c2814011992a1b52000c0010022259a011cff10046023c017802b003600b40a19227028d0046000809910a2004496b40998002026407589ec8133000441380111372075c069819b03de023c049809101324414456870f11f60914141887a813305fc04c88fa82af10cc3c4853681d7000483340d181ba025404894568003000406e802f07ca000406e802f07ba004406880eb011e00ac06981f50a46008c017801b005a489c0a1831505cd03ae33386ba81a303ac3338011011e00ac00d88951fe2148c34c86930cf607e4105950d25ae0504281865d0bbe08ac06d8359011e024c14080d102ae072418981a3037a237a0fcc0dd01b6025404986930d321d72075c0db004600bc00d809100864aa498440118d36004201ec02f0036085a008c69d0022036c01e869701d500f601e80110416249c049809120ea23ec34b89ed13e6037406d89fb0c6e185419e8e068023419c00840eda84214f204cc70f115900464f689f301ba036c34b89fb0c6e1854008403d80020374a78401193f6235406d892706b60d0c7034001802242d401e80110e1e036c016822906aa000447d88df11e20c5434988ff037a40aa000c011007a000403780990412249a04cc03d01b600b411480110e1e37a4000806f06aa07e410488d5066e209c04c85c701da4322104c0db005a08a4a4541f981b6004401e802d04520004037948b13c1076634c82c8807b0044000806f007a0c543b041a383463bc445e41a3837a0cdc46d403d8b820044387800100de023c04988fb03b2235401e85e120be07e443d81a3124e0cdc12089ed048a08247d64241812a024c8b94209807603a404a8093251e084c94641f9811e024c170805f845609fa01ec00100de00440ec870f011e024c1418de911aa23ec02f80db01a602540478093012221ec0d18927066e07e44f982c9055e44c493a92bd1f764afc8588243048212141b680e9007600f20fcc611012644b431389ed13f6091418e94c71311076618781c7844a08e20dfc75d0c1500460008011115906868cb8169216d04560b2904081db054c4c04011802203b444581a101b6034c0f692a9003600ac0a087090122045434981bf038e05940b79078838f20b41a187f8837f024483d8e1102ca1fc208ac095011e021404881151e8a407480c901b202a03a401d828f03820fec242923c837b0cf41a188b681db004406e80db012a024c048866906261a6407681bd2a421a6c349875d0aea182c2a581c703b206fc47889e513ae0cf46f641d98122266c47c89f7136a155c19e914a837f17a44598095011e021404980910c2e44bc8a6915b1f0245941478345090a03a40df41c7812224ac491891b1222243430b855722dd06f6049809101da41d2008c011034340340c2c0d30d3607d204dc3fb056d004606981ed003600ac0a080dd01b6034c0c2889522163fc404780910342148c00881bd0fe2026c40341bd812a05940b79091211a422c29a81bc834301bc0e3817328a1061600d802b0282036c0d08693038e076442a883b1c9a1c2441a835b068606120ecc08f005602447a7816d02ea3d0c81183130e11071e34980db011e02443f8882d1c9a1fe41ad88030686376a0d0c01b005605040478091106606841fd81c7100e148c40541c7811e00ac048815f113241947a1831302a622120dec3fb126104560498f2f204204548034185811e36f4812900b022b05a43f840ed81b61a4c075409b87f6068204cc05f012a023c0428093012248bc88b8f9f248e427c92291e303f203a401d811707f60db449b401181ba3fc4290856e8003004408a809b0002541c06e80950122026434c869b0d2615d42a58043039e0614a839047012202542a581cf01a2037406984e701b60d6431a808f012606f40ab80ed0b860a5494e92771f5e4a6c31f80ef109247aa076c095011e0214049809124fe44bc7dc92a125564ab414581c701da019424283f30c8a116c50f41bd812202542a595071d9e17a40ec82090c2e06f2104c8ff048a27c20e7c1cf1be10766a83886301a2073e1cc9218837b023c04881cf037a3e041399138839f239c1228996837b036c1ac81bd11be23d447f88e90aae1bf20dec31b1c0d034643b887910fe21bc435929f15f102660008011208e0454a8380dd01b627b44f0887b037a073c47d82450132034434a863a839f010c04d41bd80020044823887b2a0e27b404d804311f609140de808f012608bc4c340d191f6249c06d80930d2a27ec1ac861b067a4a5a04cc11513c20004a8389ed01ba036c049863513e6184c95085c72465004608a809b0002541c049809103b21fac4f689e1124e082431e82c310f616e432f833111f6091404c8011045a08c40e7401181ba036c0478085012602441248e7d1c5a3b4c2e184851db6034431d8ed700220fcc077845b06760ce450f4099812a024c76a822d0131082606d80d3011e024c35441d981b6034c04780930d321aa20e7d22d0b8e4a0208ac09b1fc6000204dc0011202026c000950701b6023c049802d045207647df82090346091c0e78249049609d442c885d022a2182125ceb10b8e3aa2124ced30b8e) (q (ReplayFast.packedGroup 6 0x1a325bec2b718b52c4624b84e8961312742264ad782d638fa154c2a906b12af655f8abc95870efc9944abf95862b5c1a38abe960b0f9c03b4b03825607ea561c33d066e2b0a572c1db287d2b4681789b721252ae655c918d0c82475a55cc6450c7e465254bd2f1255e190c97c4a8b976e2ae40ed8b6a9417181433149a39346328c57281d5152d136e54c8a5f03b6282a21cc43909b529fe32f865b0cc22fdc14f880f0bbd29761a394b48d0b0d1c34245118a22405a528c4bb096e341a121c3f3048527a601889e88d63043c35846cb88fe1b2a395c10f0e551a46348923680eb03a403a477589221dd2524c49d2311222e0d8888a948f108c17d4a3d8356225251dc0872985287e08194f494130b6495149f7893615ca4f8c6670bbd27a600e940882cf059ca274841814e210237ec36f0df9279666a8ce10ab23372156d3f7055a11d24f0c0ff049d1c6620c82fa88df015c1b8846f075d0a262488288838705ac0e1456f8e3215bc1fc83f107d63c4238cc71913c210141fe8f1c93c34da42058f0c8e331c649b549db8cae197c43b49d7827604d40fd49bf86de51624d1c9a303ae078456849a3941229724cbcbd517461a4c5eb869917a6265c5dd8559137e2f144eb90ef13462df425d8b950746138470a49d797ae265c5dd8559137e2f4c5e680730c2e38722eac3a3280216dc32e85a90a0a175472b42ed8e620bb24dcc559137127362ac9209076a485a4e2c55724690d963218364938310bc378842c8ef3148c3bc49bf937e40c45e949bf937e2e8c5ea899717ae15d45be8997177612ec251849f092a4e3c5e689df178926fe4cb8571137e2e5438f839d178926fe5ca852317a926e60ed8010936b089c10349b1867a53244d6d21d0d09269e88993d50a05268e6748b949337128c31b49978d362f52275c68309d6192a38cc7192711264e15293c30655263e4c78dab0c3636c24c7c6150c2e36a24c0cdaf1b6a184c6d941a183423baa4b6d1a7218e05a477d46b1892e1ac24b3c61b0b99256631581d292ab19b4a24494d8b5616bc1364949888651cc27a814300b2015487849378c1a181c498c2a30c711f163e286468ab7156c6648a7f0a36347a19dc4ff11d9025e04b833b1ead24ae54592f28217042c0fa4923aa2e1b0a48fc263040d246e0c69142854b0a94114431186223e52241c17f03aa0cdca188483063d245e0a98dcc8e5b1cb417649158c2a43ca488c33d296917461a7860c85bb08942eb85d104020b72466c3ff1199079609d84ff03c924360b4816b1c7523e63ed8735063d23d603693d091e33c4422d8f0e91df3d7c86c48ed80b234ec1d84097812e0cec84b82772155239e36183dc91bf007c018814291b7035c0f648cd88be330245ec031006a4efc35383b0916f04e409981fa87a7122c28783d28e0b0cdc1a38c8080f301e438283889167124422648a3890e26fa44cd525288a0caa44ac11b0325222e07f888580aa02e243fc2d10e1121e6188942890ef1b0c1f04875941e07c48d0486fa702198a435cbe517e916162ab85848a6f23bc29b48638c1a0a0c24e915e90c3302c6728cdb14ce33821dfcce7077e368a42ec03504ca09ac151807a90b3157c2dd485584b60a0a425c37f08a5212609c86de9077437485185be8c4718943114835874a1412419c2c1046d20be019802102811e362a9878c8e831d047e18f9904e23eda410d0bf20920594779480b8aa635a2402c8051ae63602403cd4d0ab235ba402cd73100735ac2a98d928fff35c43c38d7e8fd70b4c97047d9a8ea1f6480481731cc91f660b681671c8d1e46090852f0cd20c1a38cc56f08023c7a29dc4330e3214ea230c43308c2405a3c7c10f27cd0ef673183bc8f130b4409982e48ef7184c2f486468eef0e1ca5e431d848a0c723b6c503083a14123b5c25b0c191da687883910ecf00dc2d982630ec11d9609f86de8ec3110c306475f827e0b923adc47308ee1d5608180b6879b046ca40433386660f341a1834714910836028820c8e831d0493e827523f51d0613b827323e11cae14e87768e5311b439480211ea11c9e0398639093a1832009c0f100251c4e2378c248dbf0b34172428988d6139207dc28908fe0fcc2e380fb0ef6521ca5286de8dfb0de428246d1821e1b42379c603101d17fe2ff86e58a921152371c32d04d9174e2e985db0cc517462e894708da30a74a5846cd8042020a365c3e90e811ac632884e88bdb0f9c2f646a997ee09b2332c5ab0c06177a20bc417204d18ee25083e48c6b042c771428b80ce041c07241c183820a2c3b144c58d3214ba07dc0fb0c8a131223ec2a3093a180c31d869508f9189e23592a68b6b1c9ca91458d815206ea2b7c56f1e260fd49bb456f87d20fbc79845658afe45f22a7cbfd18ea0cdc61f44db987232bc19b8c70887310e45fd834718a110e61a1833d17d510d65fe8343067a2fb21e8c3d1160a2c441a38b1e87a32c0c5878337162d0f361998a5114c50cce1998a46877b468474a816d210d0db65f78c7a86bb2fe41a38c4e868b05b40b9817520090cee19d827504e23d6219dcf5504e6426219ccf891dd9052602a8148866728ec51e431b8b563b02186c33d06862fa2185c57301a2039217dc10928ed0ade1a18be0852b3074632833719210a366348c21066e3262125c1d5199d0926083824780a6) (ReplayFast.packedGroup 6 0x1c2ea4c95800e40a20f2c00703c9324e003925090b3001c42c48bd800e22f20fdc00703f522de00388b690df001c4374bd3800e51ba368c0070da12b1600394d08537001c14d49f9800e542a4f5c00724d5157e003855e8617001c18549dd800e45524e7c0071589272e00394aa938f001c98e499d800e51b241dc0071075263e00392d492ff001c9cf4977800e4fb24b2c0071f81258e003906292a7001c9c0493f800e497a49ec0072511132600384c89277001c9674925800e4c22353c0070d4d23c60038e268423001c10848d3800e428a464c00712c522fe00395088e03001c38042bd800e0af225fc007097d22e6003952a81cb001c0724037800e00da450c0072791227e0908306802f005c2a54767800e02d430f892f0f8651b40dc45e78b56179a36bd37f26ea14d48a84623872217461d2876689af001c367844309ae1f5c26c8c950c46098430540a7800e2c8c0c786cf08860c9c2e8860b0dae13640538474912f096c87c876a8ed3001c3b483a521e1224e05f907d00aa1412447d07d191520963308d2e903351543fbc1010591078e0f183271645078e22187610c1616ac0f147e58d9e165432e87e48fdb128c2ba47e588861d84a71854a8f27001c27a94a7006d1d9e00383af1646063c3b346b78cc60d3e003834e8d230bc444786488ca34fdc0e94589931e2f4a2b4c257016a15a41b9837d08ed15a600392d5006e0c9ca314525800e162435b825709e90526003808f029200dc9e48461872214021e0c88b036205040a2811f286900e628780388683001c09c9398867f001c10a825b0da2182a18dc03104ae50da0f4c8f11c6501a603482e281bf037c17240e1827a03820eec13d00d212aa0a8d171240615fc90040d58ab24c9a036c06905c901ae1f791c080d3198428140679d2642140b6918e8053061c7cb816d012d0056299844c800f019c00a80070fee249406a806d00d601a40ee8029104a054428f8c93113e07d44bf830f03c24844469402980ce001c01487f683bb00a44ee415180ce001c0a8889f0a4a25920a8c0070fee15e40f483150a55019e03387f681c312ac06fc6610a0900563fb801500cf378418a87e4802b001c3fb801500530c5444940159202272a003c06d00d201ac014831b000e037c33585e30cba225c34985e101e6005449280d500ce24f441287ed12fe27ac215842d0706189c070815108c20f043488793278e234c0a9909d219e43b4871908f03ee0d0419f848503ba500a230c693104a0354034806721f61a5c79b81f5292105463498825124a035434b9497113d0386253806d00d2146444f84d112a603842a3899d08c210cc284850b21bd03862a8856908c2267206fc06b00da178400a892501c2037c06a806900ce0ee4670866f06b624f441289f911a625fc216834302a6433c7338bcd02ea43441e0908880530c6c4ee831b0fee0c5445040078d32001c6808de0800f378418d80e100da01ac0338029085a134c4ee81510bc2113c328882501aa07d444f831b002a24940f080070a3225fa003c06d00ce1e4c75091c32396463c2428006863722fc34c88bf0d260c6c2e0892501c2037c31c8819139e271c45c88c906b60d0c3a290d502d605a44bb48bf93960c6e0368067063610ac1ce8965063622fc03380d500da10b4215839901c21a6c27348bf863601b4033842b073a1a644b2431b802a249406f8de10d2622e449f88bf06b60d0c49d893f0b82038406f806d00d618f418d86391a0f4d9492785c7269125de035806712ee3b1a62dcc5b21a10546036806b02a1340603680671a01324e28f81e88feb1fd48604939859a324a49ac13d0a0a1984171431b80da01ac30886170c2a24d418d893892771a6449d4ce181c2037c036806b0cce0312492c9250fed33761ce85be99b7184c3234cd9873a322a492c925062a1a6c0f44cd592b619743674cd3a72a332628790fe9983316c8674caf84c60cc2651c059282d326612d86e9065e197c169871508f5317627693ca8487090c79a948f271931664c093648777181c30682a329cd090e1dd82431e45315e62e8c570972316262ec4b50976317264ac4cb09b20c2a648d3f70da5207e1ce881e991b4d949a885f32529004e996931109164c448d29323218a004c77c4c6b9b0609146354c818c7e19149724c21853e09f25d5d34b18422eaa63dd1df0b024eda10bc3ed042d31d69be939307d24eca638c087011a3de22a0c5410936512a0cfd1a31f9a067c8a04bff82fe2ffa634c70f06b117d630a85f498cb4f242824c5b98b6143c285934298b74d14286935a98a30f5c82f4c4f8cc613d627a84f3006d2c0e32e8b0291df3d7c4778f6308be43aa61fc61302ad30e63b5849d08f5309634b852e958f16cc12c8608957f05b48ee46cb82da45e208ac1151dd5085612d828080731b2c10a80388963024c2584abd957a2afc5634c21978215745cf4bfda0de36225fdc5570aa6336a5fcc1a509852fd65fa91d50af64cfa5fac57d267d2fb62a4865d0c112fae9da864125b92fa6295842497c3043c274498f99c614645384981931e26025ebc08b010e3eba5eac66109551d163a287ee97a72a1c66c851d1ab12f36284850b21912f1632d865f0bbd012e23a804b08e52eee06c81ec97470964103472d8e5a0d8a5baca2b172214745ba4b95a842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ca6630824516512b6e56d8a811a62075c6f24cf99562364c0eb8af692df25bc67c4d91950e35640eb8ade985b2a6c0a98c2c901712d468b47ff9aae36442ae87fe8f0f1e1c40587fe9fc7429c9904fc7821a139a7e2d3132486171c9984ef59dea0fbc9864fc381b20f8a7e0d40514993d3e75e8f4e95274c8c779840725fd1c6e38d84ff152533d638d893f927e0b9a1a6c34d19e93e663a191ed052e1aa26ddc4d11b753b4e0388ed29f133efc15e94ef01c93de632f82d1059e16f41c983a7006d3db606b86e29d2724047494a939f7e2a4c172927b0752254a72cc2c31cb13d8641a82e29ebf13b4a0582909eb326cc17b884e9eab075455b4f51827604d42af4ed1925e259482b4c9399263b12763c4bb19b53a867508bc09d573efc7634c9f853208a2649ceb70f133efc3c4883a8fa33fa43e84ae79142095c8e74ad384fa0a149e194b883bf1bac0758eab03bd2ade56981e115cd2a4e85e8ab70b7a197c3af4a059f7e500486e85bf0752324a3eaca0515261f5464f4ead87c20de42804e7f8ef2543241ac661106914967b28524838300b40e045ff8cba17fa3e7c7cf01c132260f78ed098e313f475649e9806627a2570c5a71cfd2b360448c70941313bc64441e589f60792431c8630c11277606989dc80f300fc03c429b811e0a6a45ec02d1411070600f88bc81ef03dc0e047699fe21da22ffc37f0bfd175607585d4956f3efc42c49f9a5b627e24e7d507139d271e96d89c6940b2b3450281e115c11f463e88ab69e9f4c1498883e9264524fe02c8a208f9f07bc49f40ad815a1f3a7a5c021016601647204f478b3211e27a2c1d520fd3d0e9a38f0907de4cf2738c2851ce20a0a79fd1ed0e8639c615d826c889f39bc227814b1ce13cbe40785e09cdb19ac7364099813240fa736c1fb1cd931a606d8c689e5701641734f258cc2322441a4f239c720b9a41ac2cf1c7220d44a94c818cde3202184c22506113c7e21d936c9c6b196481f4099873e0e3471c88a1013132061128e3497d732045f54f0d843e3c3278ec4ab1d9e038278dc1fb1cd13c3612b82069e0350d427783ca9b3718546cd4aa58cb219749b64a598002196464d88a094872a94521834314b13bc624b86369dd74bc497690b725d63f1401c92f49db70e5c23c4ed9828200dc1c680069daf062401b4d41815e3502610c2c318423f7a75bc90113c63a4a610d3c31d6d153e6108236886b10d42a7497f800225fa48cd43b12fd201e403855712313b5632f82cf05a23aba57fc18f15fd3b4e0a582e29da304f449a82e31d9f0e7c1c689529a7f17847708d3e9d9b0b84173813912a534fe2a386591a7d3b26122917e99c30b3c6704ec792fe16e432f943a9d8b3f7c16193c32a293b0e0c4898f03720cc40da80a90b3a458c4644e93858616fc14286951d253b0629792669d7f1a54012479d872a0b3c71c409b81361e7478683ff1e393af69d58ef307f64c2a6bdd06d1af53aee11182349ccb07ec2ef45b78b460004a0085b724ba089c7324eb981b20b2275bcf61046d3ace3208ba49ccb0e547324eb189ea151a757c8d30b753ab608f94609d57169c2d48e389d53035c07184e69ccb168c1d48e6496231f4c5884c939c72324a749ca1f1d253a865ae833d16d13a4e127810123dd3a3e50381d503b62a52745ca1f0ca93a1e00085bf0b723a161d4855e9d033bd4825816f23411f261d187c924cd39fe1c985b68d4f16fc1c986a69cfb154c6c644d989b2132c0724e7b992a08da025d3f5009539ce1c689629adb2ff46b64e718522126c737c4ed28e539b645086629cd313b43314e65914227aa730c39f085e014428344df899e137c0724e5fa23210a272cc25704f90d461a880e491e338fc4784e578cba16b42818e39827e38e2729c36f24b5392e32e89d70a05391685f81691de5227e169889f065938fe93185029c7b0cd471dc9ad06c538e609b80369c6b0c3c184c30902be0464a14435386a647da719c6b7098120ce04088329c63046c0a14cd788821d6a089c163022531260c682cd0e6523e61a3941902fe23e2605c44b0c0d22be4f285570aba335a397c0b5036d1ab60a983470d5a508a382c153115d1ab639786ad0e6a1544382831e97e3054c2ae86ac8e0b05f414841c9855e0722317c62d0c5e039215bc2b70e0a2fc20acc03f02b11c1615b870518912df631691610932074a15bcb7d066e0adc6054e2fa19e3c140b491ae9c5b2fdc135448182421202715c09f1b7d38a657180068f1b10cc3c647838f0614f2713c09702da061a53dc17f14f5389645085029c4707541784e1d8d26339a6c0c1d51b01384641a80368187035c0614ded85760b04072421381ea084a6f0d3111f9e4cb499190c500724c126e6c7110a0613c46d54881910237348ba816d210137364408e8e9b7b0d3c30744599b7a373422d84591f8d373697e845f1f9107a60f48e3908b2117c71b4dbd9f964c5422e92fe9b5750dc0dc4d7f8e22140c28384f109de50dc6bf4da9959e0eba6c4ce5d231d360e19b81e11b034744a114d7f99460eba6b9c93d061135c687384c29adf08e46a68234849308e412482349a9b041c0414d1f82424b320a3c13d028d3406a8b88e699c3237c1724c65820202f2003c00718c912c600384b0989f001c62744f5800e13d2581c0071605275e00389d68bab) (ReplayFast.packedGroup 6 0x19ec43a45d98bb2014451045d98bb21a6443ac01906ae4bcc5f788748bb30d5c0f893d5077a0ccc2ec93eb00e6156c8d7935f141e268c30a84da8bb3006470044c58a52067e9fd82e7033e131434c8357032e07c409b813f0bb252bc05b80d70e1209a41de8333144628345278a9b14c22aac12281db22fd17660cf84c50d32065c1708a690cc2196c78b81071c5a3b4c9fa82910bb129a609b81f105c227f434c8aa30e120ef2525c1091e2d1316262819e939b29a452589cc94d3317c6088d090906321a4e6cacb1fa1067e9fd819e87b7352c97a419f86ae065c0f882e705c242f409f86610cb60b3c7918e2d07b627f44e68a691e2e041c06b819f23164fac2c48f971a522c72534d3d5077927f6330879d0a012736199835714da14044b283911cde138453a857113f90f6e170819705ce13fc1ed8f170b7e2732500c1f107a22fbc67c49cd8fa627323cfc79f252527360388357020e042433093f5132a10e44e649fd95064d524e6ca970f0e4bd21edc2e709fe0b841678f230b7e0b9c9ea82b707b646ec11e494981ae08a215bc51506ae07c415b81a114d2294c51f8a6b14e6273450043db85ce0b8411e866127aa13fc32f843b1e9e0f6c1f188af81c63ae221dc4e1115e10ec5f043db89fe0d5c0f88f4f06ee0f6c73784770aea0a2c1998a8313f90a2e1ab84390341065e0cb82e105ce0b3464a94791846288449f8cf500420154141828504aa0b0429493d5199607c41de833306ae335c1f08f4f0ab60a2c4a484e099af4fac83280191e223c1264acf172316041c1424c23832e0b8416782e7027e340c6b78c232a2208f2611c2cf05760b04825822898030b344a9885d20252a3615b92f294f70e4466b4a77a74a181a52dc0330e12162429783bd14e2118453b49fd94ea4d520c9c1930e65179e7478a5a832f065c49f8c8b05ce288402893fb06ae07c49ea85290ab60ef419987d5235d0a2e2b88a8326b5065e17082e7032e1e74645419785c20b9c9fd82cf1c72406409f865f0cb619840cb83bb088e11049f085e7192a067c06b86251d7a18243528232833f08a46b7419785c20b9c08e93fb059e38e480c8197027e0d5c32f866120b2035c06c82650e1215cc80980bf033e2a0c4fe83331fb24a4c13a920c833f04fc05f93fb04ca38e480c81f1033e0ef414585d927d640c22ecc5891f2e29ea0cfd3fb04ca04fc270835703e238e480c857309fe067c114863907c635f483684310516176421c8a968bb31e1c80d8c011856308c5468c1e833f02fc27093fb03e235bc2ec93f720da08b4270835703e2067c21c92f70faa2af68c386452359067e1ab878725ea067c55e506d91963d3c1c2505985c20b9c9fd82cf1c7240641ab9059066615c454192f4a0b33af417082e727f60b3c71c901903e24f542b88d4b1195412e3179059178940662258e6ea027197c6cd89529ffb369c30a8d9e9f1b18bc2f04d4597d6351279acecf0a093cb62d8902927f218e26cdc4410c1935f62d8860e9af7184c6cd4995932a15223fac7f5183535b62b88805264d33e657b8cf91c56346a6b1cef9234a05a48624d4b9ada352c6bd4807900e35f42a98d629437201c6c6443b88760e0250cc2652061284e52a8371088e139c2124a1187ae41b24feca1113fa284c50d8a1911f2289278bc08300a20b9a08ac115216d3c4e04d82b509fe504a788d35308024ce2568c5351e591016568816f2025100e2028f13081e100c2048f108f2b47fc3ca8ffd203110167898f17080a0ff479a4f179e2e102c9bd4f6788e61c5c04d4f6183de403449a4f3983de04f47b041e783ba0eaa022c04504ee079ca99490d9ece24347c64f3181c609a41034f139e263cc41ff84011e713cc679884072765338e67b8cc30972338a805c653047926de4db8e748bcf18842f34a6f8b5e178410382a31de129965378a65097229aa2edc66109de38e417245d98b560e042e985db0bb20b34a73860e94ef15c453a8a83276129d653b8a99096e29d27f4d3f7209527669fb89d90da52cee0b290ba962b2a1c547855d156129ee5118b35161a2c5459d8b2f14f62aca561cac30b13402c2c4434d8a0203ac450424384860d32681c9531fd129de25a84bb14ed29463c38a510976340a836c22d01e541ae32c8380a0cf4fdc92d860ea0cb1ac45e981d28967322c4b284b2a0c74fdc7a750598c5e088c0e9844701c936f6272849717a603746de505389ca1f2c24b85e0a097276430750419a1a3512818c7270c111206a428480a05f0a8c132502ba0524f8c39385b127f140a6304860b012a0d3a812d49505cd408e8ed8f3902d243f2789d37d26ee1034789502180b20ec22ecc5d913b1407601a83dca0374bd486182eb247d2fee01980210285279651082e692df0b3436f914300b238c2457c49317c102e605c80d70d510e1645789e517f63392121c38512dd026e04d8242a0331e549114eed9446146c5974a939526406420683ff1dd9406677c84012609405e6af8d790aba369a75ec083027e0b9a3ffcebd0ffd405630a87c4a01b13fc7b0c3911ec1402e805851d0a2e2a1a805ca9b0a36356241ac83505c140261d184e097d72fac9de92e30c864eca803c50f26251ffe77c932307ea4c423c3c7870ffd401632f83809fd338e41714ef59a4a054c60d4c619dea4c0254fc5e9153d)) (q (ReplayFast.packedGroup 6 0xb8411a86610cbe1a941c080191d9a3e5c43d4a1780d2138c379886b0c9a10b2435c1dd003200943cf83ab0f2a292c10b46f389c600e4379886b009e02042ad841f1422116e03481dd0032116c11a86a51f2d284614e82c888b70d5c1e8934d26a63f5c22d8af88ab7156c212486b885a1cac11e46f380d2138c0ee801909c21e7c10b82b507563c5c1c387d28ab7125c3ee44e380d214bc644852a807300e403480951d9a00d4379849d050609f405482bb01c900e601c82e0851b21ac146403980d202547668371093a00e4271855b0c9a1f7627380810855156e03480951d9a0dc421244e380d20254766803906e224d424e855b0f3e085c27181090f291e7e1ab8a8c807300e424e85748d0f0db4343403980d202547668371126a00e43958529084608f201cc069012a3b341b889350066127488886110a5214ac34c8a4908520204027803900e6112c176c1f5201d00e603480951d9a0dc4214804f02c2196c49a835701e64db4508820f089600e450d82ed06662a0c3cf8a1685db0bb4693815318390bb61768153181a24cc60b8c1909723852176c86b18261a0c17687dc90d721ac1a38be51899286e1ab809707a22cac8588645219900e61ab874107a2434c9ab9347267a4d8401c8fda9187351c4618d42900f201c50d41f983f210348808f20842f085c89d8a5b26f60fc49b7421798ea085c9bb83f326d5296e1fe83eb2719288608782c89403112c1c049fd8686306a4f2cf0926ae0fd49a349e19e0e4d141fa935487ab0ddc1ea8936939b0ddc82f49a3aa0209f24a9c3d7126d24fe1df8c5891ff149c00c8571100a4d6a47ccc6f1b4632b46d38d751b310a5614a88e997e60cf41a18be291b737bc5948d3490ff16b4a088f1e90eb08f464f8238906b16c49fb8379077520b64c08daf1966262461e48118c1a40bc30347fd9a1a338a083cc8b12ca0eea034c0690d36041a07dd35d258249249a980fb26851e76039879c820f041c170865f127e0ade2dd8d368517075c0ea8ca680d307c4083806905ce0b849fd893f13ca197c1ab85bb00fe4f541458333056d026645080988fe315dc2d044b39536076c530410780d20b8408393fb0cb61aec1ab8d4f1d9e000425941978ae235644028c2d21a1041e17082cf0cbe4fec17380690a3e148c27f85bb020e1a7c1618fdf208e08d47b48e39053e110465f410780d2065c211900b047a043c0834197a7f60b9c034851f0a4613fc1ab8197295e11e4500843b83e20ade3ea8dde832f0b9c03484ff05c20b3c0cb80d301ae38e4214823907ae08a20cbc2e709fe01a428f93fb06ae0b84167813f016e041c23c8429047208f435282bf04520f5c8968f23089e0ada083c239047a0a64164406980d23c5c03e89e5032e01a48128f170212041c2d080d900fa034c21d456395460b8e28d8b2f1ace34141718ade88770b9c17093fb0cc227f44a98461087615da083c1070ac51f661f4933c8ebb0fcc1f693368e3738c43994107a7f6041a2ecc2ef11de11a455c8cad03aa2bba234cc4302a6359a177cd171a0a30445928d1b190e0abc177410780d23c5c8c58107050a0b840cb869d08d20b9a259c36d25ed11a60348f1701ae19840848d2b2316196ca7380d300fa254c16882cf1da6065c0b08521020e409427f8469096643bc3e987f888d3035ca7385211546036427f90db025a34ac29080d708d20ddca39875d06da4bc454b89cd15e911a627f8d2b0b1e10e46b28eea80d34fec03442e3896e11a20cfca2314f211a4506414398fe30241a18cfa80d3065c34d806901a607b41ab819f004637a40488143077a0ccc3fe87f11f0e20420a1c06906ae034c0f6819f003600ac0a184ff0b7e01a401780dd003600ac1ab80d303da067c0a183dd09fe02540478ce70e363d3c23b84e480d3065c34d882d05c61764034835710fe1f6443a482d80d233d40348bfb032e408434d8ce700d22fec2ec8835105917ce9a692910be64d7a43ac3331a724bca41ac3c90f2920b667385d90805158e2b181968bb3176434d81968ff30db43cec98125f117662968069832e01a417082e70cc20b3c09f8e390bb227f4280846111ea1a6c673879d177627841428df705691e762ec82e705c2269c1de89fd154501a62ec80690bb2065c09f882d0a021fe43ce83af08764a641ba8371106a236c132860d0d360d5c6738aa306da4bcc28d8cff25dd21669a98f0507ea4d0a41ac1970bb220b4280879d134e0ef434d8aa28f3b1e74170482d8cc20b8240bc3bf1e124d1c1fc935c8ff30e4441a45d98bb20b9a38dc69d032d176627f813f026e21640cb84ff0a42339c2cc8a92898b139407182651b79065e0f8819701a61c3c6348f17033e008c15bcde901ba07c42b982b70342232c79488e91b7223fa15bc7f9102e20b43fe87f111f220420cfcde9011e024493083331bb61fc20cbc2e10cb60b340cb88750a52065e0cf82e10cc20b3464a9479059e0b9c0cb81f1027e38e415b89fd08c210ec26293eb15a60aeca7f826d05051316330846109c2296a21dd0e71cdd0ade0cf82e705c20b3c71c82cd192a0d5c16884ff0e120adc21d8f4f06ee39bc2b884c515060ccc9aa933b08023c1a262c71b05c20b341688709051510ee1708661192a51e432f843b04790a2e0f8828a833f4fec0cf8197098a1764171865b10eb) (q (ReplayFast.packedGroup 6 0x45fc0b190ac8dc3361c6bc8cad186e331c6d346dd8e1e38e436f46bb859a42f435d46c380720c5434f46bb8e3e064a344c52f03b918667a186191dfa0fec9994619880e0fb477f4601a0664a522f5d1a9080e3a5a2d6c42110e9026609f809880d316cc0344527a8aa0b22109c6e104260eaa1edc07306ae0f6a271cbfb2041134e52487270436081a1f5c35708724cf49a383d51e860fac523935c807f036c06e803e871f0e3c11e42138762195c109404b899a012a246d355268a0fcc9b0445fa0a241541fa8e48888f11e4211cecb08ed0f6e1b6893e871f46ec164810f08f101a61a784e3012640a201cc0390d3a01a21c5c6c327f21e62158cf6509ea1522034d3fb00d1041e99491a502d64312034c0390d360ac4034807306ae1fe2034c2e100721a6c034922905a20ac432f814f1d9a0084167865b0cc20d5c1c58ed51916041c69c852d13b20dc43038937192a1e7c24b836d10b10e2e03492291a6d0dfe1688c01286e4f121b9c8751ade252478b42ed81c63ad481642b78bc21f4c508404f81ba036c31b804e85630b9c480806900721a6c132c13d1a6d00fe31b803e80734fec01c40bb81c60d6a01cc06900721fd2027c001012a024c1ab89ed06da323201fc09306ae27b443d88fb13f627cc1b6870a807300e4034803f009e02ec13282c31fbe0a7c11a4265809e09941c785be84cb01a41ab8039009e00fc05d803504d6099464488da84cb00fc34c836c81771a240108033006a01ec2d886072052112c05d82e10586095462882290469013e01f803900d2099402782e11fbe29fc762404f80d200fc34c802519ce00e4132836d004200bc1ab82b706de0dcc1768d37027a140c806804f05620b1e9b2934907f63c2a027c04f058d0bb682f82e0856f24d42df86991a6d09962d882650c0e0b844e68ec48563369c6cc861b1b3d09960108033006a01ec52590290896099406b80bb81760bb201fc03500720d5c034803f00f63cfc42e8ae105623ce415b42b1807200fc03d8069006a3cfc570885d06ae24d446d803f15c210e20d0d16317bd03be461895d130500fe01a803906ae01a401f81a106de0dec07782b10c0e0e2c3ce837f05c10e2e034893505290dfe32d887508361aea158c0ef007e0dec1b785bb00d224d401a837f08720ac41ab826b11b50dfe01f837b00d2068401c860681df00fc1bd836f0b7601a449a835707ae13841bf8ce70032149c077437f87ae0e2a077c36d20824d4a01fc03500d200fc077837f07b60b8432d887508421aea1edc033006a00bc4698c891a6d0dfe0198035007e00bc07788d306ea01a46448039132234da032c5c50b86491201fc35700d200fc01c80ef06ea0dfc1ed87cf27520db44c0806487b701a437980ee86ff264434f40ef81de0b84330900480cb14c403240ef80d200fc01a835706fa03bc9d4837f05ce10e41ed8e71035e26521edc79b07b50dfe1ab80ef275200d401f826b00d20dc449a82b78872236a158cc9510e903be0348371126a0dfc15b406580324d7a01fc0390b62181c2d88039007e264422384d30102284c03480390b6200fc4c8844709a6112c2b883e706e2322c49a802100660d5c0cd8709084603bc81493c3046a09ec21c80651a964d549b1920d249618fc2f540ef8ae20d5c0cd804f052a01946a5934526aa4cec9b18fd90b8618fc22f8d1480cb15c49b2934726ae4cf47ed936121a60194246808701de0ac44038787039a1afc30c876289a700d443a444780d20dc449a84e119160d5c21c8ccb07ab0f543ae933307fe4d021ead3470fb24d5a01fc3711916111c034803f07aa1f74212445b8212139a1eac06906e224d429543bb9fb64d5c22f933c807f24d42708ce70a4e085a01cc0690fea01a401c836f126a00fc34c837b06de0ada01fc03900d2128401f83bb00e618dc14e8eba87770dec0d084a112a612841f1838b86de24d429493ea807f01a401c836f126a0de40d08357071601cc1b683d7007e23fa1c5c03906f60e2c1d9c3d707a90e2e01c80350dba00846b741a1812a0ddc766403980d200e40d083b30d32193423a8473011e3ce4766838b15c2339c8c5853105690ece03487f500d200e40d0869f076601cc33383bb27d63d841c58528877701cc90c84731d9a125c2d6936c87670ecc79587f5006a00cc1ba838b10223b443588742876748643e18ecd0b62084e42e8d9a834300e40d0869900d200e404a8ecd06e224d41b681a10426134c5f4421386ae14c400c802519ce4ce49a183e907da19349ab41a180d202547668441087e01cc34f866710fd00e622d8699007100fe3f685468073116c30093a900d2322401c835710d6426c3848f2b07660dd41b9802f006a0b8432d867b0842107443a8239047a170415383bb058218bc31b899b22c6151c14a81a115064d54783934f268a4d84906803f0425285e6368ca9066e30ba1ddc3bb0fa60b22435c2e10cc2197c1c087f5a5ae3b32300c45b275200e403486010de748a41d54601a5ae3b3401a8033004218049f5867b09c641aa314c0d701b218e2300c9350a51138e039834f0c02036c796445b88b60b84167869f05863f7c31494a088b7285c03484e30de60d5c01c886b1436107c02781dd08b608b40b080190fe9286e50b804f00d2138c379803910d610943958a1a949716c453b4a1b83ba) (ReplayFast.packedGroup 6 0x3cc7df828319ce096403884e300b242f427f85db1c7201a44b2836f0c0e24dc24b8f1280e30a0c12c8ce700be01c42cc809b0a5a42f409f8671071503ce07d80f309c6016485e84ff02864a641d7836f1e26037c08784c4828729ec03495190a4e043c15a40fb94e2050c67b8c7f19f633b456c81d50e8903ce02f807101e6166478940f39f861c5c50882c901c60a5c6be83de80e31e5420184932995017e7a384770e2e1e5201fc6c300720c5401f918b046208bc02f807101e606ec17281eb0cb6197c041802124b903ce02882fb027a020c3e98d390a5a3512038d18b04ca06ec172903903d618bc5e2405f80720c54361803f046208bc02f80f30dbe0db41ab918b05ca2f143e9807103da376c57740f380720c54361803f046208bc02f918b00a20b7c04180d701b234ac3e982850bc221fc195901d04cd017e8c5828500be1b7c172865b01e616ac41a925c80bf462c028949505be0bec04180d31a56017c0a580fb042613fc27e85a115f639bc59190e681f7339c69580d901f607a427d880706da0f520f4c71f0fe103ee2968bfb07ba085a02fd3d5025a16ac2bc891f0e6605f47188895023638e462e87690896017c1c1880709fe339c0cf856301f5017e71c85ab0702173c0cf805e812f0bbc53c405f95460bbc2ec83ba807f00e418a803f012e07a412590390dbe0b941ab8ce70cc2196c32f82cf05a207e47cc836d075629fc02f88f512ca417c9b6849709460c7a02fc021015e017c92e41f983d200fc12582e505a20b3c32d8039062a1b7c67386c32072025c5be8261075635fc2ce85990b1e1c2412881bb090207e40578793202d09866f6874283d31b0c01f8039062a092c42c81dd03d20edc1ab836d04c10c7e261848c83d300e418a83b7007e2164361824b2072025c17290bd0cb60b3c0f4837f283605f422f88f50f26417c2a8861115460db4637831f0e6e1cf439887e30d0e35aca118c4689030d5c4f284050665117e2d590390042015c92e81bb04461a9425f906722c10ede12586de85c704f442c424b80720c54132803e83d30b44167865f20722044221837e82cb16ac10f8ba281bf043c7a693ff0591025e01c8315007e038469b403f812e00fc0f48a1f01be0a0c0b286df14fe0b920b2c039007e07a450f80df0506025c16f8165298a0a7c5378e7082cb21640f484ff027e00e416f80df217a00fc04b831504961c3c0fd94c51e1a176c3ae832b04a63bc40cf87d9058d037e01f809710b21b0c06f82e303d200fc42c8097298a00e418a8a1f0c4e092c27f93d50c1e087c1158223033a3bc40b2835706da367c2f98aa282cb00e416f8165065507a601f80970d86216406f90ca833f32b461b83431b4d037e32c865d09de0f2455284970bb900fe01c8315012e092c42c803f01be067c36f82e50cb6197c53f81e901e608ac13e41e986de4974115854e833f42f416f813f09fe13f415a836f075e3efc0fd8e390ba60ab4a5f823681bf216406f8039012e0c54201809b0a2a0edc9fb819f1cde11cc6cf90171af2357c2888d10807f21640f480390d860c5404b824b007e1b7c1ab836d00da09862ce90bd05ca1c2453f86f31545093607180bb20c100fe01c831505be04fc09b84ff09fa0ad41b7824d007e07ec71c85d31e620f72126c36f0e1e1b742e981fb07ba081c12e8eb9046d07a642c80df10b21b0c01c8315012e092c04d93f7049a0d5c1b6840305be4f5427d85d3046e46ec239859d03d1093601c8315012e092c0cfc19f0dbd092e5388cf715b231fc67d8c0919e61854125419f90b2025c36186bb09f604dc166809b27ee173c2e984730326163c69f409790b21b0c01c87f5012e287c0cf820b05060a142cc825504b208ac087806d0bb6414a0cfc7f5012e1b0c42c8039033e0934130866105c7166428142618fea025c42c8039033e0b94126c5ab05be04fc09b84fd100e175c331419f8dbe00e442c82cd09021c3c18a8ce70fea025c50f84a7070604b409b84ff02ca0cb4195817d04c2098c2ed819f03260b8c6b88551049a22e43ce876282cb1c3c695875d1e9a176c10f8236812f1fd42d586c310b200e418a809708f642f41ab8ce706da1fe403682e509f2163c32d872b0bba178c4f0822b202e09f4524950e812f1fd42d5885900720c54673886b06ae0db43fc88c30cb60b4439587090bc6279422f822b0d4a00045518b3f1e4a41f404b8165030d230e42c87f500720c5467387f905c921fe59f836d06ae368c65682af1be51fe616f87f890d7216416687f50ff21b7a246d01709191fe627f84fd100e0ad23fac6c310b200e418a8ce701be0b7c3fa85990ff1217610f891e88f71c3c2d5805d08f60b0431745eb956229149108a6083d32a8c17783bb11de07a40b485ea90b300e418a8d368e570dbc5be83dc8baf175c307c72b046d175e2d5821f0d4a175c4b2860e8e571cac2f04807a7ee173c0e947f98f2a1404249865911cd1fd62d58403013613ec9fb85cf0c0d1f7629684028fb33ff46d1446988d22ab22f9c26b0be6389c776479f956228345278a61151e2c540bf92568f3b243446282771b111d8e5598b0d163a2d240ea80108bb7176c2308e388ebb34ac05d84e4896712cc50647278a061964662470b86da4b440cb4405880a26dc72a437f86fe015c6d546f39b3e31bc59f8245206e)))) (q (q (ReplayFast.packedGroup 6 0x1e843a887c70b9a172c1b1877b05d60fc40bb406d807e01b466e806d039200fc02786df059a037c01c831503ce0e840bc406d809e00fc36f82cd01be00e418a81c9130205e402c81e7072a0e8c36e81f703d207b41a18c09158217a403641ed8d0606443f185e90ea207b20f4c82d243a07a20fbc257013107b65388c091e8a2b620f4caa9187a3d1457841e79c620cb41988335047e34f43f787db0fc61ed43a8939b18822aac7a28af283231fbc3e287df0d5e192459084b7164905e62df803e809f00e401f8315009e1f3c647404f81be00e418a8cb7039232f401f86df059a013c63f817919ba33844c9819082f3185436f82cd0e1e026441d823f02364954633832c809f037c01c8315196e07246598cbd18061854530803f0dbe04b416685e9009e0cd4195823f24aa1edc3da86e70f421f1c4dd896719b60fd41f882eb02f10726480803e82cb108420982b7046d037e1c3803e809f1f1425b8c8703be323a01fc039062a013c01f80731302037c1ab836d1c0d037e01c83151b4600e418a8da700720c5401f80df013208fc6568d9f186e4ebca20925481330b3483b82bb04f901b604c8a4500da2c3204cc343131a1d143ef81d50d5e1924511406d83aa1a4201fc04f007e00e418a816506ae21641b680991f7e3c7421d8fbf217a01b204ccda31b4e23e46378b3f195a07243f1406d8a3e01b416f813f01320d3c563825909a618320dac5510c2233520b2c2cd02ca12ac42c4197859a096c02e82bb20ed05960278859016e017c36f40b78dbe13b43b282cd0e1e00e418a8137016d025e10d907680bf0b3409b8192809f00fc01c831500be065c0b2804f012d059601c8315032e0db40b28d6b15622bdc65e8d81188d059601c831510b2065c6378aa3186e357c356836d02ca2a8a0cfc29f1e5d065e0cb82cd033e00e436f870f007e0c5442c80990d3d067e2d78f0c832f017c01c831501bf1f640cf8da3167e30dc6d38cad17ce2622022c2cd0dbe130469680f3008a020406f85e105da3bc44cd85a081bf1c3c36f88b707ae0f6445e8340808b0b3436f8d2d046e037c022842d0b4224e41ec85768323237c8a18e3100fe08dc96380450655056626181928287050c0ba816b1ccd050e74b816d211103ce111819d20ed025e78e8d3680bf017c01f820b05ca198479a885880e3043c293405f85c600e401f831510b2056401c8315007e0b7c02f885900e208bc2d580970e32107c2f085e31c6a156a04bc03f00720b7c02f822f10b20c5403880f30462057414285ab0102025c1b68143082a178431681911fe239bc0978a49040d06461b69153032218320a1c71f06ae16ac9ea8143041602641038191847e1e7c6d381659af230dc5f88d5e828707c40cb85712361025e1ab815d012e10541b6935d00023e3204bc71f084a4f8404b40f38e1e03cc09780990dba0f5c2ad85e080e30e5c0a1847308f2082c2208165295d017e01c82df0b5600fc18a807100be216409b813f028606d40c8838d09fa104433185d7041605960b28e38836b00e418a803f02b221620c8c42b07ae0f640c884dd041638e40b285ab043e081c12f8b72812f0d5c1b6809726724d3422e8fd683231a84273823701a6087c71c405f80e20d5c01c82df0b5600fc18a8859026e04fc9ea805f071a0e5c27f84fd2232174c2e7823704820aac01b820704be2b1c16493e50322079c0da84370aa20db42f58dcf02da36da0f3c2ab06ae06d421b855106da38bc2f541b586ae4fd44ca870a82b3147c34f407180720b7c01f870f00e203cc09788588287134434f412f871a38e2079c5ab10b901c601f86c300720b7c23d870f062a017c06f8237043e026469b405f807e1b0c01c8315085e147c69b40459a563d3201fc039062a00fc02283db0dbe00fc01c8315008a0f6c166805f130201cc0cd83bf0d8615e409c8d2d27aa48ac8f0910302b23d048c58231010640049748d2b025e24fa022c6c300be066c01c8315007e0efc038918b046208bc13281bb0dbe07ac1ab808300a6038414a920f258a49347ed81f7008901c6361805f00720c5401f807101e6050a0a5c6710e7d03ce67383bf0dbe0b9432f814b01e606d42cc859f0c3e079a0dac35713ca0ad4199859d080a1efc0da414b86ae0efc1b68d2113ca205c973859b0375050e02f80e100720c5401f8ce70fba409c296879480e3017c01c8315007e04f409c813319ce01c481081c107560dd4220807b0c1a24dc31493c3092e08dc7688a1080e3017c0998139027a00e418a803f0d8601a43ee859900e21e5202fc039062a00fc1df805f00e6260470f40fb89fe138a02fc039062a00fc1df805f0dbe0d5c1b68e0481e71c5ca3f860680e31c5c249893680bf00e418a803f05be017c02882fb0106034c06c80fb00e2138c27e90bd016f0d3c76f4071877e0f8c10b8071217a0d3c338948280e31c6c1f5405f80720b7c18a803f0d8601c411593c300be015413e80fb016e02fc3aa86291ece11bc305405fa7860efc140874101f6017c2718059217a13fc69082b501e64a643ae899307a2205a079c46b00d2183202fd3c300be03cc789875d06560f4430c40f3a786276c7f4407180720b7c18a803f077e08dc038808f2376015413d82bb29fe41dc8188ce70b6216cc71c84e319d60faa038c039062a00fc11b82df0d86) (q (ReplayFast.packedGroup 6 0x64e1e18a70807300e405ed0b5007d00e685a81930046077c4f180390a5a34e46fd4039807234dc34a8039061e008c05e81a30aaa079e9ea81f88347147c05b40bd80720efc34b81ee8073008c4f181df1a7214b434b81f115b5008e01193fb004602f401c41399aaa2702097c0d3010502f634990b50d2e02dc05e802325ae0b8476a80bd00460b9c09c812f05c102f605e802327f505de6928d3d07863342099c69b0a5102f605e8023007342d401c412d843a088450c40df826600da05ed0b50d261a5c0bb80bd01be04b434b84ed089e00d409b813f1cde2594280852f19ba065e9ea81e6825b42d434b812d0d2605de05b802319e904b606f86970d2602dc0968197027e04dc0fb40bd8d2602f41c3869705960b4438481e6825f0b3c1b940df80460b9a05ec02305c101b660d8d2518c6360c6984023862a008c036813d1a6e023c01192d700da0b7c48c406d862a008c04782e50cbe01b42dc8d3680db0c5406f868880470c3c01f8315017a07b40d193d503d2023c0bb806d0426081c69b82df0ebe07c401181ed061e00fc4d193c304ae20cc71c812f110a0a1411882231dc2111498c4223898615b46f642138b7228142df865d00b238c43bb406d817a0c540bb808f061e068c9ea81e7140a01b4a0985be83d30c3c0d193d5017a07b418a8177011e084c0f381e9029607c450280190a563792109caad14f22aa45438a8f15362aac2a98c3e840f0efc2978589040e11a487e4177861e068c05e803f062a0e1c0bb8192840f3874270852f0b1234349d941ed861e30820d1c3150dbe0c3c172865f0b7200fc0c9c697016d02f6187803f0d2a068c1878315017a2a0418a808f003214ac0f88193029637920d1c30f062a00fc0f693d5034607e634b81e6834707b409f813703461c3c0fbc55f0b71068e18a81f703da04dc18780bd007e3a1c0d1869703e2064c0a58de683ef0c3c0f693d5062a0e1c04781e6832707c40c941ed861e00fc34b81ed062a0c3c0b081e683df07c43ea8de6817b3194a5780bd017e08dc06b801f045107b6a5b82e483d332dc6438c970132329c3c68c9c8347293c5568a23148a29840d18aaa8327064c58e41e783e2357c3ea8aa3122e30da0e4c3951915065e428882711f623544938483133d064e56a8c87013238aa0c8c6090c1616c4226417984560a120bbd50300aa21520b2ca7514c9056609b9428826713d450040f3a052024c1a78c0b006d037e0f78f1c811f0c3c022c697007f023c06f803f070e2404022806d1d89023e01c8315008a00fc06f838706da16e432f90dd06ae09ac047869d01e5023e48c943b12fe023c300887a81e700e418a80df21ba01141c3826b06da0d5c0f880f30266377c0a5c1e103aa2ba2099c1f1163a32dc62a80991d9103ce5278a231562298454d80f3048a2aaa06fc03f0d3a037a079ca0d148a1f9c57240e1942e0c341ae40df80720c5402280b79b0e32b45518c3718de360c6af4097872e038202fc28b013207845744045807e011404b81971926025c01f82c3050a1b7c166805f035e1cca04bc2cd0e1e025c48c8097007200fc18a8c490d3a216409e92cd02fa1b8204bc045012e037c1c380b681bf0b3444c824d093a128c018815919c102de01f869d00720c5405b86df24e607c43ea8d11167e38ac57740b7807e025c31282cd20ee180c02293c30c9e193411b94af08e9025e04b805f0b7e0e1c66e8ce112dd017e01f804500720c5402f869d1b3e1f546cc8c371b4e32b430d8cce80bf00e418a86df1a6e011405b805e812f0114166870f007e00e40798097070e4374099409780720c5406f803f01e60114166870f0266338404b8237057e41dc1028031032619c47344097a786025a099c993049a39ea06fc039007e03cc34e80de81e718cc17d86de81bf00e418a8045059a1c3c36f80df217a04fc814834f04c6181c71c86711fcd037e36f8039062a01142718bfb0a620f843ca8cd0817322548a1409994c20a2c56a406b9e324294200806a808b00e41668315120201142558d36808b00fc480869d00720c543ea8d87186e369c6568d5f0ab2004201fc039062a00fc06f80451b6232e46218db5013231dc480898113121f6c3f187350ea20c747f28b468133072436f82cd00720c5406f8045197236d46218aad1b6201cc4c089890fb61ed405c93f1013102e64c487e30ea21f6c3da83431b622d1c2fb8ccf047e0d840ea833104e209cc57a81af1f3501b64f187890b7e16e486e83a10cba195c73880b91345013e90f87ee808b00e418a80df008a0db41ab81c900e62604703404581be00e418a803f009e01b43e7814b13c61e2402289811a920b3469e89fd0d061f6c3f187b50ea24b245a28b252736204c11f84330662063459a4045807e212438786df0266157c2dd8789059a037c02280f302c9052e01f806d0f9e00e418a8d4900720c5403681c9007e1c3c36f82cd0b7e05dc0fb814b068105de01c8315007e037c027806d0f9e07242df898100e605dc4fe88490e1e1b7c09987cf059a0c5435381c1075a06444c9891b12ca0dbc2f4901f19e6330c2198cde82ef30f44168b4306862f9a036c03f00da05dc66e8039062a35220bbc04f00720c5406f806d15622bdc0ea8db3188e1b7c09681c919f626046d785e90d222d2404c823f0bee1edc3de87b50dce) (ReplayFast.packedGroup 6 0x2334990407983e2014c571808312ca4fd42618576802708941c78e4d0a5219a42708221043a04b41db813b026a0cec27d823d006e2a4c9f2843705920d9c23780d902024fd41f181b7002601e412180df0fd61ada03ccefb240e25b403c9306825b0894270822103e204b441792730c6208f41f082c929be4fd400983018faa0bee7c29199119a467a096c1f1044a0e3c72685290cd2138410e82fb0e1a2a4c28285690a9e1974930812d0602227a17dc1f109c2348457187ff02be4984536405b844a1a4c1c74007844a0e3c726805b2316001c03e82fb067611e203ecac90375001e02d918b044a0e3c726800705f603ec23c400780b6462c112838f1c9a14a410e8583000e11e403e84228b0708941c78e4d0a5211840f8805b231619a410e805327b213e4041803708ea4fd416b84430aef1f542b6cd4b2345016e112838f1c9a14a4110805b076e0cec11e82c9021e50ca1c7c52f1585016e1108e4d00b603ec1c7405b88c207c47268669044a0f8422b8221043a08f41648101021e4fd402d87ff074a13e401b811105ae0b741c28ef7209a468c0b7904d1f9a12248d145698ae213840b28a832641158e24b863885af0b5ca0e455f963250b459b440586b21e4205bc405016d016e02d8006824b1964092455ba57648147e782771bc115566908a928a9f15c40398243070a4cba298c61d0a5b53341404527957247548f086432325147e83984fd207d07b612b81ec8a231e1c25b8a50828f02d43e18147036e1fac7f341df873a077a27ec65d2a0a2282273c39d207d0de625e8a5507c20de42a344e38f0226a211dca55204e3484239412d943204b4a2a823a89bb169481844d38b4a1baa21dc5e9087509d613a9276876b15642c183b513511346742817a898b2a7c53644ab83aa2b721c9c393074e24f2246c6171b41120ea2a902a80db19bc036442388461382240c135037511ee41786fc88df537c68f446983120d3c057885482ff05fc5d94461905e282222fcfe708a5007633782d5044a14bc14a801d114200dc1e0850288b706b4140444f8276328c28244459aee22921edc669024b19743308124860f04841ea40df8e1a04ec09a834f01bd0b7627683db0d9e2c8c32f93f502424f9c18382dd284d110614a8963074a04ec28343c185ae04641e0401d803a38fc330944886970b4c1a5443b88763b1a156d3f7055a11da21dc7a5111910de3148a10880b1ff46c7880b19ed0fae72c803687b71b3c4ad876127ea12c21eac4ed13290f06112903a80db01b481d41f985a607e21dfc92d132d0eee814860d093a2b121dbc239047a08841d6c2c927ca2a421d0c65308e90e2e2518654870709641a6438184ae009a0f7c0af03dd0dfe3308e3e85ab00c416a821d28910dce73989ca86db45ec16f8391088211ca1b1c03d1276079c83b436180a60ec218ec0b50c3e0c740db435d816220a21a9d06308e502ae23a86070c1a02ac25842e783120cc201fc03f05da1974173403f831a00fa1a6ca1503c50c261848082868304ec599431f91421ada18ec11b28c10c5669d94611c810c3e36889ff20ad0c368c5847686130424a1942ef81ca13249d1407b80f61824131803685db110c69742e792b61fb42ca42df85be263a172cfa70b923fb2171d3470b924932122c25b00ba215414d80b3138e02ec12241b5931206d436a42e18ba2135a16fc263138d0b7627686230fad0b4606880a788861dac44b865d014d0b2e16c82ca82af15740ab42cf9c7e3b62127c53327c105760ae824f084d0b362818e3f29a61402165c5b3123d0aee1d1834c83db16bc0f642b7893a17fa14dc5b11b350a562778460851733a42db41e5826a0792132c02305b9052602a814884c316bc72b425f812615a2128c0550781078e7b28792814f029c0f187e4849b15445fa4079880e01e2125c353172d0916080829a84831ed42fb42238ed630e422642138c2e25ca103c9651d6107e610e891e83ef00744d141ef803a04ec6d541ed85aa26d20f4c93b12c600dc27f8ec283cf098c4bb41df8b7a05ee7a8817a834712dc44d8b78832f12ec67284b71a1d005e221895b0ed624dc251801682b3096c431413faa06015c42a413791320af432a40bd8aaa37c445040b789c24c7a022c65f160500fe2218b230a961974345895a80731094215849108b5008e0118039059a320401f8693004602f405b813d008902de011803f0cd602f409f81370d2e14ac9ea80b6826f00e4166870f00461d9409b8f1a827f02f4011803f0cd600e4166813f17f64fbc33185a31a6d04fe01180390e1e0b3401f80bd027e04dc73691e509fa43bc0f340bd8dbe00e2047d437283500e60118039062a199c349803f05960c22036c119289101164808d368073023c0118039007e0b2c33783088073023c7ca804500da008c0478039059608940ac8954807300e4022c045004619bc165808f061102de00c80bc811f0c3c0478039816e2404011c023062a3e5401c40978a46393201cc0230d2600fa011d0b5012e008c69b93670071025e01180450072065c36f40238072008c3878097007e1a5c0ef89e3003214c49ea80bd9ba63bd45404039807202f20a3c4f5087e15342a381af099a11d201cd0b50071025e7bc82e480731a5c01c806d991e01b45404039804600e40a3803f027a2f5404b8c250a05))) (q (ReplayFast.packedGroup 6 0x2fc17d808f017e0bfc00080230626148c40f93c31462083c0ff837306fe264a0ffc21b03fe41da107c3130a4608bc011869b03e2083c00f803102821c240a3420f8a46264c33082db059d023e16380bf05fe083c011808f060e0c4c40f869b14622f2c5e1834516aa2dbc12583430e590d165b58a8b08721d12183c02305f733745e4408f817e0004011808f03be2f22047c0bf045e148c04783971e01023e18993c3045609f401180bf000208bc2918675011e04ec1b98035040231c41e542c78d320672014c029025906760118bc9004602fc66e8b98817f0bfc115822f00460b1c5c0937117922f6401285b90b4e45dc5cc802315760e1ca338e4f17163a4c05f8b01033a061c04f83fb1b850b1e0118699058e0d145e342c784560bfc18983070d3208bc0118e4f21ba08a407180d7070e139434d8073132e08a415280d701c607d41f182c70a4e0bec2f48b61144e07845bc430780460c1c1a28699178d0d165bd85e917850c1e2df8023070e265c18982ff045608bc0e08229054a035c07182a70d321a6c33c85b909d22dd45f585a707be0b1e5ed8b5516de2f3c0f3861b06860b1a17fc69305fe008c5c0937106050bfe17f869319ba0b02181c69517b10c065b48bbd055e2bf217fc0231cd50bee5b68a3303c22ee2176c01f29d90b762998570844f04ec45041598ab2074a09fc5a50ac2096c64581590ec204fa110cc331221079e0118b7e83a7008c5bb41858b5619444c841019922277a04cc5090a1e43f2036c901030a074427784ed0cc2197432c869b22c607c408086930a0e1a649f5807d1b9a06e40be81f50216035c08682dd042a074c3088221089a18340f3839f11ce0264189806d10c2301c6678c7c84431964349869b09de1974a8d917b08824974113836283a713b432e89910c12074c11093e085bb0a1426041018cb21a6c8b184ef09e213b4330865d09f2148c92e88e70bba0a9ca8e916311ce17740af81f10c56188452684790cf201f408042d781a607d2097c01b025d0b060118b98857f008c406428f8cae197ca3e947a84db496428590a084d306ec0db811b15d5075e5038e8f03ae3282125cab703ae3d54652408f8e22140c28384f1011d08ce2608268844b275c28242218882007c01881fd1cca435c32c9434840f05ac0b68ea48397100c3638794816f02dc1f684071d35065e3f189108157110c17685950cba164c05541939a020f720bbc6590cf5059e192894a82a3344c60783431905052e31481f4828f39441a2814702ce05c472d4147868a2b5c7214143953a29041a18a56825b050c7174125979a316a07dca03150903d62be8a8481bf461c85881691db902de8db83fb1d3100a601483d08143042c0dd4099856a4b9c34d8077037501e67f3844c80ef458c526406d94e628fc6678a528083035c707401d87c60f8406c86cc802711ec1f04007800e004c70e806d0d2a1a4c2978589016e01dc00e8041078223b469d8aeb18c20f24482404181be010203bc1f10faa4682036c0130d261a541c74013800e01e4009866f27d60b542c48d6d024a01dc1e0806d05a634dc71f8099242901de9f5858900ed01061198a3702163a02009c079000e01040508589071e004c6b6812506f2092c986817705d238fc183830306b24f0415f808303ea1f02050c0791c9902661838207284e0c0a020ce4d0b1235b40208379261901e6003852f0cd214a404c80a101be014409a80832892035c169807881bf462c03e40a1813214bc33480070142503c028882f1ae50286297852907b609242824099800e08e203cc3590889004e2c4852f002620bc1f0930c80ef35b43888b98800f37d400340418e2205da009c5890a5e07c48d080991b22052c0c98e8e800f08941c780070d26051c112838f1c9a14a4334807909c209bc110821d0026066c07d833b09f604ec09a8a9300ee0c1c1bc80df049601cc136824306b23bec9459313218e4c9497c9307008203d4045828f08fe072c91e407789c215c42b4854f070a1adc77b930326420bfc02080f500ee232c35a888b0d8202847e640fb847a347c270810b02a1004e1c78e4d0a52138400980fb152629b4096830703e2358c11e82c1110a0c02096c1f10259004e0f884e100260c1c0a8d26100b705946fc401389c2016c2aa8012820313842b88569104249a41c287870a22065a009c1f109c215c42b48013070a3bdc826816f234501e6112838f0442087472680790202051e116951080f314a41c7866900f204ec09a833b006e3b44a4d814680f302d429481b90ece282403c87eb074a25dc2024101844a0e3c72685290cd2088408080fb09f605441128221047a02b43588bd30846015413d81410c160b5a0a8c461071e19a423c80550282388449e81191c320b5c374835928f50406112838f1c9a14a423081f1043a01e4096405b83e2016a03cc38f0cd20b7427682d71c21016e2b8856d070a3bdc826816f14d9004e2b88bab1fc63bda003c225071e087402d800709c239342948013045a462c03c807d292a04ec09a833b09f606dc041812101b24fd41f1855b05f6040406f824b033a157c4c38c6b02a209c44bc41018cd21fac719943680f3462c116852909c201e4417940f01f613ec02883e11c42020c1ea93f50ab6352c080407983e201e4386812d8ae215da080cfcd2606) (q (ReplayFast.packedGroup 6 0xbe43b787af0b63022c2fd459f81120234045890312a2255c4a785f921661ef44a1873d031a1c1c470459b8a0a1c3427784528b2f3e947ff85c91fd516563c294368b270234043808b10e2244c4e489d1138612a437785f885e312a460a82f088fb3d242fc43c78e7a1f8ca5a897c85cb09e4043808b05ca164c7ce8fa108fa170c7d442e584f20f1c043808b1f6e11f41724593810e17142e38fef0c062f5a1e3c08d010e0f1c7d1458d811a021c04586c905f1160e01188aa8447096c44b87150c1507be32e84f109da13bc2a1822303de00da0dfc4ed172d024e049809501b603740df436f86de18c22aac34f0aaa13922bbd495010603f40db456d821e108a2b4d3e9010603f40dd455b886e0a122aac3710ed505fe0bf8b5e8a9f00b401584028a8700d4288c5b30a21147e04984b28a23096425944e5806e24ec9c344b38c122c243064403806e4b5c0a0405f80be12ca103d023040e100a271d2b125da0d7c8cd44dd8702130226dc5070a02473c11344d98a0e014408f44d781ae5372264d465036d100e73a817521250ec61d8805705090ad615a8d2108050f161e289308933008c5d0447b88f60f7213fc27f053e08da1c1c02317b104760118012817300c409a811d0171012602481ab07050f261e4908288ff3a9c55f909488df008c5e4440580462d821b3c5a506ce13721f5c18d08dd09a601182688537062414d834f138e1c5430443bf8d360ed218bc3130046025c003411f823e141a167c55d09c60b3a05bc0b7062d0ece0f0822086d71a6c1b541f9873a147a0e2c5b303f102ae0e294e8807f02ac01f40bd817a140a145c66f05150d2e2d883b280d316ac0344301870e3ada109d1e71dae450a0d1d0dd0b7e3f7c1618e71101e3a2a027cc291b1a0d0c650401380262ee44808bb68027004c5df85c10d322ef45db86930bd20e1c5e08b79077e278c0d14013977e0f6c1f58bc10d322ef45b4801316a226340278b79103e2eda027c7df0d5e084c5db8e4f170d004e34c8bbd07d62f042e08b69009e2edc40f8b7906021f7c3578213170e073c0094301976e207c5bc8699177a0fac5e08b691aea1fbc1da830105a6265c3a387b70f42416c5cf4301809e0cd41a58ea080272e7c1e18012809f2edc1c38bb712022ee45df9035177a11fc1898b5116d20c04027840488ff2ee481a8bbd132e184c5df869300e637f2202c69317810fbe66c802487d71a4c5df41a387b62e1c31e8bbf176e207c27081a31c2e240403943e18b3601da1dac02316b90dae34980e085cb0b948004317a38e46f41f78ea485c3008c15f42c7959e18c215fca370d2604061638a37057e28cc0808a30857f28e41638a27057e28d41708a2f097628b493783b485c31a6c51b42c7946e28ac40f8a30857f1a6451b4013802607c43e891c685030c4c44f41018d3610145138281145228bc25a926f145a0f8416386110c2a04044cb42818b461bac5154075a6a2434c7848fdb268e01d49ae40d1831e3d7a053c0231701012e15f802305c20b4c34a869d01a2012c27684d70e1a029c5fc8281003e01548a1854308ed0b86011804b0e1a1a64140805500a211e418b900a85031a5434e80d1009613b426b80a706d60a043ad404b814e1a7434a80d1057e0e4427683a3072e0b841b5802317f20a0402543a180622bfa140c69d0d2a2e140d240a78d2a1a7405385750586029c25184cb0ca9029e7b280a71eb63d942a384f3050202cc1f5428188ea0e8414084d8814f029c01181a488df20941984463a7aa444c28244618fde52a4446445d80462d52222c62f292510de02a811b035e0502202c69914690f863498a3887b7008c5c843c98d963a42126c24d18f64cfa1e2c4a1092e10921e0cdeb293e3f121dbc32728990eae3ab86d88727180c9e9438f8a6611521c2c53327ad0e0e9fd814480eb0fe4286922500e9047e0a28141023e140205fc119017d0dfe01181448247048c0af42558a66454a027c343009d07ae05a844312b6182c32e8255164607ac1424379831a32621b5c03f09810c6e65185bc862b0a1413e80af07050c3e3a1829d061d090e33490ef0b460e9c1c990dd189d086612584da83af075c2f341eba0ae22e42a341cf839e1cbc048861f02361a9a0e7c387039e07ac01a80330042167c76841eb8046073c2cf8315006202d423a81cf0fd2086424c849b093a24bc1d18dbb03d6020c34b939d1ce2240434d81890b3a06e408c8d39056a090c0e98cd327750c5605a8475039e1fa410c843d125e0e8c9fc831523da0c6c0dc421983d608642cb852511ad073e9ce80b5039e458c1b5837915c2115486e86a7031628540dc868f021607d408e8f6d215d0de69ce916306d62b841bc436ba0ae04341b54379a73a073c353916308aa458c2ba8a1486d7415c3e1839909d10d9ea2a827c86c710cc2fa435d815253cc2c6428184a60a021a2c4c906ba3b420efc1df1d7d0bfe0118bd0851311ac9eb828909c24a641d58ae32266118a17dd32f200e431a105c20b0c5d04960928cc0859f146ca1542c78ab20f1482e421b8046265a107c36b08ba228c3a980a28257197432f812a817f13fca30408f811e02fc0cec023172502fe04782ff00462e6c01182c7070e0efc05f82ff00e60674189808f0002083c1ab88e91c0d083e86e89930cbe0b6c757408f8046) (ReplayFast.packedGroup 6 0x51ac0548087011a2b340458fb1064e3f5412d80690d320322010c06901520234043808b01da3ec4566832704b63f5434c80210d260326043808d01163ec43be85731ff23fd433f827a804302a45668699011a021c0348a3d1f16022c7d883271faa062412b825b0182002c064808501b21a4c010898f00a2016471b8fe1050a3f2418986790f7e08ac7f98ff71ec63e8c0b582eb02a90086043808d01163ec40428021036e07ec1bd827900e606047d193c303c70c4c7e441b7811a021c5668a3d1f16066c060800b010a057c2b88f631fea2a0c0e181691fe638dc10681e504d103b603480a901da078c34981e71096114c1be90a9036e01a434c85bb0b3e11141a441e7810a096c61c84691475078e04284511bda0852076c089010e022c51e91631ee2096c2284069815201a40c68379036e458c076869307a903b6042818d159a078c01180850e0606345668d3b27e603b20f1c693087a15d4076c18d036e152433082850e020cb2034c02300d21a4c0e780a903c603b44e841e38d26021404680870116110c0f584751f620a8c24b86d101ca4fd418a40ed80d21a4c05486990a6202140468087061e265c0768fd503c63fe2076c69900d2073c3498997002602a407680f90d26021434c830f039e14c404381e71fba18544e441e78d26021434c830f010e044c30a8fff0ab203ca076c089010e022c5668f710886292430e8f811eea274433f80ed03c71854089c113124103b6044808b11e6495c48e40698d2601a434c80a90112021c04582b107b603b40db8f710c3a3dd4089834d159a022404385b7097211247e38f7a81db01a407683da822727d419e88f681db1a6407683c681e724244c2833d11c503b60348023070e2e4a034c69901520214276869307aa062c07680f30a8e112408981f514fa01a2089c0f307aa062c1ae813b0526078a034c1f501ca06ec09d855b00d25152079c3d503164fd42ba84a303ea2b1c0dd813b01e503b6276808d010e022c0768fb109860a7c9fa84b10aea127c7d1818101c609e433386a881db0f1c2dd40a98d261a6408980b50112023404581e704b209ec054828f121e262c1da80ed0e0d0a3e044808d010e022c257876f05f21444481427b937a0d244ab40a98226079c12c80a9015e02d413d898b051e12cc2ae8970851f15844d2427b810a09ec374825b0cbe0b6c1dd832e84f7023422689432166253a12cc089011a26cc49089f5133214e434685570f161f8436a88d1239a0cd4a0c420b920209e20f3c113016a082c1918259124225444fa828f03ce12d413d833506860cf446891cd11ed0a3e089820b064609644fa89210112022c1478113041602d4191825913ea02bc042808d06f214944f494ad13ce1544272907109e609e42a6866707ae126c9b6427b864602a40578089011a022c8ae912722920a841ac852509360c2a12cc0af016a02240458259056209ec22591270c3a4522225c089011612e44ab88e10e0e1cf43f18911128109ee05a827b09720d364ab833d11c109ee044808d01164574893827b149244d48b5864122d10c8e3ba945e8563008c4444259810a0de429289e9295a154427284f32152312412c8903123a16344944259916202340458259129e23041a1881c84b30bf42c6876f120e233a105c113015e02d4046808b121e26cc4de820b04b20de429294ad135e150430a85f921521ec446387df131109664de820b121e0214044808d01160ed438387390e7a1ec43f185f91aea26bc13c844b0b56096415884f50aa227ac34288c684b3022404582591ba9082e044808d1bad044e044808d01161a4c34c820b022606340c5834d0646243c4d789b3137a0ed42fc8f490e0d0c8e0c5834d031a02d42cf85b712420c8c47b434d815202bc03486070c1a0964258834c864702d4044808b090627d44ab82fd0ede527419144838112022c38387390e7a1dc43f1891109060bf44be4483816a2502089c20b0d321a4c0d681af016a066c044808d010e022c2418199022612bc3b7853905f2240c4ab851191c214444a1453981120234045892113ea23dc4cc8511972a1c1a257c08901165274257890b13421c1c47244afa83e0224046853c82270304001808d1bc637440898dca8907082c34c8693015e06242578482896702244a289af136626f429d898a895f01a43b544838d321a4c0448483135e26cc4de898b0c2a27544b84483816a167c044808d01160d2422689e719e226621a4c089011a021c4fa89a1130a0be41a494ce888b11342228920889b023404382f90b1a1dbca0f84ae888b02244cc88d10a7225f21e3c59f0112022c0c685b7124227d4147c8f70e0e0cf41e3420b8d261a6404285cb041602a405780b506f2062412d805d088a150c0348482841702142e583870d2603e434c80af016a14442e6827d299a082c1a693e10332113425980e3093a16ac14782790452352c93245118066112ca1b420b815202d42888ac70892082c9f145cd835a02bc12c827b0c0a00dc9e781270cc619a433386752941172e3498699035e02d42dd859f0b9616dc4538eab1391172e0c686df243633bc2cd8b928b770224046808b121e26bc4d989bd0bf21ef43d8873d0fbe1c1c9d783b5118e063433482d308bd16de044808d010e022c17c876f293a16dc479891d0e0e27ba2dbc08d010e))))) (q (q (q (ReplayFast.packedGroup 6 0x33447b82af27b61fea066c33d1222044a060c089010e022c390873509521c1c34c88f680d300843498069062222c2034c8fd10fa24a404480870116016646c833701d90036349802100f2022c0348059001a021c7da81ad23061a4c06080cd12510306045806900b200340438fb5035a460c06088dd03c21fea060c69300b2022c034808924ae030418992868183022c1ab88bb068e4a4a054c0890116217c42d925710f901660348693004202a413c8059018203cc436855910cd03ce010869300d202a413c8059018203cc1da855911c503ce054827901e624044d240f380421a4c03480a904f2016406085590aae022404583210e721ec43b8872301f203cc08581131216248422182fd1205044e044808b06421ce43918087095225f2085c0870116279c254891c81f344b44bd80f3811a16c2060c089011a021c045892910fa23f419087390e461ec425489f5225a17ec4f7405980d20034349802101e6042c06480c100b203e2064c1af0191042e2ac807881ff159494240cb91760cf445a4059810e022c02c40c191fa24a4043808b1f720aa47d6833700b22362054c5c100d200343498021010e022c52a80a900f2032c4c280ff01822f5a07fc8fd10fa24a40448087011606bc06480ed86421ce439184a901d903360f0882a81970224045855911c61ee448440c9925223f419b80cb11b102a62e08a5500d2003434980cd035e02a4064867f01f2032e43c88b08193022c94685c3252902a6034800d0d26170452a80cd035e184401093c106ae1c4c43c81290a0a1a6405480c90196221c5c940cd810e022c5eb85c91f3a0334a608fac819b021c04580f30183143c0908f5680d300343498021010e1a941c9861d00d216540c585451c5a19a4333870914aa09e40608597019a03e47cf85c91fa503e633f892911fa0cdc46c40cd9fba3fbc7b5850f0519032e30b861313dd0306010823304d6081406b86930e261a642de859280d300841c986a50c0a01a44f88279014b29549324069804201a430283930d4a27c43528a5505c901a630280210726003434981af035a032c34c80a9103201a40d68527019101a630283930d322064352857f0afa04840528d510f4e43d40b18068814b19e4339866504f229541e040698fe620041578822801b008405283930042029435286930112021c006823304d6035c10289f104f229540608069019a03e42e487291edd01a61358205287a02240438f81229a01a438980f30b7a15644e840f9a87a51743528089019a172488d9115222e190c33f80ed8d3227d2066c26b040a50f404480871eee4514389867f0b7a2742060d16f223a17248ab400d814a1a4c0108089010e022c302800d1efa45bc06591670d32206489b864313ea248492b88f6801b029401086a50182003414b810f03b100362f8800d01971a643ba400d801a03340658089010e3dbc7c08f7f1ee61b6c2e285b4818302246ec80a50c0a0084349869901520304064c9f50ab225f2060c57f0972032406089291206155c4ad890a8193219443e895b0aae21a2060c08701160bc2054c089010e022c07640a58d2600840448087011628ec89580a5018203248938699015244a42bd80ed921e26f41da886d13661c1c24784a8819311b42488bed032103060458089225e1a4c06089bd135e185434c89b2818302240458a3b00421ca4893857b225202a6044808b0cf24482052c089011644ac51d86930042127415b86990eea449c0528eb50c6e448c14e8113223e191462940a58d3228ec0428089011601e440c857f223e441407f8ac518a6448c322811280f30224043808b121e26f41da886d0e0e1ce43918699095226ca034c089011a022c48789bd076a26bc3e6870680b30c4c7d54021811a008404380a91b89008602c802100d202a405280790d26021c04582a91f5a47b40458087147606647ab8fb527c22f5c28780f280f302a401086930a5a021c054808b1f7201643498fb5004201a403c8fac814b016401080690152021c35c8693019219a4333835704f229549e180c10b2e066405240c9804201a435c86930c3a03044a5812914161652060c0590d26008403480a90112021c7be8f8100f23dd2052c0a501e6021c03c8fef0a1e3daa052c0871fb23f4c7ae850f12e226142ab896a80f319fc07989bd0aa6268202cc0690d2615c2010c06901520084349869900f227dc054806900421a4c34c80790112021c04580591ee23df439781b904b6094c52494111e963e047bb825f014a0d6c9ea8f751ea619fc2878984814b42a48b18d1c80b30084054819b0182002c043808b00b20c9c8578fb51f56042c05286791f063d5c0e18fb280b30e040108059293247b202cc189015201a401080c9125e3b4402c80a10e8503260428189068a1a4c34c807908d615b43a14079839e02140468087011611d47d88acd067e095c12983b71de23f547fc93df1fea19fc4e840218d2603240108069015203b407c8a3b02ce05542288079042a19a467e4155815251aa07cc32704b606cc8b1845081db02a403480c901da4f84043802101f2212c90d845308a2166c1be849d22c625a485481b302aa0ca422f866704f24f0c499859682ab021c0458fb91f6a19fc7d640f9810a0854a03849d1bd903b6044808701161e6c07c825b1ee1032605480210d26) (ReplayFast.packedGroup 6 0x323c40294388033197c00791e70b4e43746a0898e801f1a5400780d90cba069434e86990a8e023400c8ebf03e614bc2c4880500be476200cc4a10cba151c05d85a30d3a0bfc4028cdd003214ac993939127720bd4887408d834a003c04684930571023634c84a5099e132c75f8e92801f197c8f385a30cae19740d2869521ba1a7444c87990d32151c15e8655001e0d440818284801f264c007408b8a2a0aec00c4089858a53e2035d18b00d5019603282e2810f008c5b1408583da13f2001c00301ed018e001806280cf3974033407991362e22034c0bb0ae9016634b801280af13744c7403f80462ed2010c27304ee47aa00bcb8b1576027c580400f900a499417f400d88fe05ac0ba8e768017096c1b340038562000c005802310ad002e0058023001a160a005c00f0016021c04584a90e4a1c8c37c874d05ee388c40a400d8d32229a005c00d0041000e2c1869300160034429892900062684044808d010e1e0c0ea882a8017002c0018089011a003c4c580170dea507c29f8970802f002c0078017121e022404381a703aa205200bc00d0016003c421400b801a00840018089011a021c00589a11252076c3c1400b8046000c044808d11120bdc37a941f0d1a2272001c0030015003e34d85828017160c34980231161000e158800b0006160c044808b001e0bdc37a949d0e0e005c34c88f7027e272200bc0890116002c00782f70dea527438393cd0dee1dc433e85790006160c0068085011a021c31e82f9007e0b440da88eb116a16941218016807f238409f8946801f000c006800f027e2112010c0231061003e006800b106e00fc41f873d032d002e2c1869b0239000e2c180890116000c010800f11e62474383873b0df20bdc005400f8006003c2c180570d32022404588f70e0e248202bc003001e0084046808b0e721cec3d886f90bfa09e4480891313920bdc34e89a480430034046808b109a00fc39c87b10bfa082c422400f80060034046808b001e0084426847d007d0086044808d0116008417b86f70dea1ec4a4e85f90e0e23ca010c583011a237448e85f5068e032c1888888801f000c010800e807f0034044808b106e1c1c41c4021804200fc2c14021811a022c2fc87bd0e7a160c0448707077d003e00585828007160c006802100ae01a402c800300171a6c4d740038b060034046808b0bf21ef43dd86fb0ee601e4001869b1085000e007800b00060224046808708ce11940d481a7096e07541c483ab026101e62c1869b1289016603c858d00b220f203cc84d05e6253a034c0570b0601a434c89e680d301a42c186990d3626ca034c583001a1a644278059811a022c17b86f70f6217ea02bc0210b06247448180570d32248202bc5830b1a00fe34d890e80430ac42c1800d0d361a64010865d09e613b402b8059135e25ec2ac803e80b302342fa833513f220244af4021804215442c1869b0d32003402b803f811a022c02c89150bf100862c1800d0d361a647ad854700ae00fc0108059909a26bc0ed82f70dea1bec37c93cd0f461d3c34083650b0d00fe2c186990d3600fc02bc00d011a022c4f38f590dee1ec44e485fd041500fe2a38f5b0b061a6c01089af0ab225ea010c43d087e160c34d8699010a023404585f9103a18543da83350f8e27e40598021007e0e6c420847905de129c1298f910c9500fe2c1800d0d3602cc34c867d010a021c01f8479074e37b41d8403f894e3f04588864b06be3e3a010c0b31cfe0e944ee8446801b160c34d8693001a008c01f82b1113a015c158803f0046003444e888311620d0c0104057811202344de88c7168225c2010c089011a1a34a5d9418801b00fc010800d098219a4169805900ae02a40348fe7016101a6046808703c601640068079064e01a4a4c82b1004202340d68699075a0c4c977919d06be4aca03cc089011a01e4054800d05a619a47f38057007e008426080590163181427b90a8815301a495b800c80af008400684c100b2098c1698669010a015c4bb8033063d015e054800d00421304042805719160c5a054c00d00d2016433481b9064e0a02034c03f00d20c4c044808d010e44f41e68fc880d3008400684c100b2098c1698669007e02147f386052152386411384f680b30034010803f06260b4c1988189247219a4260808d010e022c9418fab1fce27dc0d6928700b202c402b88b3191603fc4d2405981160b4c334808d25063f9c04281c5006d00fe0118693001a0084260803f056206fc1ed8857011a021c0458699114e12a4392877305f22242006c059062601a402c800d011202340438fc9227a06bc43c888880d30164006869300d20c4c044808d010e022c7e4913d25061874977833d019101a602c8669001a1a4c010808d010e022c1da8069066a02a41898fc9250606b4352919d060a0d7c10192d3256502a6044808d00f30c4c89e4069811202340458069224a18748a34069811a022c034861d06264a0a034c08d010e3f540d691ab03c20b8202cc00d0d260084046808701160d5c034805910b623f445a8343251e3f5434c88f7055e4afc14b87f680b3008434980690112021c045807900b221f203cc693001a01a41ab808d067a37fa034c08911ba24a448788bb29661cf43f18a5d12110036349800d0aa20084011888901521a4c010807900d203043a587db0d32)) (q (ReplayFast.packedGroup 6 0xe74032408f836a140a032c6930c7a0ba40338ea906b60192006c00d08fe43fc0b48f3a80cb18f42b184a7019a008c0658bc306860194089808f055608f2032c0650686032a10ec21d073a1a6c237421d8d360872112ccbb1ad231e46228337024908865508da5195630d41a1812c843b16649ee82ff08de03e434e87c91a2e0b841ca83a90002437445080371c4a046c6b3838703aa073c10d8627270610cc0c74217840a4c8a10ad1851005084e1f383ce841f0f9c2f7401187d20042106c3f30021082e1f88010840b0fd4008420387f200420ffc401002107e6206801083ef0fec00841ef881200420f6c3f7002107ae1ff801083d30fb400841e7880e00420f2c4bb0021078e205801083bf103c00841d58a3600420e7c3c30021071628b8010837f14cca1b403f8a9200fa0dbc54b007d063e2a6803e831b10f401f417f888600fa0abc18f007d053e0c6803e827f13cc01f405fa426017a05cc3a1017102160fe808482171a640ef409986a60042042c21d03fd01ee023820e80d7053c03d400f979206dc5cc800b0d2a2f64007821b0d2e2e9c009843b19ba0042007c13f1791002e5e4800f17b22404005400f810a0e1c007400b810a01ac5ee863d00160bfc10d8617171622b45d38157007e042c3ef89a90aa22e6404c8cdd09863a1c0088431096e26aa085c61702ae00fc3d487b1111a17949cd8011086208fc41d83eb03ed02165cc808500262d7c5ee88ad16e206fc55d81db04422e9a042c08516be01ac5c58bdd115a1a740fc8bd900222dc425b833d174e0b843568b57070e086c230901505160bfa042cb5f007e02145ec8bdd00d62e2c5b8833d06c60e1c10d4085973200fc5af8bdd0d3a00641f78b7100262aec19e855703b638ea035cbdd039e2aec0f181e517b2042c0e2806b007e02140bf89d5174d02165b8821b115a02145ab83430bea2e6421894fd09fa499c2cc9414810b00fc04282ff1732019c0088ba7059e0b82042c085173101ae5cc8b71039e2aec03383a309da499c008856705c211ec0ea85990b3a01ac86d41c583ca2f645ee81c5002507960f1869d00322e620ecc1d91792078e2698b9883b307645ec821b0c260bfc5cc924108dd076613793ad04362f640098b9908de019c00884bb03b249049b841d98c8e09043e341c58af219f431e869e81a3005c6e3409980660342010c1c500423ebc1388fbc8043008413a408b811602640ec90e88133170c04c408b811643a4285939483b309b428585c5272502de05b801083a7109410b801083970ad400841c5a3d63e4c13991f4838712d400841af85b60b9a012c69d021a137c01281f2801f003c237418b831600fa00cc1af003106fe0ef869e837312b401f41b792020bfa085cbdd02162f62058ca15007d029e05380b0815b02d43a1892f015a0b0c21141b589da00fa0d7d2d703bd06a60e58010834f13b4277865d0a3e07ba0d2c70d007d068e112866283030e440c0419f8a8e00fa0ccc291007d065e0188e2883030e940f4408580860b4c042887282cf3a0c29a8f0e82b315bc21380108137026c00841498e7e18c2038c02316c9019e011818100e21a4c03340718d360602033c06725ae060429191070cb2059c1cb80670292056403884630ef21974a8d881f0882065c10f8c9b13e20f640cc8419034611dc0d8819e8347129c01f8431033e07440098bab0a6e161a0cfc357057e10e40964199872e060488384ef0ef211cc3178454832f0604291910700e2059c1cb84630ef215c4277803f0d320f2c11784db078a05dc20c94f682ef0d5c044828d01c210d42a99264829306042918177220d01c60c0951b0276441c2778779032e00f44bb40678302546c88386590cba13c429182ed02920e5c26c816708c61a6427787791cfe3b6c23b84a708620f2c9f58071294608ac15f81f1007e081c03380131756162c28c8eb3001901c63328237050601c20cbc13b072e48640b38035032e3904131829b013d065e05a81af013e13020c8c1f11bb90606727846e82f747cc0cf4175893e15d20b3c397012e008c2df8bc882b30e5c04084d5085d0556a6f815f09e2141209bc49308f504c61568493259504a698880992659044e30b84ea81db3d3c008403f80462d9c01180ed0252044c5a782bf01da1a4c01f41298d36004a089c0ed0d32008c0948bad176217c4076831312021a4c5d780730c264cc408980f88253008c4cb83871759044e0768097171d00fe01f83430e0a2e72085c615132d03fe189809725ae001a07cc5e9002103de28e801081e712dc00840ed80462eca066c02316d5032e0118bca819316940bd85a70b520ea410940c18b861262059c3fd0021029e053861b0c263692058cd951af6365a053c48d1b390046053869b03a60474008802316c2029c33486931706156417081e104422d6405886791c7a227a058c0111c9a029a008c405004600440588b828023047405982e103c2056400840b380462d2a058c693014d02a69fb8318813f0b64657408da74e4ee429a916c811714246644089824a1264032c0651a0d017e8b18ee280973c848728169238900660d1800fa96e1a7434a800f013a24042df8fdf0586094c1428019071604da00cc4951f12287a007c5b900320c0400c800f0d2a437434e86991d260b0c3768e4f0096022c044852f03e6) (q (ReplayFast.packedGroup 6 0x5e23782c1002e02540128d9300b2019c061409588de0b04075805913f5009601186970016003a00bc00f058200940338016804b15e423782c1004a025407580c3a9fa13f4760409580b2346a012c00f08ae005e02c81ae801f008c5b8846f0582003c0da802501a21a7427380f3004a025400b8b0101a21a7406182af0705030e012846f01a21a74160800f036a139c04a88931b8e37040618a2081a3003c012809501a20b040da88931716004c00b81c3044250bc6e340d1860e0b0204ac46f070e0b0400781b5007a11bc04a818b09a216e204ac00f004a0b0423781b5280206ea01ec09101290096007846f05820e8c0da86ff24ce08ac86d858f086e0662007c46f058209040688001001e042c02c846f0d3a085416e8ba717162f7400b82431b9241f4877400f81a2090402c803d08de0b045d38b8b17ba2f64929821b001e223c6458017004a0e740c3424380b21a7410a82dd05fe090c936821a848711bc17f82c119b227640e78e0a81a309045808059007a11bc1608ba717162f742ae824317b20abc929821b19b2003c0798017111e37046e489cf01a1090e5d38bdd0aba1a7416e8e1a848311bc72782c0807b090401e8bdc84832c045af8ba7067a2ffc55d846f05822e9c456855d021626c41578bd8847f4fdc10b422b8582019c297403d80b21a54011803c843b0b74990417f8aea05fc10bc1b5033d0166160830700b2008c2bc821d042e2e9c0e2869509c212e42978e12843b008c18140598046016210bc0231715080627d81ab008a067a0fdc205167641120fbd3f708e604c609884e083b312642ae8e7c839307240fb820d1de5072610b8ef88377063c9f9803e835f008c00541898c6214020bed169276e14d49d040c9a17e4c7c0b6816b1de652548cf40a99e4e14d479940a58872029c9a4935904164d7a021d1d3239214d4886403d96021a5c0ec400f858211bc0078043007a16e432f80c8802b00c401a85b30029025604a818e802b00dc13190290c1a127400a409f829e0cb2021c2c1001e1a5c2608023008619ac4ac862b1792336405440438046010c5ab86970026003c17f84c1174e05f404f81890d1e1c5415281b90aa611bc05286d283131a5c011801300862d5c5d3817d08de1a5c96b800f0982027c1968661089e07244c7417d82fa053c53382e08087003c34b84c1004619b4169923b2472010c0c4826305820c7c5e485a52a0904fe058803f027e1392007c023001d01160229314832f053c0cb80b1007e025432e837d063613920cbc14f036d061e0798dc6824f413c09390431a4241140fb820d1c8e41240848246824f07ac0f49049204e4112079cbd901e62e2a07fcf3d15a23a32071c0e3238247540fb8e9e81c7038c102820d1d49038e74d81f9238d037e85f8163233d01169908535227d0086012869b00421a640894021804a1a6c05e80210efe03fa010c025017a087411580190cce4f6434d8001298a037c07180d9092e45844c8816103f6275c022876d032e062422b8471099607d44a6861f0592008206fc025017a087411580190d36000409381fb13ae1db40cb84710d3229340dd402182c21db4088869b035e0d543498b1100420f4406f8a1d030e2c6c5858b13165a360c59c41878c82157c8da4127804a02f410e822b0032199c34d80010bc6080434c81268043061c0fb8020824f08fc0938662847f0e341c884e0824f00dc4b181271c32148c1f0819708e206ca115c019004a199c00088a1298a326a05ec21d003202f42088a59017a0064012821d083a10449f586930cce1a6434d80671d52287c9ec80010eda537c362823f092e45844c885e120be16bc0fd826102363934613822b0e661b8c13f8028847f02f420e802500321db410e84110cce1a64033838d143e4f6400094df047e090c2d58240848721bca7542418d361a4c61386a11f8e3aa40008ef11322417c2d781fb04c2046c14289250dc600a601482be847f009405e841d1c9902f605e8495004a1a6c93840bda98a009434d81f1017a009434d87d4817b02f49ec8199070a090c11f81f7237e14d4884423f9cf214d474e40bda98a009434d823f09c23f0410e824129b200c408d80bd27b21f5433c919b03ee3a52121cea303ee4712120c0250d3608fc62e8289033e1a4c266423f8d32009206fc0df1f76461c244903c843b009434d839f074a019634c84e080830d0c092402580322404237401980ca087400c811308dd0066011801900ca438200cc019043a047200cc0650032008c5b8401980ca00641ce846e80330194011846f074608740898ebf000219f40208025143e0064110cabb002e076c6df4019870e0062066c3430e09019634c821d0442044c06682e900ca4f74655823f0d26089c12084cd134e04946ae4241819a019410e81130442369414484a70a2a13e42668d5d033e15744e28513153108fe032821d022632ac06683430d263692113cd2b017613a2110c21d022603341748065083e019c20e8ea90d260d6c0b086c50441044e1ce9008819b0194066869908b9033610e80011c9a148c34c84e107460c5a032c0cd00ca044c1ce8e4d00462d4a089c0cd00ca18f410e80f909c20e8c7268c30819b019431e821d0002148c07c84e107460c5c61840658c7a087403284e1074603e4065c0231785019610e93dd083e) (ReplayFast.packedGroup 6 0x8e2079c3571a5602ec4648cfd0e66116c0f940a58482484c10d93e5159208f2045c4c1131e0dc4303408980c2195c2dc406b835e2a9a026c357011100b6026802d03c6082c77f404d9e064d041019352805b3c141029342803f00d4016801f009900ce0e283da802f00cc00b810901b200d41ee81d303820d82019c02300d6023c0b382ed00d6005c0848241017e00d406c83dd01e206d428080d70aea18e469581b9042e03cc019817f014902260448435051a022c93240f3870e4ae2035d0dd01e64a6406c8017021209042b5803507ba03f406b803108ea0e3c035816702be03c405f822f059618e40bb406b81b200d400b810901e64a6407e8475071e09041ee8167003e00b4018834f01b215ac06b80a300c218e4818807b00d607f4384817681e7036400b8109006a0f740e940c78482138200bd0dd021a00d40d48167002e0364104929903960904087810308d615d410b8285017e00d400f802d1276035c018873320ee53641318232802f086c086816701b2072c081803503524f041ef80f30062057c86e8209018e006405f8016821b036401a83dd01e10096012810d1e42082c79b410d83c608149c840f98aa60472079c10d020a036401a83dd039603c60378c9a81d30564280849f0cc2239a073c3e50de213bc28040dfa76205ac87b400b999a002a067c9f1001503261b5800a818f0a24005406d80da002a05fce4d001502c6808800a8157264400540a3a7d6002a04bc675001501ee334800a80df199c00540638a46002a030c67b0015017e33c800a80af35842ab8d52809b0b7c26e404985be015a023c241002501160438343169900ee0c88ab4806706d40c4808e8013061400540018046000415f400580164fac33d842d0272196452a819e800704cc005400180063bcc000800527ee03ca002c00b000a467c00080090006208406480330a4216440248045036d00ce002919f000200240018821019214a40f8916309f608040d5856b031d00260058005233e000c779800129be057c824803302e64c7c004852122c60f74079400980160004099400580063bcc0b78e4529be4122000c00b00063bcc34d869326460004002804703e2458c2ba819b00124c8402690bf104205b40e681ab03624c7c89f8fcb0826045c01d92ff03ce01ec35993152a6a060c23c824e809b002c909916302c218d433481bd02461e62023c00b0046000c779919f02de391403790490242025c08c86770289001601180031de610a42168005233e05bc72280bf20910016005930b264600142e193250b821a6c3498699029500260018ef301ce03a40788fcb233e017c0d88820800b002c34d8003085a148c026930b08524c8c0008ef3008e0e642f687ab0f2e1d6435e8005042600240f38b051f96039c078919f107616e402f888b035a04aa002c00b26461a6c001842d0a46013402385ed0f2e1af43d6945308520e640cd930b0d263bcc06780c7091612145829321262a001416e94e5030644fa026c02300063bcc0f88145233e05bc82440478016000c216842900464c8c00086930d363bcc02390bf017e41240b7919f22c6484c5ef816102be18d499080b1037a0762023c00b0336000c216852300463bcc0a681691042467c0d88d3b1cbe3f2c22b80e900764cd40f340038016008c12b817101f242fc06f904900061084291841b06fe4bfc575930b0222046c34c8047001644fc1b4819b26461a4c34d8235009a17042e19325054e18e43d9849d008a02c2026c5ed0f5a1eaca29875901560f4c10e404786d24c8c11692011bd601342e380630f5617b2001c00b0046095c07c80df209201440b880030a422bac0a2811b0aed000e005802323163f2c0b8825701f2037c824852909fe4bfc02384fb00a2353495a947701ce036409790bf00c2467c34993230aea07a4990930b07ba0f8c23d93f70066199c0d1819b042e116498a8045037e028c24383250d7e000c97840f98016008c12b919f01f21a6c00981e1010d03e6005812102e2537c12b919f0a42148c097918b02c20c5c0d98699120208640eb80f9264505c60058257233e4c7c0b58171217e412472693d484af002c34d8ac880df01bc0b78e4527aa4122129c1e51a31090e49d8257065508fe159823e8217042c6b4422b9a423ab20edc1db1512071454e41db83aa03dc6ad4191810e08ac0c8824107b6076c4dc80231699090634d800a8323002c34d819083b7002c01186931735064600583db010e076c18981908457008c5c642218626002a10dc699001507060e09072841f4f64084842283cf03a4582417d8b8a46e40adc15b041d059e349800a815305f40ff81670436079c0548e8884374dcc29a914e82cf07e40f5816683ff07fc0fc81eb1e2907fe79981e726f105f607f86d703fe05f20e4d3e7097a03b20a7c14f031d03ce0e480f3262108560668c1883772e945b78bdb019a2d520d7c00b0d2636b465884990ab20ecc0668c73187619a444f8335135a50920c5d0c7265e142c9954187a65615f4997406580ca312c54e40658aba0192085cd8318f103ce0fc930a81d707a40f38eee81a306ac0f840c38a320f6a04ac073069618ea032c55715090166005881f00c9012e0e2930c804b4e2c9d882031e65005e103833300e9002e011800a801f073c2ae804a8017003c00b867d0015)))) (q (q (ReplayFast.packedGroup 6 0x14031804b0cfa000c12080230022458c05383e3003a00cc19d949501d900ce000800500c6458c1f1867d034207ec10d814b00c24fa401991f880c349a408a867f1df50076002824100c6086c03b4011800a018c0018061003a004452393d900d601e48cc81e9234901e6001800500c6018400e8011148e01ac9ec8079217207a48624079800a01840088a470006018c0b1812680d742ec035919a8023000c002806300c200740008011262207ac03c4011800a018c1068011218a4694982816309fe049a03cc00521764bec8cd84ff00d7058c822406180460014031926106760ce4030800103d6358a030c023000a018c930833b0672000c20b80eb1ac5013e08e84e104a60002025c02302ce2f2a001c0030083001401dc02300c62e4a001c04b0482086c027806f043609040028df10076000c03080b5055a03c4020892f20ae060427f817b014242ba020c06f000600ec1208061016a0ab4002821b02ce135c03b80410c3e12047788497077213ec122826480c3001410d806109ae01dc5108341047a291c2b4830880c3001410d917b00c2020c11e8099115e0b2496c82991c1101868bd80050436035ca1984ff0ad20eb411e403b8096086c12080610046090410d803b00023f0401181370faa46948cd80bd03d24662030c1e503e208648d2820d03f2466c74a918b0559016e02d8caa8007000c002405b95da30d46ae89b91b49010610d8df1000a008c03b861f0082275c19d81f70155013e01184e100f20002025c2410239010618e80ac807b001403184e100b500ce00881eb262100160308659000a000404480a3004600cc994803d171a006428040338066018432c80bf0482001400080a50146059c0118041171a1db42808019099a4f5420f91a5265a398c07a40418112008c01ecb930066018432c80bf04820014000808902ce019c3b685011c7e13344df93d5004204a2019c0bf0066001400080a302ce01c412084cd007a328465a81c501a900f60198071039e09040028001006601c4051902700960472019c167006634ac0028001017602c2019c0050002028c81380a50066138c69481ed1a6500ce00280010436031c0028001021e00cc058849127b20c32019c0050002043c01980a50112028c10d816700c2090432c878f021205841de84c500ca4cb2019c0050002086c0b38241044e00f4027804100d600cc691406b8436059c04492f306863692027c21b011230d2020c0050002086c1208167044e00f4051822b134e010461d8c1f00d630aa020c167000a000410d84cd009e028c0208343023a35a4035c1c5039e4c32027c0a504364bcc8cb812525ea15f46ab4041893201046d6403d800a0004051821b1962409c03881cf261a075452f4005804609040098167043602fc2538005007a013c05280a3049a4b4405d84c700d637ac2e28187234d01ae1ab80850549013e05f84a702c2059c10d80a3048204140348005014a4bcc8cb892b25ee42dc97c816b0c7e2a6201ec0050436059c12080bf014600fc0b0803d00d2041497b863f25f100f610d80a30166090405f8167007e1264002803d03160254a6a8124807b090405280a3043600f431f8106807f01ac6c5403d894e2a9c54a863f0499001605f8241014a028c0b3800505ba00f402781d9264e16048d1403d82ce02fc04484390166030c19a80610cb602fc051832b278600f420a8238807b02fc05193c3094e086c0b3842d010204341e080730546088c1648234800b030c19a80b300c2196c32c80bf094e0904051821b02ce001420a80c1033e00fc3df803d0192027c086832b108e0ccc112851901a904369e18a490781032619a80c902220cac3018072813f018432c819f094e001404083350cb602fc052808902ce093425c864502a210e40c6832b117e25e201ec0bf094e02cc03086590186001420a80c1007e1efc0cf8371010201fc01e83350cb6086c0b38241014a028c24c804f086a0934035832b013e055c32281d712ca22a412e824305910306030865b0436059c12080bf0146041408880c1261a4ca499585c30c7e01aa060c0bf02c2059c10d80a304820414030865b014a043408885812336469c843850d0181044619a80c9009e0cac9e183c0821b059c8d281070b02050a061c0610cb2090425380a302ce074c52a80c302ea067a061c21b016602fc25380a303a6295423980610cae059c04a86070cb2140419a8241014a022416e810d018604449829331263609344b08d0a8187008c5ed8aa1018601c41a18c1e82230b7431f91a7265e16045fe410d8046059ca069329265618fc5ed41058e921eca059c0a30166348408281ef04164c42082c0a301663484986820d265102ce25380a5014602cc98091a100224c3425e93270b4215fc08e40b3894e029405180b304164bec1f184bd0b42082c97d849f260615ec08e40fd95ce1302079c02d004a03e414640a79a5607d2013c01f004e097425f40a584821b141209163014602940e583e3020a091c0e940a581460904030865902ce458c2ba810d03e202fc0b0821b029603f432d80a501e6195c04489c1022224dc053816725f2062c1464111817e29540e9804d04aa08b43a1410da2c6484c0cf803f133a2b244e081ca821313342748491033d03f60b38241017e018432d80a501e6028c19593c31592) (q (ReplayFast.packedGroup 6 0x13c412084030a9e047c003800500ce000c0b3821b1d521b1424980e506b6040c00f84c8800f09040b380270a0206d416e84ef09e219742838003134e008c00280670066086c21581d30072000403f84d91d52178c201856306b6013430384dc800b090410d800523160024107800680130014097918b0002086c013822b055a2404393805106de51dc00b89ca800f0014017918b050a04bc0008003004e269c0b382410066086c0e9824700a6035c06c8d2b27ea005c45083b9000e0134007800928020e1c13389c6801f009c14a847511e22492004c027043600141238017025e014c450800302ce34ac017918b050a008c12083af059a0dd404540058006009c4d380050046059c1208033001e24040048019007a038c04d802d028e0b1c0a487d520be1fb40b38241004e00940dc801100ad00b601e809b02ce090410d802702ca00b4012803f00ca1a8c047402d807a026c011800302ce0904013806905ba00b40da808f06660b34351814e807b000c01389a7048200cc10d93f7007a059401f82b301d100fe0b38241004e085c03293b72762077c799403d800a059c1208033004e051c103836f0a0203a40da81ff01f2015a00cc0090006009c4d380050046059c120829500320e9401e871d047e0a1c15680bb007e01040a3812d086e2494070828d01ee154c79b81f9276101060118100807f081c126806502864d8201ec009043609046f88027001e2404002803301c6326c22087d48033090410d802703ee0562004c00f1202009c00282410066086c27081311be2326c22080090faa02da004c21b048213846f88027052a059c2668131074a008423580371c4a085c08d8008801f000c01389a7000a059c120821b0456072c11384e10f920a540d4801908d611c41038a4300e90016120821b004e001403b800f039500ee924935326ba482c96093430b8e53ec322815a806b00d412086c5159210b201ac38d000a0f941209162800308bc0004033812e0002017c2310001009e02f80008023090407c80248013023407f82030065001e03780c4800b000402f806f048207c496b91632426001410d81670012392c003850300da13bc05780b512c6069c10f94d6800f0024011824103e200140d8813b026a004400382930805001e008800900de09040f88135027603440b391630aea0014480802325ae000c01a8295000e0dcc2aa8da8802309040f880090362059c8b192d71c96484c002821b0c6e000403781790bbd0026480819c800f001c037824103e24b5c001800503a60f5c4918377001e02a409f400784821b12002c0010442004412081f1000a04f409d8167014e458c2ba802f05ae001c00f837308820022003c027002209040f88005027a001c0b380a722c615d401783d1008e155c7014027802209040f88005027a059c8b18575004e00ba002c1670482004405391630aea00bc0f882d70a0e140c0028a0900da019c1d283dd0092462c97380f2805f023c0688198804f059c03782410436004405391630aea07c416b802700ee003c01784c106da00260378011043609040f8816722c615d40538077001e00bc2608009003e001c16b80050276272c72980250aae004a017c19301e5009e10d8011000e059c12080a722c615d490993e505ae07c40e880670d8a0014730825106e6009c15f80470aae3fec28c807117ca38ea003c167048200444d391630aea07c401781dd000d00be58f8b3d20d22c3c5988a251b06146401d8b16800f086c008824124264f9401789a70482059c8b1857503e204740ed8077001e001c01e807114c6301465d815303ca43d201ec2af155e31140858d6902a600ee80181b8805f059c0088cdd17950046120821b02ce000c90980a727ca004401182bf1736021c01d802f160e0334593403b810e0854691402f810e0abc0228df2802309041ed400f848207c48c5949500f9001e003800f25be077c772400f83c607bc77440079dce4b740fc92e2800b141c281941b035a01b2001c2210003059c12080050002071c00140058002001400389010075002e03880fb140612aa003c0010006008c0978901000d0006002800f0436002c08e80110a5200bc0f28001082e0f8427084d70ac6044c0aa84cd05f600f42ea8a0f0c2e075a01ed19b2346143c843402f800a0044294811d0016003c10d803d005e32ec6d6804f03c2073c11d919b0baa07c2017c0110016086c01781cf007d00be005811d0ab200f400280110a52003c10d800300f600bc02c8001038632141d981e118ae0b4c43b930f0342466a017c21b005d00f600280110a520474005800f04362a9c557803d039e1564017c23b07464c3c16e93f5034a51dc0e44011805e086c0028063002100be1c3800e8017003c08e80231752008c15f807103c21264038821b000a14540118ba50c2e16148fe838716b601cc8d381f10342065c005400f8082003c40d80030046001a007c0030046003c4e98006801f032c001807b00460b54025805b000e006c015802f01a6036c06e812f12ea460488581f5001d016e00285290006008c0cc8091000d012e0018023013a001a019d385272e14d48ac400382c2000a00ec05b1b09004603980ef1bf9000e0018901003a43742df88750022092200ec0031202001486e85ad0b7d004611480d7048d000e0ce8023057e) (ReplayFast.packedGroup 4 0x3c00885030cba19842f191e700e603f4006c009000a009c003803519ba000c0b3824104360032008c241006631c4201814117ee09f4260400f800a001c0058415010200bc004839f00ce009c018802b1c4a0dcc05c815d0509002e0048005000e0e341cf8027006a000c4d3802302ce0904019821b085a003c05d806901ce0044281854f1276084433181950b9e04d408d85ab03321b94005400d803a1f54293400b804604041038881001a005c31f8043002a283c2ae800a802f092c0be83c8802b037c0214011804e0024002842d02ce000c00780bb01ce001c1c6839f00ce086c32e866109e206d48f38037002a021475a80ce801f0014003838d073e008c120802725b601244928e0d18ba140a004c005000e0e341cf8027006a000c4d3802300ce059c120803304361334754841127b200841ad820700120ccc96d8049124a271c62e8bf70a06046c76c4009824a4d848d980f526b9001e0018027134e008c002806702ce090410d85010a0e19840038009003601fc730805502763aa436287cb18ba0d6c14282370e661a940144009804e140427784f10a0e008c0028241023e153c2018009085e000400782cb01f9003e001802302ce009c0028009085e14041208357036a0b7466e8ac908724b440094009804e141c28084ef0046))) (q (ReplayFast.packedGroup 2 0x4040968001005e01c40f091b3157a06ea000c12d0a3200bc0008415007500360b38003000a002c66e84388017002c000802f000a001c1c6839f004e059c019821b001e024c02e82cb1276389401b83731142198c08d83310d560032007c005000e002c20a8001005e0e341cf802302ce0904019821b004e) (q (ReplayFast.packedGroup 1 0xe0118001010e00040018b4d00022e3400280cd008d00160b38b9b0003090401180130006059c0058357001200140138007006a269c011821b001a) (ReplayFast.packedGroup 0 0x400180231455)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36501 : (runProg 6 (evenMask 217) (s36501,get4 s36501 0) p36501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h76 h79 h82 h84 h96 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s36501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3999 u76 76) u96 96),(R Z7036 u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R Z4739 u76 76),(R (R Z7526 u28 28) u82 82),(R u65 Z853 65)⟩,⟨Z1831,(R Z5440 u96 96),Z1831,Z1831⟩,⟨Z2758,(R u58 Z6585 58),Z2758,Z2758⟩⟩,⟨⟨(R u84 Z186 84),(R Z4254 u26 26),(R Z7188 u82 82),(R u84 Z186 84)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z4866 u42 42) u60 60) u76 76),(R Z7645 u28 28),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1986 7),(R Z5597 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z6770,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4422 u96 96),(R Z7290 u116 116),(R u71 Z363 71)⟩,⟨Z1384,(R (R Z5206 u26 26) u60 60),(R Z7744 u28 28),Z1384⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5716 u42 42),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3471,Z6850,Z3471,Z3471⟩⟩,⟨⟨Z620,(R (R Z4616 u60 60) u107 107),Z7428,Z620⟩,⟨Z1706,(R (R Z5361 u26 26) u60 60),Z7818,Z1706⟩,⟨Z2472,(R Z5837 u60 60),Z2472,Z2472⟩,⟨Z3722,Z6931,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4032 u76 76),Z7070,(R u65 Z23 65)⟩,⟨(R u84 Z948 84),(R Z4781 u76 76),(R Z7554 u82 82),(R u84 Z948 84)⟩,⟨Z1859,(R Z5480 u107 107),Z1859,Z1859⟩,⟨Z2852,Z6713,Z2852,Z2852⟩⟩,⟨⟨Z268,(R Z4294 u26 26),Z7220,Z268⟩,⟨(R u71 Z1169 71),(R (R Z4891 u50 50) u76 76),Z7672,(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z5633 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3317,Z6789,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R Z4459 u96 96),(R Z7333 u28 28),(R u65 Z424 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5256 u60 60),(R Z7760 u28 28),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2280,(R (R Z5757 u42 42) u107 107),Z2280,Z2280⟩,⟨Z3528,Z6866,Z3528,Z3528⟩⟩,⟨⟨Z657,Z4647,(R Z7449 u28 28),Z657⟩,⟨Z1754,(R (R Z5385 u26 26) u107 107),(R Z7835 u116 116),Z1754⟩,⟨(R Z2502 u110 110),(R Z5859 u50 50),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3763,Z6964,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4094,(R Z7128 u28 28),(R u1 Z39 1)⟩,⟨Z1025,(R Z4806 u76 76),(R (R Z7595 u28 28) u116 116),Z1025⟩,⟨Z1903,(R Z5504 u60 60),Z1903,Z1903⟩,⟨Z2885,Z6732,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z302 7),Z4327,(R Z7253 u28 28),(R u7 Z302 7)⟩,⟨(R u84 Z1220 84),(R Z4964 u60 60),Z7701,(R u84 Z1220 84)⟩,⟨Z2053,(R Z5657 u50 50),Z2053,Z2053⟩,⟨Z3373,Z6811,Z3373,Z3373⟩⟩,⟨⟨(R Z487 u76 76),(R Z4519 u107 107),(R Z7359 u28 28),(R Z487 u76 76)⟩,⟨Z1559,(R Z5302 u50 50),Z7777,Z1559⟩,⟨Z2332,(R Z5783 u42 42),Z2332,Z2332⟩,⟨Z3609,(R Z6883 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z713 7),(R Z4676 u50 50),Z7469,(R u7 Z713 7)⟩,⟨Z1771,(R Z5402 u26 26),Z1771,Z1771⟩,⟨Z2613,(R u58 Z6057 58),Z2613,Z2613⟩,⟨Z3823,Z6988,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4204 u96 96),(R Z7156 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1064,(R (R (R Z4836 u60 60) u76 76) u96 96),Z7619,Z1064⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5545 u42 42) u50 50),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6752,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4379,Z7273,(R u71 Z329 71)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R Z5036 u50 50),Z7727,(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2077,Z5686,Z2077,Z2077⟩,⟨Z3427,Z6832,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4570 u42 42),Z7385,(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5340 u26 26) u96 96),(R Z7794 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2423,(R (R Z5806 u50 50) u107 107),Z2423,Z2423⟩,⟨Z3649,Z6910,Z3649,Z3649⟩⟩,⟨⟨Z777,(R Z4704 u60 60),(R Z7488 u116 116),Z777⟩,⟨(R Z1815 u107 107),Z5419,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2662 u116 116),(R u58 Z6321 58),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3885,Z7010,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4010 u42 42) u76 76),(R Z7043 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4747 u76 76),(R Z7533 u82 82),(R (R Z885 u20 20) u26 26)⟩,⟨Z1835,(R Z5452 u60 60),Z1835,Z1835⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R u58 Z6621 58) u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4263 u26 26) u96 96),Z7193,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z4875 u76 76) u107 107),(R (R Z7650 u28 28) u116 116),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R (R Z5609 u42 42) u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3237 u59 59) u61 61),Z6774,(R (R Z3237 u59 59) u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4435 u96 96) u107 107),Z7300,(R u71 Z367 71)⟩,⟨Z1391,Z5214,(R Z7748 u28 28),Z1391⟩,⟨Z2194,(R Z5730 u60 60),Z2194,Z2194⟩,⟨Z3498,(R Z6854 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z631,Z4622,Z7437,Z631⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z5370 u26 26),Z7823,(R (R Z1736 u42 42) u50 50)⟩,⟨(R Z2479 u64 64),(R Z5842 u50 50),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3738,Z6939,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4046 u76 76),Z7076,(R u65 Z27 65)⟩,⟨Z969,(R (R Z4788 u26 26) u76 76),(R (R Z7562 u82 82) u116 116),Z969⟩,⟨(R Z1867 u116 116),Z5489,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2858,(R Z6717 u82 82),Z2858,Z2858⟩⟩,⟨⟨Z287,(R (R Z4306 u26 26) u60 60),(R Z7225 u116 116),Z287⟩,⟨(R u71 Z1175 71),(R (R Z4896 u60 60) u76 76),(R Z7676 u116 116),(R u71 Z1175 71)⟩,⟨Z2031,(R Z5637 u96 96),Z2031,Z2031⟩,⟨Z3325,(R Z6793 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z431 65),(R Z4467 u96 96),Z7339,(R u65 Z431 65)⟩,⟨Z1490,(R (R Z5271 u42 42) u50 50),(R (R Z7764 u28 28) u116 116),Z1490⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5761 u42 42),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3546,Z6870,Z3546,Z3546⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4654,Z7453,(R (R Z677 u30 30) u46 46)⟩,⟨Z1758,(R (R Z5389 u26 26) u107 107),Z7839,Z1758⟩,⟨(R u121 Z2542 121),(R Z5864 u60 60),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3789,Z6970,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4103,(R Z7132 u28 28),(R u1 Z43 1)⟩,⟨Z1041,(R (R Z4813 u76 76) u96 96),Z7601,Z1041⟩,⟨Z1911,(R Z5509 u96 96),Z1911,Z1911⟩,⟨(R (R Z2900 u54 54) u64 64),Z6739,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4346 u50 50),Z7258,(R u7 Z308 7)⟩,⟨(R Z1232 u96 96),(R (R Z4982 u96 96) u107 107),Z7706,(R Z1232 u96 96)⟩,⟨Z2057,(R Z5665 u42 42),Z2057,Z2057⟩,⟨Z3384,Z6815,Z3384,Z3384⟩⟩,⟨⟨Z491,(R Z4532 u50 50),Z7365,Z491⟩,⟨Z1574,(R Z5312 u60 60),Z7781,Z1574⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5788 u42 42) u60 60),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3614,Z6892,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z720 7),(R Z4683 u50 50),Z7474,(R u7 Z720 7)⟩,⟨Z1779,(R (R (R Z5406 u26 26) u50 50) u60 60),Z1779,Z1779⟩,⟨Z2632,(R u58 Z6089 58),Z2632,Z2632⟩,⟨Z3829,(R Z6995 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4223,(R Z7161 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1073,(R (R Z4840 u76 76) u107 107),Z7624,Z1073⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5558 u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z3048 121),Z6756,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4396,Z7277,(R u7 Z335 7)⟩,⟨Z1341,(R Z5040 u60 60),(R Z7732 u116 116),Z1341⟩,⟨Z2081,Z5698,Z2081,Z2081⟩,⟨Z3441,(R Z6837 u116 116),Z3441,Z3441⟩⟩,⟨⟨Z551,(R Z4587 u42 42),(R Z7390 u116 116),Z551⟩,⟨(R u1 Z1663 1),(R (R Z5345 u26 26) u96 96),Z7798,(R u1 Z1663 1)⟩,⟨Z2430,(R Z5815 u107 107),Z2430,Z2430⟩,⟨Z3666,(R Z6915 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z783,Z4712,(R Z7503 u82 82),Z783⟩,⟨Z1819,Z5424,Z1819,Z1819⟩,⟨Z2672,(R (R u58 Z6377 58) u82 82),Z2672,Z2672⟩,⟨Z3955,Z7018,Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4020 u76 76),Z7050,(R u1 Z15 1)⟩,⟨Z928,(R Z4769 u76 76),(R Z7540 u82 82),Z928⟩,⟨Z1845,(R Z5462 u60 60),Z1845,Z1845⟩,⟨Z2825,(R (R u58 Z6665 58) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4271 u26 26),Z7199,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z4882 u76 76),Z7656,(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R (R Z5616 u42 42) u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3257,Z6780,Z3257,Z3257⟩⟩,⟨⟨Z387,(R Z4444 u96 96),(R Z7309 u82 82),Z387⟩,⟨Z1424,(R Z5222 u96 96),(R (R Z7752 u28 28) u116 116),Z1424⟩,⟨(R (R Z2210 u41 41) u59 59),(R (R Z5741 u50 50) u60 60),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3505,Z6858,Z3505,Z3505⟩⟩,⟨⟨(R Z646 u79 79),Z4631,Z7441,(R Z646 u79 79)⟩,⟨Z1743,(R (R Z5375 u26 26) u42 42),Z7827,Z1743⟩,⟨Z2487,Z5851,Z2487,Z2487⟩,⟨Z3753,(R Z6950 u82 82),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4059 u26 26),(R Z7089 u82 82),(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),(R (R (R Z4793 u26 26) u50 50) u76 76),Z7572,(R u84 Z1013 84)⟩,⟨Z1871,(R Z5494 u50 50),Z1871,Z1871⟩,⟨Z2872,Z6722,Z2872,Z2872⟩⟩,⟨⟨Z291,(R Z4311 u26 26),Z7239,Z291⟩,⟨Z1198,(R (R Z4903 u60 60) u76 76),(R Z7690 u28 28),Z1198⟩,⟨Z2036,(R Z5644 u96 96),Z2036,Z2036⟩,⟨Z3341,(R Z6799 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4484,Z7344,(R (R Z464 u26 26) u42 42)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5284 u107 107),(R (R Z7768 u28 28) u116 116),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2294 u76 76),(R (R Z5772 u42 42) u60 60),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3575,Z6874,Z3575,Z3575⟩⟩,⟨⟨Z689,Z4660,Z7458,Z689⟩,⟨Z1762,(R Z5394 u26 26),Z7843,Z1762⟩,⟨(R u121 Z2550 121),(R Z5869 u60 60),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3800,Z6976,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4116 u60 60),Z7138,(R u65 Z63 65)⟩,⟨Z1049,(R Z4825 u76 76),Z7605,Z1049⟩,⟨Z1921,(R (R Z5515 u50 50) u96 96),Z1921,Z1921⟩,⟨Z2914,Z6744,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z317 7),Z4359,Z7262,(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R Z4987 u96 96),(R Z7716 u116 116),(R u121 Z1271 121)⟩,⟨Z2067,(R (R Z5670 u42 42) u60 60),Z2067,Z2067⟩,⟨Z3390,Z6820,Z3390,Z3390⟩⟩,⟨⟨Z499,Z4543,(R Z7375 u116 116),Z499⟩,⟨Z1590,(R Z5320 u26 26),(R Z7785 u116 116),Z1590⟩,⟨Z2401,(R (R Z5794 u60 60) u107 107),Z2401,Z2401⟩,⟨Z3619,(R Z6899 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z758,(R Z4691 u50 50),Z7478,Z758⟩,⟨Z1790,(R (R Z5410 u26 26) u60 60),Z1790,Z1790⟩,⟨Z2652,(R u58 Z6209 58),Z2652,Z2652⟩,⟨Z3866,Z7001,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z152,(R Z4231 u50 50),Z7167,Z152⟩,⟨Z1077,(R (R Z4847 u60 60) u76 76),Z7631,Z1077⟩,⟨Z1963,(R Z5576 u50 50),Z1963,Z1963⟩,⟨(R Z3069 u107 107),Z6760,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z339 7),Z4404,(R Z7281 u116 116),(R u7 Z339 7)⟩,⟨Z1368,(R Z5049 u60 60),(R Z7736 u28 28),Z1368⟩,⟨(R u121 Z2119 121),Z5702,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3447,(R Z6842 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z559,(R Z4595 u107 107),(R (R Z7401 u28 28) u82 82),Z559⟩,⟨(R u65 Z1692 65),(R (R (R Z5350 u26 26) u60 60) u96 96),Z7802,(R u65 Z1692 65)⟩,⟨(R (R Z2450 u79 79) u107 107),Z5820,(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3675,Z6920,Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z4720,(R (R Z7510 u82 82) u116 116),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1823,(R Z5431 u96 96),Z1823,Z1823⟩,⟨Z2719,(R u58 Z6469 58),Z2719,Z2719⟩,⟨(R Z3976 u76 76),Z7022,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4026 u50 50) u76 76),Z7059,(R u65 Z19 65)⟩,⟨Z943,(R Z4776 u76 76),(R Z7549 u82 82),Z943⟩,⟨Z1851,(R Z5470 u42 42),Z1851,Z1851⟩,⟨Z2832,(R u58 Z6689 58),Z2832,Z2832⟩⟩,⟨⟨Z261,(R (R Z4280 u26 26) u107 107),(R Z7204 u82 82),Z261⟩,⟨(R u71 Z1161 71),(R Z4886 u76 76),Z7661,(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R (R Z5624 u96 96) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z6785,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4451 u96 96),Z7326,(R u65 Z415 65)⟩,⟨Z1447,(R (R Z5241 u50 50) u96 96),(R Z7756 u28 28),Z1447⟩,⟨Z2249,Z5751,Z2249,Z2249⟩,⟨Z3521,Z6862,Z3521,Z3521⟩⟩,⟨⟨(R Z651 u79 79),Z4639,(R Z7445 u28 28),(R Z651 u79 79)⟩,⟨Z1750,(R (R (R Z5380 u26 26) u42 42) u60 60),Z7831,Z1750⟩,⟨(R u128 Z2497 128),(R (R Z5855 u50 50) u60 60),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3758,(R (R Z6957 u82 82) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,(R Z4071 u96 96),Z7112,Z35⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z4798 u26 26) u76 76),(R Z7591 u28 28),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1897,(R Z5498 u50 50),Z1897,Z1897⟩,⟨Z2876,Z6726,Z2876,Z2876⟩⟩,⟨⟨Z295,(R Z4318 u96 96),(R Z7249 u28 28),Z295⟩,⟨(R Z1207 u20 20),(R (R Z4946 u26 26) u50 50),(R Z7694 u28 28),(R Z1207 u20 20)⟩,⟨Z2044,(R (R Z5650 u60 60) u96 96),Z2044,Z2044⟩,⟨Z3355,Z6806,Z3355,Z3355⟩⟩,⟨⟨Z483,Z4498,Z7352,Z483⟩,⟨Z1555,Z5295,Z7772,Z1555⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z5779 u42 42),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3594,(R Z6879 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4668 u60 60),Z7462,(R (R Z703 u94 94) u110 110)⟩,⟨Z1766,(R Z5398 u26 26),(R Z7849 u116 116),Z1766⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R u58 Z6005 58),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,⟨Z3806,Z6981,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4196,Z7152,(R u65 Z70 65)⟩,⟨Z1056,(R (R (R Z4832 u50 50) u76 76) u96 96),Z7614,Z1056⟩,⟨Z1925,Z5529,Z1925,Z1925⟩,⟨(R u121 Z2956 121),Z6748,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4367,Z7266,(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z5000 u60 60),(R Z7721 u116 116),(R u121 Z1279 121)⟩,⟨Z2072,(R (R Z5678 u60 60) u107 107),Z2072,Z2072⟩,⟨Z3420,Z6826,Z3420,Z3420⟩⟩,⟨⟨Z518,Z4552,(R Z7381 u116 116),Z518⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5328 u26 26),Z7790,(R (R Z1603 u79 79) u96 96)⟩,⟨Z2407,(R (R Z5800 u60 60) u107 107),Z2407,Z2407⟩,⟨Z3642,Z6906,Z3642,Z3642⟩⟩,⟨⟨Z772,Z4699,Z7483,Z772⟩,⟨Z1797,(R (R Z5415 u26 26) u60 60),Z1797,Z1797⟩,⟨Z2658,(R u58 Z6273 58),Z2658,Z2658⟩,⟨Z3881,Z7006,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4244,Z7173,(R Z165 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4857 u60 60) u76 76),Z7637,(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5585,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u128 Z3116 128),Z6764,(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4412,(R Z7285 u116 116),(R u7 Z343 7)⟩,⟨Z1377,(R Z5197 u26 26),(R Z7740 u28 28),Z1377⟩,⟨Z2164,Z5706,Z2164,Z2164⟩,⟨Z3456,(R (R Z6846 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z570 u28 28),(R Z4603 u107 107),Z7419,(R Z570 u28 28)⟩,⟨(R u65 Z1700 65),(R Z5356 u26 26),Z7809,(R u65 Z1700 65)⟩,⟨Z2454,(R (R Z5826 u50 50) u60 60),Z2454,Z2454⟩,⟨Z3690,Z6926,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z817 1),(R Z4730 u60 60),(R Z7518 u82 82),(R u1 Z817 1)⟩,⟨Z1827,(R Z5436 u96 96),Z1827,Z1827⟩,⟨(R (R Z2743 u54 54) u61 61),(R u58 (R Z6549 u28 28) 58),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z3992 u76 76),Z7026,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4000 u76 76) u96 96),Z7037,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z4742 u76 76) u107 107),(R (R Z7528 u28 28) u82 82),(R u65 Z854 65)⟩,⟨Z1832,(R (R Z5441 u60 60) u96 96),Z1832,Z1832⟩,⟨Z2761,(R u58 Z6589 58),Z2761,Z2761⟩⟩,⟨⟨(R Z189 u76 76),(R Z4255 u26 26),Z7189,(R Z189 u76 76)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z4868 u76 76) u107 107),(R Z7646 u28 28),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1987 7),(R (R Z5602 u50 50) u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),Z6771,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4427 u96 96),(R Z7292 u116 116),(R u71 Z364 71)⟩,⟨Z1388,Z5208,(R Z7745 u28 28),Z1388⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5718 u107 107),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3472,Z6851,Z3472,Z3472⟩⟩,⟨⟨Z621,(R Z4618 u107 107),Z7431,Z621⟩,⟨Z1712,(R Z5362 u26 26),Z7819,Z1712⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5839 u50 50),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3733,Z6934,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4039 u76 76),(R Z7072 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z950 84),(R (R Z4782 u60 60) u76 76),(R (R Z7555 u82 82) u116 116),(R u84 Z950 84)⟩,⟨Z1862,Z5485,Z1862,Z1862⟩,⟨Z2854,Z6714,Z2854,Z2854⟩⟩,⟨⟨Z269,(R Z4295 u26 26),Z7221,Z269⟩,⟨(R u71 Z1171 71),(R (R (R Z4892 u50 50) u60 60) u76 76),Z7673,(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R Z5634 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,Z6790,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R Z4460 u96 96),Z7334,(R u65 Z427 65)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z5262 u50 50),(R (R Z7761 u28 28) u116 116),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2282,(R (R Z5758 u42 42) u107 107),Z2282,Z2282⟩,⟨Z3531,(R Z6867 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z663,Z4648,(R Z7450 u28 28),Z663⟩,⟨Z1755,(R (R Z5386 u26 26) u107 107),Z7836,Z1755⟩,⟨(R u121 Z2535 121),(R (R Z5860 u50 50) u60 60),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3764,Z6965,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4095,(R Z7129 u28 28),(R u1 Z40 1)⟩,⟨Z1028,(R (R Z4807 u50 50) u76 76),(R Z7596 u28 28),Z1028⟩,⟨Z1905,(R Z5506 u60 60),Z1905,Z1905⟩,⟨Z2888,Z6733,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z304 7),(R Z4330 u42 42),(R Z7254 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z1221 84),Z4965,Z7702,(R u84 Z1221 84)⟩,⟨Z2054,(R Z5661 u60 60),Z2054,Z2054⟩,⟨Z3375,Z6812,Z3375,Z3375⟩⟩,⟨⟨(R Z488 u76 76),Z4523,Z7362,(R Z488 u76 76)⟩,⟨Z1560,(R Z5305 u60 60),Z7778,Z1560⟩,⟨Z2336,(R Z5785 u42 42),Z2336,Z2336⟩,⟨Z3610,Z6884,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z714 7),(R Z4679 u50 50),Z7470,(R u7 Z714 7)⟩,⟨Z1773,(R (R Z5403 u26 26) u50 50),Z1773,Z1773⟩,⟨Z2619,(R u58 Z6073 58),Z2619,Z2619⟩,⟨Z3825,(R Z6990 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4208,Z7158,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,(R (R Z4837 u76 76) u96 96),Z7620,Z1067⟩,⟨(R Z1946 u46 46),(R (R Z5549 u42 42) u60 60),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6753,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4387 u107 107),Z7274,(R u71 Z332 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5037,(R Z7728 u116 116),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2078,(R Z5691 u60 60),Z2078,Z2078⟩,⟨Z3428,Z6833,Z3428,Z3428⟩⟩,⟨⟨Z547,(R Z4571 u42 42),(R Z7386 u116 116),Z547⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5342 u26 26) u42 42) u96 96),Z7795,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2426,(R Z5810 u107 107),Z2426,Z2426⟩,⟨Z3661,Z6911,Z3661,Z3661⟩⟩,⟨⟨Z779,Z4707,(R Z7492 u82 82),Z779⟩,⟨(R Z1816 u107 107),(R Z5421 u42 42),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2663 u116 116),(R u58 Z6325 58),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3886,(R Z7014 u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4012 u42 42) u76 76),Z7044,(R u1 Z12 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4748 u76 76),(R Z7535 u82 82),(R (R Z887 u20 20) u50 50)⟩,⟨Z1836,Z5453,Z1836,Z1836⟩,⟨(R (R Z2769 u118 118) u125 125),(R u58 Z6641 58),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4264 u26 26) u96 96),Z7195,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4876 u76 76),(R Z7651 u28 28),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R (R Z5613 u42 42) u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u128 Z3245 128),Z6776,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4439 u96 96),Z7301,(R u71 Z368 71)⟩,⟨Z1392,Z5219,(R Z7749 u28 28),Z1392⟩,⟨Z2196,Z5734,Z2196,Z2196⟩,⟨Z3500,Z6855,Z3500,Z3500⟩⟩,⟨⟨Z632,Z4623,Z7438,Z632⟩,⟨Z1739,(R (R Z5371 u26 26) u60 60),Z7824,Z1739⟩,⟨(R (R Z2480 u46 46) u64 64),Z5844,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3739,Z6940,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4047 u76 76),Z7078,(R u65 Z28 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z4789 u26 26) u42 42) u76 76),(R (R Z7566 u82 82) u116 116),(R u84 Z1001 84)⟩,⟨(R Z1868 u116 116),Z5491,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2862,Z6718,Z2862,Z2862⟩⟩,⟨⟨Z288,(R (R Z4307 u26 26) u60 60),Z7227,Z288⟩,⟨Z1182,(R (R Z4899 u60 60) u76 76),Z7677,Z1182⟩,⟨Z2032,(R (R Z5640 u50 50) u96 96),Z2032,Z2032⟩,⟨Z3326,(R Z6794 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z436,(R Z4468 u96 96),Z7340,Z436⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5274 u42 42),(R Z7765 u28 28),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5763 u42 42),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3550,Z6871,Z3550,Z3550⟩⟩,⟨⟨Z679,Z4655,Z7455,Z679⟩,⟨Z1759,(R Z5390 u26 26),(R Z7840 u116 116),Z1759⟩,⟨(R u121 Z2544 121),(R Z5866 u60 60),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3793,(R Z6972 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4104,(R Z7133 u28 28),(R u1 Z44 1)⟩,⟨Z1044,(R Z4822 u76 76),Z7602,Z1044⟩,⟨Z1914,(R (R Z5511 u42 42) u96 96),Z1914,Z1914⟩,⟨(R (R Z2902 u54 54) u64 64),Z6741,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4350,Z7259,(R u7 Z309 7)⟩,⟨(R u121 Z1265 121),(R Z4984 u96 96),Z7712,(R u121 Z1265 121)⟩,⟨Z2059,(R (R Z5666 u42 42) u50 50),Z2059,Z2059⟩,⟨Z3385,(R Z6816 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z492 u76 76),Z4535,Z7367,(R Z492 u76 76)⟩,⟨Z1577,(R Z5315 u26 26),Z7782,Z1577⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5790 u50 50) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3615,Z6894,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4686 u50 50) u60 60),Z7475,(R u7 Z722 7)⟩,⟨Z1782,(R (R Z5407 u26 26) u50 50),Z1782,Z1782⟩,⟨(R (R Z2634 u49 49) u59 59),(R u58 Z6145 58),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,⟨Z3830,(R Z6996 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4224,Z7162,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1074,(R Z4842 u76 76),Z7627,Z1074⟩,⟨Z1951,(R Z5566 u50 50),Z1951,Z1951⟩,⟨(R u121 Z3055 121),Z6757,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4399 u50 50),Z7278,(R u7 Z336 7)⟩,⟨Z1358,Z5041,(R Z7733 u28 28),Z1358⟩,⟨Z2082,Z5699,Z2082,Z2082⟩,⟨Z3443,(R Z6839 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z553,(R Z4591 u107 107),Z7391,Z553⟩,⟨(R u1 Z1666 1),(R (R (R Z5346 u26 26) u50 50) u96 96),Z7799,(R u1 Z1666 1)⟩,⟨Z2435,(R (R Z5816 u60 60) u107 107),Z2435,Z2435⟩,⟨Z3668,Z6916,Z3668,Z3668⟩⟩,⟨⟨Z799,(R Z4714 u60 60),(R Z7505 u82 82),Z799⟩,⟨Z1820,(R Z5425 u50 50),Z1820,Z1820⟩,⟨(R (R Z2689 u20 20) u50 50),(R u58 (R Z6409 u28 28) 58),(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩,⟨(R Z3966 u60 60),Z7019,(R Z3966 u60 60),(R Z3966 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4022 u76 76),(R Z7051 u116 116),(R u1 Z16 1)⟩,⟨(R Z938 u20 20),(R Z4770 u76 76),(R Z7546 u82 82),(R Z938 u20 20)⟩,⟨Z1846,(R (R Z5464 u42 42) u107 107),Z1846,Z1846⟩,⟨Z2826,(R u58 Z6673 58),Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4274 u26 26) u42 42),(R Z7200 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z4883 u50 50) u76 76),Z7657,(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R (R (R Z5619 u50 50) u96 96) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z6782,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4447 u50 50) u96 96),(R Z7314 u82 82),(R u1 Z389 1)⟩,⟨(R u84 Z1429 84),Z5232,(R Z7753 u28 28),(R u84 Z1429 84)⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z5742 u50 50),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3506,Z6859,Z3506,Z3506⟩⟩,⟨⟨(R Z647 u79 79),Z4632,(R Z7442 u116 116),(R Z647 u79 79)⟩,⟨Z1744,(R (R (R Z5376 u26 26) u42 42) u50 50),(R Z7828 u116 116),Z1744⟩,⟨(R u128 Z2488 128),(R Z5852 u60 60),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3754,(R Z6952 u82 82),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4060 u26 26),Z7101,(R u65 Z32 65)⟩,⟨(R u84 (R Z1017 u82 82) 84),(R (R Z4794 u26 26) u76 76),Z7577,(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1879,(R Z5495 u50 50),Z1879,Z1879⟩,⟨Z2873,Z6723,Z2873,Z2873⟩⟩,⟨⟨Z292,(R Z4312 u26 26),Z7242,Z292⟩,⟨Z1202,(R Z4935 u60 60),(R Z7691 u28 28),Z1202⟩,⟨Z2038,(R (R Z5645 u60 60) u96 96),Z2038,Z2038⟩,⟨Z3351,(R Z6800 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z472,Z4486,Z7347,Z472⟩,⟨(R Z1499 u125 125),(R Z5286 u50 50),Z7769,(R Z1499 u125 125)⟩,⟨Z2295,(R Z5773 u42 42),Z2295,Z2295⟩,⟨Z3589,Z6875,Z3589,Z3589⟩⟩,⟨⟨(R Z700 u110 110),Z4663,(R Z7459 u116 116),(R Z700 u110 110)⟩,⟨Z1763,(R (R Z5395 u26 26) u60 60),(R Z7844 u116 116),Z1763⟩,⟨(R u121 Z2551 121),(R Z5871 u60 60),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3801,Z6978,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,Z7139,(R u65 Z65 65)⟩,⟨Z1051,(R (R Z4826 u76 76) u96 96),Z7606,Z1051⟩,⟨Z1922,(R Z5516 u96 96),Z1922,Z1922⟩,⟨(R u128 Z2924 128),Z6745,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4362 u60 60),(R Z7263 u116 116),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z4988 u96 96),Z7718,(R u121 Z1274 121)⟩,⟨Z2068,(R Z5671 u42 42),Z2068,Z2068⟩,⟨Z3412,Z6822,Z3412,Z3412⟩⟩,⟨⟨Z503,(R Z4546 u60 60),Z7377,Z503⟩,⟨Z1592,(R (R Z5321 u26 26) u50 50),Z7787,Z1592⟩,⟨Z2402,(R (R Z5796 u50 50) u107 107),Z2402,Z2402⟩,⟨Z3620,Z6901,Z3620,Z3620⟩⟩,⟨⟨Z769,(R Z4692 u50 50),Z7480,Z769⟩,⟨Z1791,(R Z5412 u26 26),Z1791,Z1791⟩,⟨Z2655,(R u58 Z6217 58),Z2655,Z2655⟩,⟨Z3868,Z7002,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4235,(R Z7168 u116 116),(R Z162 u20 20)⟩,⟨Z1079,(R Z4848 u76 76),(R Z7633 u28 28),Z1079⟩,⟨(R (R Z1971 u110 110) u118 118),Z5578,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u128 Z3103 128),Z6761,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u7 Z340 7),Z4407,Z7282,(R u7 Z340 7)⟩,⟨Z1370,(R Z5052 u60 60),(R Z7737 u28 28),Z1370⟩,⟨(R u121 Z2126 121),(R Z5703 u60 60),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3449,(R Z6843 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z561,(R Z4596 u107 107),(R Z7405 u82 82),Z561⟩,⟨(R u65 Z1694 65),(R Z5352 u26 26),Z7803,(R u65 Z1694 65)⟩,⟨(R Z2451 u79 79),(R Z5821 u60 60),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3677,Z6921,Z3677,Z3677⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z4724 u60 60),(R Z7513 u82 82),(R (R Z808 u79 79) u96 96)⟩,⟨Z1824,(R (R Z5433 u42 42) u96 96),Z1824,Z1824⟩,⟨Z2735,(R u58 Z6497 58),Z2735,Z2735⟩,⟨(R Z3983 u76 76),Z7023,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4028 u50 50) u76 76),Z7061,(R u65 Z20 65)⟩,⟨(R u84 Z944 84),(R Z4777 u76 76),(R (R Z7550 u82 82) u116 116),(R u84 Z944 84)⟩,⟨Z1853,(R (R Z5471 u42 42) u60 60),Z1853,Z1853⟩,⟨Z2836,(R (R u58 Z6701 58) u116 116),Z2836,Z2836⟩⟩,⟨⟨Z262,(R Z4282 u26 26),(R Z7209 u82 82),Z262⟩,⟨(R u71 Z1163 71),(R (R Z4887 u60 60) u76 76),Z7667,(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R (R Z5626 u50 50) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z6786,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4452 u96 96),Z7327,(R u65 Z418 65)⟩,⟨Z1461,(R Z5244 u96 96),(R (R Z7757 u28 28) u116 116),Z1461⟩,⟨Z2251,(R Z5752 u60 60),Z2251,Z2251⟩,⟨Z3522,Z6863,Z3522,Z3522⟩⟩,⟨⟨Z652,Z4640,(R Z7446 u28 28),Z652⟩,⟨Z1751,(R (R Z5381 u26 26) u42 42),(R Z7832 u116 116),Z1751⟩,⟨Z2498,(R Z5856 u50 50),Z2498,Z2498⟩,⟨Z3759,(R Z6958 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4072 u96 96),(R Z7116 u116 116),(R u1 Z36 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4799 u76 76),(R Z7592 u28 28),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1898,Z5500,Z1898,Z1898⟩,⟨Z2877,Z6727,Z2877,Z2877⟩⟩,⟨⟨Z296,(R Z4319 u96 96),(R Z7250 u28 28),Z296⟩,⟨(R u84 Z1209 84),(R (R Z4950 u26 26) u60 60),(R (R Z7695 u28 28) u116 116),(R u84 Z1209 84)⟩,⟨Z2047,(R Z5651 u96 96),Z2047,Z2047⟩,⟨Z3357,Z6807,Z3357,Z3357⟩⟩,⟨⟨Z484,Z4502,(R Z7353 u28 28),Z484⟩,⟨Z1556,(R Z5296 u60 60),Z7773,Z1556⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5780 u42 42),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3595,Z6880,Z3595,Z3595⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4670,Z7463,(R (R Z704 u94 94) u110 110)⟩,⟨Z1767,(R Z5399 u26 26),Z7850,Z1767⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R u58 Z6021 58) u116 116),(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,⟨Z3808,Z6983,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4199,Z7153,(R Z87 u82 82)⟩,⟨Z1058,(R (R Z4833 u76 76) u96 96),Z7615,Z1058⟩,⟨Z1928,Z5531,Z1928,Z1928⟩,⟨(R u121 Z2957 121),Z6749,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4368,Z7267,(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R (R Z5019 u42 42) u60 60),Z7722,(R u121 Z1280 121)⟩,⟨Z2073,(R Z5679 u107 107),Z2073,Z2073⟩,⟨Z3422,Z6828,Z3422,Z3422⟩⟩,⟨⟨Z519,(R (R Z4554 u42 42) u107 107),Z7382,Z519⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5331 u26 26) u107 107),Z7791,(R (R Z1604 u79 79) u96 96)⟩,⟨Z2412,(R Z5801 u107 107),Z2412,Z2412⟩,⟨Z3644,(R Z6907 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z774,Z4700,(R Z7484 u116 116),Z774⟩,⟨Z1803,(R Z5416 u26 26),Z1803,Z1803⟩,⟨Z2659,(R u58 Z6289 58),Z2659,Z2659⟩,⟨Z3882,(R Z7007 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4248 u60 60),Z7179,(R Z166 u20 20)⟩,⟨Z1105,(R (R (R Z4859 u42 42) u76 76) u107 107),Z7639,Z1105⟩,⟨Z1977,(R Z5586 u60 60),Z1977,Z1977⟩,⟨(R (R Z3121 u116 116) u122 122),Z6766,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4416 u60 60),Z7287,(R u7 Z344 7)⟩,⟨Z1378,(R (R Z5198 u26 26) u42 42),(R Z7741 u28 28),Z1378⟩,⟨Z2166,(R Z5707 u60 60),Z2166,Z2166⟩,⟨Z3458,(R Z6847 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z572 u28 28),(R Z4607 u107 107),Z7420,(R Z572 u28 28)⟩,⟨(R u65 Z1701 65),(R (R Z5357 u26 26) u50 50),(R Z7810 u116 116),(R u65 Z1701 65)⟩,⟨Z2459,(R Z5827 u50 50),Z2459,Z2459⟩,⟨Z3691,Z6927,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R Z4732 u60 60),(R (R Z7520 u82 82) u116 116),(R u1 Z823 1)⟩,⟨Z1828,(R (R Z5437 u50 50) u96 96),Z1828,Z1828⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),(R u58 (R Z6553 u28 28) 58),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩,⟨(R Z3995 u76 76),Z7031,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u76 76),Z7038,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z4745 u50 50) u76 76),(R (R (R Z7529 u28 28) u82 82) u116 116),(R u65 Z856 65)⟩,⟨Z1833,(R Z5442 u96 96),Z1833,Z1833⟩,⟨Z2764,(R (R u58 Z6593 58) u116 116),Z2764,Z2764⟩⟩,⟨⟨Z194,(R Z4256 u26 26),Z7191,Z194⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z4869 u76 76) u107 107),(R Z7647 u28 28),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R Z5605 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z6772,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4430 u42 42) u96 96),Z7295,(R u71 Z365 71)⟩,⟨Z1389,(R Z5209 u96 96),(R (R Z7746 u28 28) u116 116),Z1389⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5723 u60 60) u107 107),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3489,Z6852,Z3489,Z3489⟩⟩,⟨⟨Z623,(R Z4619 u107 107),(R Z7434 u28 28),Z623⟩,⟨Z1713,(R (R Z5363 u26 26) u42 42),(R Z7821 u116 116),Z1713⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5840 u50 50),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3735,(R Z6936 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4042 u60 60) u76 76),Z7073,(R u65 Z25 65)⟩,⟨(R u84 Z952 84),(R Z4783 u76 76),(R Z7556 u82 82),(R u84 Z952 84)⟩,⟨(R Z1865 u116 116),Z5487,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2855,Z6715,Z2855,Z2855⟩⟩,⟨⟨Z270,(R Z4298 u26 26),Z7223,Z270⟩,⟨(R u71 Z1172 71),(R (R Z4893 u50 50) u76 76),Z7674,(R u71 Z1172 71)⟩,⟨Z2024,(R Z5635 u96 96),Z2024,Z2024⟩,⟨Z3319,(R Z6791 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4462 u60 60) u96 96),Z7337,(R u65 Z428 65)⟩,⟨Z1485,(R Z5266 u60 60),(R Z7762 u28 28),Z1485⟩,⟨Z2285,(R (R (R Z5759 u42 42) u60 60) u107 107),Z2285,Z2285⟩,⟨Z3533,Z6868,Z3533,Z3533⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4651 u50 50),(R (R Z7451 u28 28) u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨Z1756,(R (R Z5387 u26 26) u107 107),Z7837,Z1756⟩,⟨(R u121 Z2538 121),(R Z5861 u50 50),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3784,Z6968,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4099 u50 50),(R Z7130 u28 28),(R u1 Z41 1)⟩,⟨Z1032,(R (R Z4811 u60 60) u76 76),Z7598,Z1032⟩,⟨Z1908,Z5507,Z1908,Z1908⟩,⟨Z2897,Z6735,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z305 7),Z4342,(R (R Z7255 u28 28) u116 116),(R u7 Z305 7)⟩,⟨Z1224,(R Z4966 u96 96),(R Z7703 u116 116),Z1224⟩,⟨Z2055,(R (R Z5663 u42 42) u107 107),Z2055,Z2055⟩,⟨Z3378,Z6813,Z3378,Z3378⟩⟩,⟨⟨(R Z489 u76 76),Z4527,Z7363,(R Z489 u76 76)⟩,⟨Z1563,(R Z5308 u60 60),Z7779,Z1563⟩,⟨Z2339,(R (R Z5786 u42 42) u60 60),Z2339,Z2339⟩,⟨Z3611,Z6885,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z716 7),(R Z4680 u50 50),Z7471,(R u7 Z716 7)⟩,⟨Z1776,(R (R Z5404 u26 26) u50 50),Z1776,Z1776⟩,⟨Z2620,(R u58 Z6077 58),Z2620,Z2620⟩,⟨Z3826,(R Z6992 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4211,Z7159,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R Z4838 u76 76),(R Z7621 u116 116),Z1070⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5550 u42 42),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3045 121),(R Z6754 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4391,Z7275,(R (R u71 Z333 71) u79 79)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5038,Z7729,(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2079,Z5692,Z2079,Z2079⟩,⟨Z3430,Z6834,Z3430,Z3430⟩⟩,⟨⟨Z548,(R (R Z4582 u42 42) u60 60),Z7387,Z548⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5343 u26 26) u96 96) u107 107),(R Z7796 u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2427,(R (R Z5812 u60 60) u107 107),Z2427,Z2427⟩,⟨Z3663,Z6912,Z3663,Z3663⟩⟩,⟨⟨Z780,Z4708,(R Z7495 u82 82),Z780⟩,⟨(R Z1817 u107 107),(R Z5422 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2664 u116 116),(R u58 Z6333 58),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z3895 u76 76),Z7016,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4014 u76 76) u107 107),Z7047,(R u1 Z13 1)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R (R Z4749 u60 60) u76 76),(R Z7536 u82 82),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1837,(R Z5454 u42 42),Z1837,Z1837⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R u58 Z6645 58) u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4266 u26 26),Z7196,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z4877 u50 50) u76 76),Z7653,(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),(R (R Z5614 u42 42) u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 Z3246 128),(R Z6777 u116 116),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4440 u96 96),Z7302,(R u71 Z369 71)⟩,⟨Z1393,(R Z5220 u60 60),(R Z7750 u28 28),Z1393⟩,⟨Z2198,(R Z5736 u60 60),Z2198,Z2198⟩,⟨Z3501,Z6856,Z3501,Z3501⟩⟩,⟨⟨Z635,(R Z4626 u50 50),Z7439,Z635⟩,⟨Z1740,(R (R (R Z5373 u26 26) u42 42) u107 107),(R Z7825 u116 116),Z1740⟩,⟨Z2485,Z5846,Z2485,Z2485⟩,⟨Z3741,Z6942,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4048 u76 76),Z7079,(R u65 Z29 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z4790 u26 26) u76 76) u107 107),(R Z7568 u28 28),(R u84 Z1002 84)⟩,⟨(R Z1869 u116 116),(R Z5492 u60 60),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2863,Z6719,Z2863,Z2863⟩⟩,⟨⟨Z289,(R (R Z4308 u26 26) u60 60),Z7229,Z289⟩,⟨Z1196,(R (R Z4901 u60 60) u76 76),Z7681,Z1196⟩,⟨Z2033,(R (R (R Z5641 u50 50) u60 60) u96 96),Z2033,Z2033⟩,⟨Z3333,(R Z6795 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z440,(R Z4474 u42 42),(R Z7341 u116 116),Z440⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5282 u107 107),(R (R Z7766 u28 28) u116 116),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5764 u42 42),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3572,(R Z6872 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z680,Z4656,Z7456,Z680⟩,⟨Z1760,(R (R Z5391 u26 26) u50 50),Z7841,Z1760⟩,⟨(R u121 Z2547 121),Z5867,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3794,Z6973,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4107,(R Z7134 u28 28),(R u1 Z45 1)⟩,⟨Z1046,(R Z4823 u76 76),(R Z7603 u116 116),Z1046⟩,⟨Z1919,(R (R Z5512 u96 96) u107 107),Z1919,Z1919⟩,⟨(R u128 Z2912 128),Z6742,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨(R u7 Z310 7),Z4352,Z7260,(R u7 Z310 7)⟩,⟨(R u121 Z1268 121),(R (R Z4985 u50 50) u96 96),Z7713,(R u121 Z1268 121)⟩,⟨Z2061,(R Z5668 u42 42),Z2061,Z2061⟩,⟨Z3386,Z6817,Z3386,Z3386⟩⟩,⟨⟨Z493,Z4536,Z7369,Z493⟩,⟨Z1578,(R (R Z5317 u26 26) u42 42),Z7783,Z1578⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5791 u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3617,Z6895,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4688 u50 50) u60 60),Z7476,(R u7 Z723 7)⟩,⟨Z1787,(R Z5408 u26 26),Z1787,Z1787⟩,⟨(R (R Z2635 u49 49) u59 59),(R u58 Z6173 58),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩,⟨Z3854,(R Z6998 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4227,Z7163,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,(R (R Z4843 u50 50) u76 76),(R Z7628 u116 116),Z1075⟩,⟨Z1954,Z5571,Z1954,Z1954⟩,⟨(R u121 Z3057 121),Z6758,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4400 u50 50),Z7279,(R u7 Z337 7)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5044 u50 50),(R Z7734 u28 28),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2115 121),(R Z5700 u60 60),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3445,(R Z6840 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z555,(R Z4592 u107 107),(R Z7393 u116 116),Z555⟩,⟨(R u1 Z1672 1),(R (R Z5347 u26 26) u96 96),Z7800,(R u1 Z1672 1)⟩,⟨Z2441,(R Z5817 u50 50),Z2441,Z2441⟩,⟨Z3670,(R Z6918 u82 82),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z4716 u60 60),(R Z7506 u82 82),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1821,Z5426,Z1821,Z1821⟩,⟨(R (R (R Z2690 u20 20) u50 50) u60 60),(R u58 Z6425 58),(R (R (R Z2690 u20 20) u50 50) u60 60),(R (R (R Z2690 u20 20) u50 50) u60 60)⟩,⟨(R Z3967 u60 60),(R Z7020 u116 116),(R Z3967 u60 60),(R Z3967 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4023 u76 76),Z7053,(R u1 Z17 1)⟩,⟨(R Z940 u20 20),(R (R Z4771 u76 76) u96 96),(R Z7547 u82 82),(R Z940 u20 20)⟩,⟨Z1848,(R Z5465 u42 42),Z1848,Z1848⟩,⟨Z2827,(R u58 Z6677 58),Z2827,Z2827⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4276 u26 26) u42 42),Z7201,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z4884 u76 76),(R Z7658 u116 116),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R (R Z5622 u96 96) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z6783 u28 28),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4448 u50 50) u96 96),Z7321,(R u1 Z392 1)⟩,⟨(R u84 Z1435 84),(R Z5233 u60 60),(R Z7754 u28 28),(R u84 Z1435 84)⟩,⟨Z2242,Z5744,Z2242,Z2242⟩,⟨Z3517,Z6860,Z3517,Z3517⟩⟩,⟨⟨(R Z649 u79 79),Z4635,Z7443,(R Z649 u79 79)⟩,⟨Z1746,(R (R Z5378 u26 26) u42 42),Z7829,Z1746⟩,⟨Z2489,(R Z5853 u50 50),Z2489,Z2489⟩,⟨Z3756,(R Z6953 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4064,(R Z7105 u116 116),(R u65 Z33 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R Z4796 u26 26) u76 76),Z7582,(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1893,(R Z5496 u50 50),Z1893,Z1893⟩,⟨Z2874,Z6724,Z2874,Z2874⟩⟩,⟨⟨Z293,Z4315,Z7244,Z293⟩,⟨(R Z1203 u20 20),(R (R Z4942 u26 26) u42 42),(R Z7692 u28 28),(R Z1203 u20 20)⟩,⟨Z2041,(R Z5646 u96 96),Z2041,Z2041⟩,⟨Z3352,(R Z6802 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z473,Z4494,Z7348,Z473⟩,⟨Z1553,(R Z5290 u60 60),Z7770,Z1553⟩,⟨Z2310,(R (R Z5775 u42 42) u50 50),Z2310,Z2310⟩,⟨Z3591,(R Z6876 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4664,Z7460,(R (R Z701 u94 94) u110 110)⟩,⟨Z1764,(R Z5396 u26 26),Z7845,Z1764⟩,⟨Z2556,(R Z5872 u60 60),Z2556,Z2556⟩,⟨Z3803,Z6979,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4120,Z7140,(R u65 Z66 65)⟩,⟨Z1053,(R (R (R Z4829 u76 76) u96 96) u107 107),Z7612,Z1053⟩,⟨Z1923,(R (R Z5519 u60 60) u96 96),Z1923,Z1923⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z6746 u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4364 u60 60),Z7264,(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R (R Z4989 u60 60) u96 96),Z7719,(R u121 Z1276 121)⟩,⟨Z2069,(R Z5672 u107 107),Z2069,Z2069⟩,⟨Z3413,Z6823,Z3413,Z3413⟩⟩,⟨⟨Z514,(R Z4548 u60 60),Z7378,Z514⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5324 u26 26),Z7788,(R (R Z1600 u79 79) u96 96)⟩,⟨Z2403,(R Z5797 u107 107),Z2403,Z2403⟩,⟨Z3633,(R Z6903 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z770,Z4695,(R Z7481 u116 116),Z770⟩,⟨Z1792,(R (R Z5413 u26 26) u60 60),Z1792,Z1792⟩,⟨Z2656,(R u58 Z6245 58),Z2656,Z2656⟩,⟨Z3875,Z7003,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z163,Z4236,(R Z7170 u116 116),Z163⟩,⟨Z1082,(R Z4852 u76 76),Z7634,Z1082⟩,⟨(R (R Z1974 u110 110) u118 118),Z5580,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u128 Z3104 128),(R Z6762 u116 116),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4408,Z7283,(R u7 Z341 7)⟩,⟨Z1372,(R Z5054 u60 60),(R Z7738 u28 28),Z1372⟩,⟨(R u121 Z2128 121),Z5704,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3451,(R Z6844 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z564,(R (R Z4600 u50 50) u107 107),(R Z7407 u82 82),Z564⟩,⟨(R u65 Z1695 65),(R (R Z5353 u26 26) u42 42),(R Z7806 u116 116),(R u65 Z1695 65)⟩,⟨(R (R Z2452 u79 79) u107 107),(R Z5824 u50 50),(R (R Z2452 u79 79) u107 107),(R (R Z2452 u79 79) u107 107)⟩,⟨Z3679,Z6923,Z3679,Z3679⟩⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z4727,(R Z7515 u82 82),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1825,(R (R Z5434 u96 96) u107 107),Z1825,Z1825⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R u58 Z6509 58),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,⟨(R (R Z3986 u26 26) u76 76),Z7024,(R (R Z3986 u26 26) u76 76),(R (R Z3986 u26 26) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u76 76),Z7062,(R u65 Z21 65)⟩,⟨(R u84 Z945 84),(R (R Z4778 u50 50) u76 76),(R Z7552 u82 82),(R u84 Z945 84)⟩,⟨Z1855,(R Z5472 u42 42),Z1855,Z1855⟩,⟨Z2848,(R u58 Z6705 58),Z2848,Z2848⟩⟩,⟨⟨Z265,(R Z4283 u26 26),(R Z7211 u82 82),Z265⟩,⟨(R u71 Z1165 71),(R Z4888 u76 76),Z7668,(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R (R Z5630 u60 60) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u128 (R u126 Z3304 126) 128),Z6787,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4455 u96 96),Z7329,(R u65 Z421 65)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R Z5245 u60 60) u96 96),(R Z7758 u28 28),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2260,(R (R Z5753 u42 42) u107 107),Z2260,Z2260⟩,⟨Z3524,Z6864,Z3524,Z3524⟩⟩,⟨⟨Z653,(R Z4642 u60 60),(R Z7447 u28 28),Z653⟩,⟨Z1752,(R (R Z5382 u26 26) u107 107),Z7833,Z1752⟩,⟨(R u128 Z2499 128),(R Z5857 u50 50),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3760,Z6959,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4079,Z7119,(R u1 Z37 1)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R Z4800 u76 76) u96 96),(R Z7593 u28 28),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1899,(R Z5501 u60 60),Z1899,Z1899⟩,⟨Z2878,Z6728,Z2878,Z2878⟩⟩,⟨⟨Z297,(R Z4320 u96 96),(R Z7251 u28 28),Z297⟩,⟨Z1212,Z4952,Z7698,Z1212⟩,⟨Z2051,(R (R Z5652 u60 60) u96 96),Z2051,Z2051⟩,⟨Z3359,Z6809,Z3359,Z3359⟩⟩,⟨⟨Z485,(R Z4506 u60 60),(R Z7356 u28 28),Z485⟩,⟨Z1557,Z5297,(R Z7774 u116 116),Z1557⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R Z5781 u42 42) u60 60),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3596,(R Z6881 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z707 7),Z4671,(R Z7466 u116 116),(R u7 Z707 7)⟩,⟨Z1768,(R Z5400 u26 26),(R Z7851 u116 116),Z1768⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R u58 Z6037 58),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨Z3809,Z6985,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z88,Z4200,Z7154,Z88⟩,⟨Z1060,(R (R Z4834 u76 76) u96 96),(R Z7616 u116 116),Z1060⟩,⟨Z1931,Z5539,Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R Z6750 u82 82),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4371 u96 96),(R Z7270 u116 116),(R u71 Z326 71)⟩,⟨Z1282,(R Z5022 u107 107),Z7723,Z1282⟩,⟨Z2074,Z5680,Z2074,Z2074⟩,⟨Z3424,Z6830,Z3424,Z3424⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4562 u42 42),Z7383,(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1605 u79 79),(R Z5333 u26 26),(R Z7792 u116 116),(R Z1605 u79 79)⟩,⟨Z2413,(R (R Z5804 u50 50) u107 107),Z2413,Z2413⟩,⟨Z3645,Z6908,Z3645,Z3645⟩⟩,⟨⟨Z775,(R Z4702 u60 60),Z7485,Z775⟩,⟨(R Z1813 u107 107),(R (R Z5417 u26 26) u60 60),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2660 u116 116),(R u58 (R Z6309 u28 28) 58),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3883,Z7008,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4251,Z7182,(R u84 Z179 84)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z4860 u42 42) u76 76),(R Z7641 u116 116),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R u7 Z1981 7),(R (R Z5592 u50 50) u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3211,Z6767,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z361 71),Z4419,(R Z7288 u116 116),(R u71 Z361 71)⟩,⟨Z1379,(R Z5201 u26 26),(R Z7742 u28 28),Z1379⟩,⟨Z2171,(R Z5709 u42 42),Z2171,Z2171⟩,⟨Z3469,Z6848,Z3469,Z3469⟩⟩,⟨⟨Z599,(R Z4611 u107 107),(R Z7424 u28 28),Z599⟩,⟨(R u65 Z1703 65),(R Z5359 u26 26),(R Z7813 u116 116),(R u65 Z1703 65)⟩,⟨Z2461,Z5831,Z2461,Z2461⟩,⟨Z3696,Z6929,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z849 65),(R Z4734 u76 76),(R (R Z7522 u28 28) u82 82),(R u65 Z849 65)⟩,⟨Z1829,(R Z5438 u96 96),Z1829,Z1829⟩,⟨(R (R Z2745 u49 49) u61 61),(R u58 (R Z6565 u28 28) 58),(R (R Z2745 u49 49) u61 61),(R (R Z2745 u49 49) u61 61)⟩,⟨(R Z3996 u76 76),(R Z7032 u116 116),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4004 u76 76),Z7041,(R u1 Z6 1)⟩,⟨(R Z859 u82 82),(R Z4746 u76 76),(R (R Z7530 u28 28) u82 82),(R Z859 u82 82)⟩,⟨Z1834,(R Z5448 u50 50),Z1834,Z1834⟩,⟨(R (R Z2766 u118 118) u125 125),(R u58 Z6597 58),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4262 u26 26) u96 96),(R Z7192 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z4874 u60 60) u76 76) u107 107),(R Z7649 u28 28),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R (R Z5606 u60 60) u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6773,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4434 u96 96) u107 107),Z7298,(R u71 Z366 71)⟩,⟨Z1390,(R Z5212 u42 42),(R Z7747 u28 28),Z1390⟩,⟨(R (R Z2188 u110 110) u122 122),Z5725,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3491,Z6853,Z3491,Z3491⟩⟩,⟨⟨Z625,(R Z4620 u107 107),Z7435,Z625⟩,⟨(R Z1735 u50 50),(R Z5366 u26 26),Z7822,(R Z1735 u50 50)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z5841 u50 50) u60 60),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3737,Z6937,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4044 u60 60) u76 76),Z7075,(R u65 Z26 65)⟩,⟨Z958,(R (R Z4787 u26 26) u76 76),(R Z7561 u82 82),Z958⟩,⟨Z1866,(R Z5488 u50 50),Z1866,Z1866⟩,⟨Z2856,Z6716,Z2856,Z2856⟩⟩,⟨⟨Z286,(R Z4303 u26 26),Z7224,Z286⟩,⟨(R u71 Z1174 71),(R Z4895 u76 76),Z7675,(R u71 Z1174 71)⟩,⟨Z2030,(R (R Z5636 u60 60) u96 96),Z2030,Z2030⟩,⟨Z3321,Z6792,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4464 u60 60) u96 96),Z7338,(R u65 Z430 65)⟩,⟨Z1487,(R (R Z5268 u42 42) u107 107),(R Z7763 u28 28),Z1487⟩,⟨(R Z2289 u107 107),(R (R Z5760 u42 42) u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3545,Z6869,Z3545,Z3545⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4652 u50 50),(R Z7452 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1757,(R (R (R Z5388 u26 26) u60 60) u107 107),(R Z7838 u116 116),Z1757⟩,⟨(R u121 Z2541 121),(R (R Z5862 u50 50) u60 60),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3787,(R Z6969 u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4102,(R Z7131 u28 28),(R u1 Z42 1)⟩,⟨Z1038,(R Z4812 u76 76),Z7599,Z1038⟩,⟨Z1909,(R Z5508 u60 60),Z1909,Z1909⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6738 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4343,(R Z7256 u28 28),(R u7 Z306 7)⟩,⟨(R u84 Z1227 84),Z4978,Z7705,(R u84 Z1227 84)⟩,⟨Z2056,(R Z5664 u42 42),Z2056,Z2056⟩,⟨Z3382,Z6814,Z3382,Z3382⟩⟩,⟨⟨(R Z490 u76 76),(R Z4531 u50 50),Z7364,(R Z490 u76 76)⟩,⟨Z1566,(R Z5310 u60 60),(R Z7780 u116 116),Z1566⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5787 u42 42),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3613,Z6889,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z719 7),(R Z4682 u50 50),(R Z7472 u116 116),(R u7 Z719 7)⟩,⟨Z1777,(R (R Z5405 u26 26) u50 50),Z1777,Z1777⟩,⟨Z2623,(R u58 Z6081 58),Z2623,Z2623⟩,⟨Z3827,(R Z6993 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4219 u107 107),Z7160,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,(R (R Z4839 u42 42) u76 76),Z7622,Z1072⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5556 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z6755,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,Z4392,(R Z7276 u116 116),Z334⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),Z5039,Z7731,(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z2080,(R (R Z5696 u50 50) u60 60),Z2080,Z2080⟩,⟨Z3434,Z6835,Z3434,Z3434⟩⟩,⟨⟨Z550,(R (R Z4584 u42 42) u60 60),Z7389,Z550⟩,⟨Z1659,(R (R Z5344 u26 26) u96 96),Z7797,Z1659⟩,⟨Z2429,(R (R Z5814 u60 60) u107 107),Z2429,Z2429⟩,⟨Z3665,Z6913,Z3665,Z3665⟩⟩,⟨⟨Z782,Z4711,(R (R Z7502 u28 28) u82 82),Z782⟩,⟨Z1818,Z5423,Z1818,Z1818⟩,⟨Z2665,(R (R u58 Z6341 58) u116 116),Z2665,Z2665⟩,⟨Z3947,Z7017,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4018 u76 76),Z7049,(R u1 Z14 1)⟩,⟨Z917,(R Z4750 u76 76),(R (R Z7537 u82 82) u116 116),Z917⟩,⟨Z1838,(R Z5458 u50 50),Z1838,Z1838⟩,⟨(R Z2771 u125 125),(R u58 Z6653 58),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4270 u26 26),Z7198,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z4881 u60 60) u76 76),Z7654,(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R (R (R Z5615 u42 42) u60 60) u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 Z3247 128),(R Z6779 u82 82),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4443 u96 96),(R Z7308 u82 82),(R u71 Z370 71)⟩,⟨(R u84 Z1422 84),Z5221,(R Z7751 u28 28),(R u84 Z1422 84)⟩,⟨Z2207,Z5737,Z2207,Z2207⟩,⟨Z3503,Z6857,Z3503,Z3503⟩⟩,⟨⟨Z644,(R Z4628 u50 50),Z7440,Z644⟩,⟨Z1741,(R (R Z5374 u26 26) u42 42),Z7826,Z1741⟩,⟨(R u128 Z2486 128),(R Z5850 u60 60),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3752,Z6945,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R Z7080 u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z1004 84),(R (R Z4792 u26 26) u76 76),Z7569,(R u84 Z1004 84)⟩,⟨(R Z1870 u116 116),Z5493,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2864,Z6720,Z2864,Z2864⟩⟩,⟨⟨Z290,(R Z4310 u26 26),Z7232,Z290⟩,⟨Z1197,(R Z4902 u76 76),(R Z7688 u28 28),Z1197⟩,⟨Z2035,(R (R Z5642 u50 50) u96 96),Z2035,Z2035⟩,⟨Z3335,(R Z6797 u82 82),Z3335,Z3335⟩⟩,⟨⟨(R Z462 u42 42),(R Z4478 u107 107),Z7342,(R Z462 u42 42)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5283 u60 60) u107 107),(R Z7767 u28 28),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5767 u42 42),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3574,Z6873,Z3574,Z3574⟩⟩,⟨⟨Z683,Z4659,Z7457,Z683⟩,⟨Z1761,(R Z5392 u26 26),(R Z7842 u116 116),Z1761⟩,⟨(R u121 Z2548 121),(R Z5868 u60 60),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3799,Z6975,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4111,(R (R Z7135 u28 28) u116 116),(R u65 Z62 65)⟩,⟨Z1047,(R (R Z4824 u60 60) u76 76),Z7604,Z1047⟩,⟨Z1920,(R Z5514 u96 96),Z1920,Z1920⟩,⟨(R u128 Z2913 128),Z6743,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u7 Z315 7),Z4355,Z7261,(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),(R Z4986 u96 96),Z7714,(R u121 Z1270 121)⟩,⟨Z2062,(R Z5669 u42 42),Z2062,Z2062⟩,⟨Z3388,Z6818,Z3388,Z3388⟩⟩,⟨⟨Z496,Z4539,Z7372,Z496⟩,⟨Z1579,(R Z5319 u26 26),Z7784,Z1579⟩,⟨(R Z2347 u125 125),(R Z5793 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3618,Z6897,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z725 7),(R Z4690 u50 50),(R Z7477 u116 116),(R u7 Z725 7)⟩,⟨Z1788,(R Z5409 u26 26),Z1788,Z1788⟩,⟨Z2651,(R u58 Z6197 58),Z2651,Z2651⟩,⟨Z3861,(R (R Z6999 u28 28) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,Z4228,(R Z7165 u116 116),Z141⟩,⟨Z1076,(R Z4846 u76 76),(R Z7630 u116 116),Z1076⟩,⟨Z1957,(R (R Z5575 u50 50) u60 60),Z1957,Z1957⟩,⟨(R u121 Z3059 121),Z6759,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4403,Z7280,(R u7 Z338 7)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5045 u50 50) u60 60),(R Z7735 u28 28),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2117 121),Z5701,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3446,(R Z6841 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z557,(R Z4594 u107 107),Z7396,Z557⟩,⟨(R u65 Z1689 65),(R (R Z5349 u26 26) u96 96),(R Z7801 u116 116),(R u65 Z1689 65)⟩,⟨(R (R Z2449 u79 79) u107 107),Z5818,(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,⟨Z3671,Z6919,Z3671,Z3671⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4719,(R Z7508 u82 82),(R (R Z806 u76 76) u79 79)⟩,⟨Z1822,(R Z5429 u60 60),Z1822,Z1822⟩,⟨(R (R Z2691 u20 20) u60 60),(R u58 Z6457 58),(R (R Z2691 u20 20) u60 60),(R (R Z2691 u20 20) u60 60)⟩,⟨(R Z3974 u76 76),Z7021,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4024 u76 76),Z7056,(R u1 Z18 1)⟩,⟨(R Z942 u20 20),(R (R Z4774 u42 42) u76 76),(R Z7548 u82 82),(R Z942 u20 20)⟩,⟨Z1849,(R Z5466 u42 42),Z1849,Z1849⟩,⟨Z2830,(R u58 Z6685 58),Z2830,Z2830⟩⟩,⟨⟨Z247,(R (R Z4278 u26 26) u107 107),(R Z7203 u82 82),Z247⟩,⟨(R u71 Z1158 71),(R Z4885 u76 76),Z7659,(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R (R (R Z5623 u60 60) u96 96) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z6784,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4450 u96 96),Z7323,(R u1 Z398 1)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5234,(R Z7755 u28 28),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2247,(R Z5750 u60 60),Z2247,Z2247⟩,⟨Z3519,(R Z6861 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z650,Z4636,(R Z7444 u28 28),Z650⟩,⟨Z1749,(R (R Z5379 u26 26) u42 42),(R Z7830 u116 116),Z1749⟩,⟨(R u128 Z2490 128),(R Z5854 u50 50),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3757,(R Z6955 u82 82),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4067,Z7109,(R u65 Z34 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R (R Z4797 u26 26) u60 60) u76 76),(R Z7588 u28 28),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1894,(R (R Z5497 u50 50) u60 60),Z1894,Z1894⟩,⟨Z2875,Z6725,Z2875,Z2875⟩⟩,⟨⟨Z294,Z4316,(R Z7248 u28 28),Z294⟩,⟨(R Z1205 u20 20),(R Z4945 u26 26),(R Z7693 u28 28),(R Z1205 u20 20)⟩,⟨Z2042,(R (R Z5648 u60 60) u96 96),Z2042,Z2042⟩,⟨Z3353,(R Z6803 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z476,Z4495,Z7350,Z476⟩,⟨Z1554,(R Z5292 u50 50),Z7771,Z1554⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z5777 u42 42) u50 50) u60 60),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3593,Z6878,Z3593,Z3593⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4666 u60 60),Z7461,(R (R Z702 u94 94) u110 110)⟩,⟨Z1765,(R (R Z5397 u26 26) u50 50),(R Z7846 u116 116),Z1765⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R u58 Z5993 58),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3805,(R Z6980 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4191 u26 26),Z7145,(R u65 Z68 65)⟩,⟨Z1054,(R (R Z4831 u76 76) u96 96),Z7613,Z1054⟩,⟨Z1924,Z5521,Z1924,Z1924⟩,⟨(R u121 Z2955 121),Z6747,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4366,Z7265,(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z4990 u96 96),Z7720,(R u121 Z1277 121)⟩,⟨Z2070,(R Z5673 u107 107),Z2070,Z2070⟩,⟨Z3415,Z6824,Z3415,Z3415⟩⟩,⟨⟨Z515,Z4551,Z7380,Z515⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5325 u26 26) u60 60),(R Z7789 u116 116),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2404,(R Z5799 u107 107),Z2404,Z2404⟩,⟨Z3641,Z6905,Z3641,Z3641⟩⟩,⟨⟨Z771,Z4696,Z7482,Z771⟩,⟨Z1794,(R Z5414 u26 26),Z1794,Z1794⟩,⟨Z2657,(R u58 Z6269 58),Z2657,Z2657⟩,⟨Z3880,Z7005,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4240,(R Z7172 u116 116),(R Z164 u20 20)⟩,⟨Z1088,(R Z4856 u76 76),Z7636,Z1088⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5584 u60 60),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3107,Z6763,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z342 7),Z4411,Z7284,(R u7 Z342 7)⟩,⟨Z1373,(R Z5056 u60 60),(R (R Z7739 u28 28) u116 116),Z1373⟩,⟨(R Z2131 u107 107),(R Z5705 u60 60),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3455,(R Z6845 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R Z569 u28 28),(R Z4602 u107 107),Z7417,(R Z569 u28 28)⟩,⟨(R u65 Z1698 65),(R (R Z5354 u26 26) u107 107),Z7808,(R u65 Z1698 65)⟩,⟨(R (R Z2453 u79 79) u107 107),(R Z5825 u50 50),(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3689,Z6925,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),Z4728,(R Z7516 u82 82),(R u1 Z814 1)⟩,⟨Z1826,(R Z5435 u96 96),Z1826,Z1826⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),(R u58 (R Z6545 u28 28) 58),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,⟨(R Z3990 u76 76),(R Z7025 u116 116),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4031 u76 76),Z7064,(R u65 Z22 65)⟩,⟨(R u84 Z947 84),(R Z4780 u76 76),(R Z7553 u82 82),(R u84 Z947 84)⟩,⟨Z1857,(R Z5478 u107 107),Z1857,Z1857⟩,⟨Z2849,(R (R u58 Z6709 58) u116 116),Z2849,Z2849⟩⟩,⟨⟨Z267,(R Z4286 u26 26),Z7218,Z267⟩,⟨(R u71 Z1167 71),(R (R Z4889 u50 50) u76 76),(R Z7671 u116 116),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R (R Z5632 u50 50) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u128 (R Z3315 u96 96) 128),Z6788,(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4456 u96 96),Z7332,(R u65 Z422 65)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z5246 u96 96),(R Z7759 u28 28),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2279,(R (R Z5754 u42 42) u107 107),Z2279,Z2279⟩,⟨Z3527,Z6865,Z3527,Z3527⟩⟩,⟨⟨Z654,(R Z4644 u60 60),(R Z7448 u28 28),Z654⟩,⟨Z1753,(R (R Z5383 u26 26) u107 107),Z7834,Z1753⟩,⟨(R u128 Z2500 128),(R (R Z5858 u50 50) u60 60),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3762,Z6962,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4087 u107 107),Z7122,(R u1 Z38 1)⟩,⟨Z1023,(R Z4801 u76 76),(R Z7594 u28 28),Z1023⟩,⟨Z1902,Z5502,Z1902,Z1902⟩,⟨Z2884,Z6731,Z2884,Z2884⟩⟩,⟨⟨Z298,Z4322,(R Z7252 u28 28),Z298⟩,⟨(R u84 Z1215 84),(R Z4953 u96 96),Z7699,(R u84 Z1215 84)⟩,⟨Z2052,(R Z5653 u42 42),Z2052,Z2052⟩,⟨Z3372,Z6810,Z3372,Z3372⟩⟩,⟨⟨Z486,Z4510,(R Z7357 u28 28),Z486⟩,⟨Z1558,(R (R Z5301 u50 50) u60 60),Z7776,Z1558⟩,⟨(R (R Z2321 u41 41) u61 61),(R Z5782 u42 42),(R (R Z2321 u41 41) u61 61),(R (R Z2321 u41 41) u61 61)⟩,⟨Z3608,Z6882,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z710 7),(R Z4675 u50 50),Z7468,(R u7 Z710 7)⟩,⟨Z1770,(R (R Z5401 u26 26) u60 60),(R Z7852 u116 116),Z1770⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R u58 Z6041 58),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩,⟨Z3821,Z6986,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4203 u96 96),Z7155,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1062,(R (R Z4835 u76 76) u96 96),Z7618,Z1062⟩,⟨Z1937,(R Z5540 u60 60),Z1937,Z1937⟩,⟨(R u121 Z2962 121),Z6751,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4372 u96 96),Z7272,(R u71 Z328 71)⟩,⟨Z1317,(R (R Z5027 u60 60) u107 107),(R Z7725 u116 116),Z1317⟩,⟨Z2075,(R Z5685 u60 60),Z2075,Z2075⟩,⟨Z3425,Z6831,Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4567 u42 42) u50 50),Z7384,(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1614,(R (R Z5338 u26 26) u60 60),Z7793,Z1614⟩,⟨Z2415,(R (R (R Z5805 u50 50) u60 60) u107 107),Z2415,Z2415⟩,⟨Z3647,Z6909,Z3647,Z3647⟩⟩,⟨⟨Z776,(R Z4703 u60 60),(R Z7486 u116 116),Z776⟩,⟨Z1814,(R Z5418 u96 96),Z1814,Z1814⟩,⟨(R Z2661 u116 116),(R u58 Z6313 58),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3884,Z7009,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4252,Z7185,(R u84 Z183 84)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z4861 u42 42) u76 76),Z7642,(R (R Z1125 u82 82) u118 118)⟩,⟨(R u7 Z1984 7),(R (R Z5596 u60 60) u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3231,Z6768,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z362 71),Z4420,Z7289,(R u71 Z362 71)⟩,⟨Z1381,(R (R Z5202 u26 26) u50 50),(R Z7743 u28 28),Z1381⟩,⟨Z2177,(R Z5710 u42 42),Z2177,Z2177⟩,⟨Z3470,Z6849,Z3470,Z3470⟩⟩,⟨⟨Z609,(R (R Z4614 u60 60) u107 107),Z7425,Z609⟩,⟨(R u65 Z1704 65),(R Z5360 u26 26),(R Z7815 u116 116),(R u65 Z1704 65)⟩,⟨Z2463,Z5836,Z2463,Z2463⟩,⟨Z3719,(R Z6930 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4735 u26 26) u76 76),(R (R Z7525 u28 28) u82 82),(R u65 Z851 65)⟩,⟨Z1830,(R Z5439 u96 96),Z1830,Z1830⟩,⟨Z2757,(R u58 Z6577 58),Z2757,Z2757⟩,⟨(R (R Z3998 u76 76) u96 96),Z7035,(R (R Z3998 u76 76) u96 96),(R (R Z3998 u76 76) u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36501 ok36501)
