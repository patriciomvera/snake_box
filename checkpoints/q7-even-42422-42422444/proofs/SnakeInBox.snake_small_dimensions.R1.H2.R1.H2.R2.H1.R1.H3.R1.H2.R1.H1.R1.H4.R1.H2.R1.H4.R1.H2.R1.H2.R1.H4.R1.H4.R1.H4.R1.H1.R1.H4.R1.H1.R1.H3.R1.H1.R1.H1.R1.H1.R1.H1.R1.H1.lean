import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33446 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064887177270) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 9150539922645040398388) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 1117015860944126048) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023635) (lf 138004682096710) (lf 2023635) (lf 2023635))) (node (node (lf 1269899) (lf 1116978479696379932) (lf 1269899) (lf 1269899)) (node (lf 12148170915) (lf 1035927977370370102) (lf 12148170915) (lf 12148170915)) (node (lf 14430150867) (lf 1130507969470382092) (lf 14430150867) (lf 14430150867)) (node (lf 3252619) (lf 7231817308207136849932) (lf 3252619) (lf 3252619))) (node (node (lf 117110136316053) (lf 119856968843354) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414164371814629418) (lf 9150539929242110165056) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853205) (lf 137999044771866) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 738675007189975066) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 9150395803058917769260) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 1026932872743518284) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808365639) (lf 1130517867088445482) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162463) (lf 882802289893998640) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335431) (lf 105562176995392) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 1116991671688364084) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 136347495825514) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 5460866824533992112136) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 954863186761908278) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002839869819446395028) (lf 1035933474257109050) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1130494775867523092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293453) (lf 855760900920426508) (lf 3293453) (lf 3293453))) (node (node (lf 101165338624136) (lf 136349643374704) (lf 101165338624136) (lf 101165338624136)) (node (lf 1432179870104240182) (lf 9150593972437638709312) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 69825364418639) (lf 16844898336) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391803) (lf 96762929217568) (lf 3391803) (lf 3391803))) (node (node (lf 55528894341157) (lf 9150449846254446313516) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736546106405347394) (lf 1026937270790029396) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16711983305) (lf 1130517867491098672) (lf 16711983305) (lf 16711983305)) (node (lf 3441003) (lf 882809986475393086) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483200005) (lf 1117012563684425818) (lf 2483200005) (lf 2483200005)) (node (lf 11879702695) (lf 8043645207327418089526) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 1130494775062216712) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264353848) (lf 882780298453483528) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1695903) (lf 10201579578) (lf 1695903) (lf 1695903)) (node (lf 1107986675685277862) (lf 117656200593466) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 135254830145746) (lf 1130534358286712852) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293463) (lf 6789149498030877360148) (lf 3293463) (lf 3293463))) (node (node (lf 711654513434574986) (lf 85769423634460) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592289) (lf 9150503904843137646664) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 134701180829732) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 6789167522324991524902) (lf 3227975) (lf 3227975))) (node (node (lf 125905692565637) (lf 1026915280557473836) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101424440460528091144) (lf 981902374967394390) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129856929871) (lf 138001058037816) (lf 62129856929871) (lf 62129856929871)) (node (lf 3187075) (lf 114355115524166) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 136347495825419) (lf 1122313) (lf 1122313)) (node (lf 1369155863667154988) (lf 954863184077553718) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 123709085573325) (lf 1130517864806744072) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438225983) (lf 6124985642184786214924) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 112160387498060) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 136347495825466) (lf 12416639129) (lf 12416639129)) (node (lf 12691900407449987498056) (lf 138002668584982) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178789) (lf 855777391849848854) (lf 3178789) (lf 3178789))) (node (node (lf 846763051944411276) (lf 963856090620674076) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235326147) (lf 9150611991234194735176) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 1130511269750145062) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 91265371258918) (lf 3375445) (lf 3375445))) (node (node (lf 11879637129) (lf 819754096684089396) (lf 11879637129) (lf 11879637129)) (node (lf 99740291233317385788735498) (lf 9150593986731289870426) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210993) (lf 134703328313412) (lf 7584210993) (lf 7584210993)) (lf 1116978478823964700)))) (node (node (node (node (lf 155659) (lf 105557411708939) (lf 155659) (lf 155659)) (node (lf 10994736881380184383498) (lf 981883682330198068) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 114912724082829) (lf 1035953266137808996) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056371) (lf 138002265997386) (lf 2056371) (lf 2056371))) (node (node (lf 42334217805837) (lf 963864888458526764) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 1116992771199942710) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1130514566540247052) (lf 14698602707) (lf 14698602707)) (node (lf 3350935) (lf 882782497342226444) (lf 3350935) (lf 3350935))) (node (node (lf 6641530511650192507012) (lf 123155503775840) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953559221) (lf 963875881829974080) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 137999715434528) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 6789167515727921758234) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 819749697698054188) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 112158642667596) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 1103512761998884906) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3309923) (lf 8191210153817619808312) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1335443) (lf 116557561593940) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 900819985864540214) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 1103458883646619656) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 74771488489480) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187979) (lf 100065759543350) (lf 1187979) (lf 1187979)) (node (lf 34638441930791) (lf 105561572507706) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 1103483073708097556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244303) (lf 6051225691885624573972) (lf 3244303) (lf 3244303))) (node (node (lf 12349284488) (lf 7084324429206577840156) (lf 12349284488) (lf 12349284488)) (node (lf 106115691372719) (lf 1026926276613275712) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195735) (lf 138003608223776) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522875) (lf 882809985133166624) (lf 3522875) (lf 3522875))) (node (node (lf 11611185315) (lf 900814491930394668) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 1035944470044786772) (lf 1646665) (lf 1646665)) (node (lf 136354878750920) (lf 1103512762401538096) (lf 136354878750920) (lf 136354878750920)) (node (lf 3482023) (lf 1071961172301365310) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 1117015862219309152) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 864791191127326774) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434569) (lf 1130500272620437512) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056413) (lf 8781532959386884407304) (lf 2056413) (lf 2056413))) (node (node (lf 11879456909) (lf 1116998270905679936) (lf 11879456909) (lf 11879456909)) (node (lf 35737953558581) (lf 119854284357690) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348821) (lf 137999715434518) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 792714904183635988) (lf 3244315) (lf 3244315))) (node (node (lf 981871590588432522) (lf 8265006121918684200988) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389105) (lf 954873079682203720) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338081) (lf 1130517866685792292) (lf 6510338081) (lf 6510338081)) (node (lf 3457353) (lf 7231952430489609371686) (lf 3457353) (lf 3457353))) (node (node (lf 161635054706722) (lf 9150620983040286703660) (lf 161635054706722) (lf 161635054706722)) (node (lf 114912455598217) (lf 1008923972731666518) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324327) (lf 1130534360702631992) (lf 69826438324327) (lf 69826438324327)) (lf 85772108652572))) (node (node (node (lf 17717329929) (lf 9329164400) (lf 17717329929) (lf 17717329929)) (node (lf 12953460909) (lf 963870383332311094) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556881) (lf 1103512759717183496) (lf 123709085556881) (lf 123709085556881)) (node (lf 1040449) (lf 7010429357724455305228) (lf 1040449) (lf 1040449))) (node (node (lf 945853788618653843) (lf 1035944472729141332) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 106115288703129) (lf 8043681241621995257920) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297154224275482) (lf 1130493676758532122) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 101160975794198) (lf 3227943) (lf 3227943))) (node (node (lf 8117414155484147122316) (lf 1008892086894460956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 1035937873914544200) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 134701315194918) (lf 15369789603) (lf 15369789603)) (node (lf 3490133) (lf 828755795830571050) (lf 3490133) (lf 3490133))) (node (node (lf 1368201) (lf 8265006135112823734324) (lf 1368201) (lf 1368201)) (node (lf 981897982156300482) (lf 1035947769519194202) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974899) (lf 1130517868833275972) (lf 974899) (lf 974899)) (lf 94567328989228)))) (node (node (node (node (lf 548883) (lf 9329000506) (lf 548883) (lf 548883)) (node (lf 783720904639398026) (lf 1026919678603984948) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724033677) (lf 125352782200932) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056518695862450) (lf 138002668650576) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887797121271134789642) (lf 900818891721736244) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1387139475112869924) (lf 1116992771602710582) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1744981) (lf 1130525561656688652) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 7453232280287582666764) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957683957892) (lf 125354527031396) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 981890278997311552) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 134701985955872) (lf 14832738461) (lf 14832738461)) (node (lf 3473717) (lf 828746999737548826) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 900814488306401324) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 963886876006727764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 1103486374122078256) (lf 16040911015) (lf 16040911015)) (node (lf 3506533) (lf 882806687940509752) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1089541) (lf 1008923973604081750) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 1035927976698921014) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 134699301388296) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 747672310840082440) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 105563317338170) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 954875276826345530) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 1103489670777962516) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178773) (lf 8781343814799604269076) (lf 3178773) (lf 3178773))) (node (node (lf 50029725442067) (lf 8043600157037493141532) (lf 50029725442067) (lf 50029725442067)) (node (lf 105565935550622) (lf 1035933475868033088) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025162911) (lf 1103478676735262756) (lf 123710025162911) (lf 123710025162911)) (node (lf 3350935) (lf 6789149506826970382372) (lf 3350935) (lf 3350935))) (node (node (lf 12148121765) (lf 8265105209906579554348) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852103) (lf 1117009263874359380) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630361895557480490) (lf 1103489673193881656) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3473779) (lf 936856480001867844) (lf 3473779) (lf 3473779)))) (node (node (node (lf 11074117765) (lf 125353654730852) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 900819988549009462) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192781) (lf 1130507969201946632) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007229) (lf 1071931485487415304) (lf 2007229) (lf 2007229))) (node (node (lf 14027202705) (lf 963880281621315656) (lf 14027202705) (lf 14027202705)) (node (lf 1405158271937331252) (lf 123153758814266) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526963769431) (lf 138000520839190) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490077) (lf 882786896731209748) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 864776898818342940) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 8265105225299742343240) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101313244) (lf 1130534359360454692) (lf 15101313244) (lf 15101313244)) (node (lf 3342667) (lf 828753596807315494) (lf 3342667) (lf 3342667))) (node (node (lf 12282355879) (lf 94566456623148) (lf 12282355879) (lf 12282355879)) (node (lf 50033081294923) (lf 9150621006130030886998) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503584177088541540430) (lf 138001460543550) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 10201686122))) (node (node (node (lf 13490135177) (lf 774704908015599644) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 981884782781349942) (lf 1466419) (lf 1466419)) (node (lf 941365585509941392) (lf 137998104707084) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 925793) (lf 7674512144379207122956) (lf 925793) (lf 925793))) (node (node (lf 10182981046450943836164) (lf 981902376712224854) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136901614280857) (lf 900825487046672448) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610245066907) (lf 1130500273828397082) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 1071961172301299734) (lf 3162411) (lf 3162411))) (node (node (lf 14966841503) (lf 1035913683316555804) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 109959619412040) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542244) (lf 1130500274902138922) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227993) (lf 93464394514474) (lf 3227993) (lf 3227993))) (node (node (lf 12416491657) (lf 9150449850652492824628) (lf 12416491657) (lf 12416491657)) (node (lf 981896882577490058) (lf 119855224062042) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1666396739890462770) (lf 1130534361507938372) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98965375549492)))) (node (node (node (node (lf 1204357) (lf 105560230330379) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 9150620987438333214772) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 126452293779558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007221) (lf 134705073340504) (lf 2007221) (lf 2007221))) (node (node (lf 112711552835717) (lf 98966247915572) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447573) (lf 963875879145439290) (lf 103916265447573) (lf 103916265447573)) (node (lf 1531272257522515988) (lf 134700106776596) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178765) (lf 7453313345080875483148) (lf 3178765) (lf 3178765))) (node (node (lf 152837887811602) (lf 126454038659174) (lf 152837887811602) (lf 152837887811602)) (node (lf 35738356244535) (lf 8412724209487914467392) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701911) (lf 134702925594656) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178809) (lf 855768597501820954) (lf 3178809) (lf 3178809))) (node (node (lf 1351717) (lf 94566456180780) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 1008922871877861460) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504023753) (lf 134701986136112) (lf 15504023753) (lf 15504023753)) (node (lf 3424615) (lf 936849883469054008) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630585349) (lf 1008926172627337306) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 100064014319670) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966989007) (lf 137997836353544) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 8781478916191355863048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 125354526933050) (lf 1302663) (lf 1302663)) (node (lf 135802505339063) (lf 116556688949306) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 1130514567077117972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 882786895388737556) (lf 3162391) (lf 3162391))) (node (node (lf 10404368996933625331722) (lf 864776894657544220) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 35738356228145) (lf 1116998268758130752) (lf 35738356228145) (lf 35738356228145)) (node (lf 1008928926708908190) (lf 1103486373316771876) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227973) (lf 7231979450987862016036) (lf 3227973) (lf 3227973))) (node (node (lf 15369412773) (lf 963864886713696300) (lf 15369412773) (lf 15369412773)) (node (lf 44535120437257) (lf 1117009264277127252) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307430383788) (lf 1130514569493037112) (lf 130307430383788) (lf 130307430383788)) (node (lf 3375481) (lf 936856480538820676) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 9329049706) (lf 13221798021) (lf 13221798021)) (node (lf 167130062790700) (lf 8043699250522946633782) (lf 167130062790700) (lf 167130062790700)) (node (lf 12396716473473078771788) (lf 137997836664840) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1126034063100707004) (lf 666609712141336588) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1812127763) (lf 1117002668952191048) (lf 1812127763) (lf 1812127763)) (node (lf 12416639157) (lf 126452293746746) (lf 12416639157) (lf 12416639157)) (node (lf 66526426865737) (lf 138001460477974) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244321) (lf 90162369658902) (lf 3244321) (lf 3244321))) (node (node (lf 86322065875085) (lf 9150503880653881835548) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 1008916275210747976) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 1103483074916057126) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 8191210143922015158310) (lf 3211601) (lf 3211601))) (node (node (lf 12416508069) (lf 8486322028001467220020) (lf 12416508069) (lf 12416508069)) (node (lf 58829979607107) (lf 1117010363386036310) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040706222) (lf 134702925807678) (lf 16040706222) (lf 16040706222)) (lf 10201686142))) (node (node (node (lf 221195) (lf 1008892088639291420) (lf 221195) (lf 221195)) (node (lf 3557187603) (lf 1026920778115612726) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 1130494775330652172) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 76967961608204) (lf 3187075) (lf 3187075))) (node (node (lf 99516339658901) (lf 117657945636950) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622809) (lf 7896161332227578953792) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029609626) (lf 1130511268944838682) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309867) (lf 738675003700281370) (lf 3309867) (lf 3309867))) (node (node (lf 158336117121052) (lf 85770363551772) (lf 158336117121052) (lf 158336117121052)) (node (lf 117111747289283) (lf 8043744298613848326220) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789637) (lf 1130511270018580522) (lf 15369789637) (lf 15369789637)) (node (lf 3391835) (lf 855780690921766960) (lf 3391835) (lf 3391835))) (node (node (lf 1515697) (lf 900818889976905780) (lf 1515697) (lf 1515697)) (node (lf 44535388921869) (lf 1026943868799320160) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 16442392646) (lf 2007251) (lf 2007251)) (lf 963870385144250422))))) (node (node (node (node (node (lf 155653) (lf 1116992772475125814) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 954862085505450036) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 1117015860944175200) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 1103496271471706186) (lf 2023603) (lf 2023603))) (node (node (lf 1400971) (lf 85772108546076) (lf 1400971) (lf 1400971)) (node (lf 12148170899) (lf 9150620988537844842550) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 1103489670241091596) (lf 14698586323) (lf 14698586323)) (node (lf 3285391) (lf 738667307118886924) (lf 3285391) (lf 3285391))) (node (node (lf 117108525670533) (lf 1117012564556841050) (lf 117108525670533) (lf 117108525670533)) (node (lf 1414164371814629402) (lf 954868682575216704) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853197) (lf 1130525562596212762) (lf 14832853197) (lf 14832853197)) (node (lf 3211569) (lf 6272640667264605274138) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 819749694074175532) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 9150611993433217990732) (lf 117111478853765) (lf 117111478853765)) (node (lf 65428391780423) (lf 134701583630378) (lf 65428391780423) (lf 65428391780423)) (node (lf 3277151) (lf 96762929397808) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597575) (lf 105561572507659) (lf 1597575) (lf 1597575)) (node (lf 1351106279510458404) (lf 98964503134260) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465227) (lf 8456634474) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 6789068426640514777096) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980976582794) (lf 963870386016665654) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9002857884217955877012) (lf 105560230330426) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1130496974890811412) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326221) (lf 8781505939988143390732) (lf 3326221) (lf 3326221))) (node (node (lf 10268868744) (lf 10201579632) (lf 10268868744) (lf 10268868744)) (node (lf 1432213955031851066) (lf 1008911878103760960) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 12913288357932669026382) (lf 138002265882656) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3440955) (lf 101159767834656) (lf 3440955) (lf 3440955))) (node (node (lf 55528894275589) (lf 864785694911365164) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736550504451858498) (lf 9150611997831264501844) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 2040037) (lf 134701986283568) (lf 2040037) (lf 2040037)) (node (lf 3457387) (lf 8781532989073698357310) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630683653) (lf 119855828156506) (lf 4630683653) (lf 4630683653)) (node (lf 12819243183) (lf 8265006136212335362102) (lf 12819243183) (lf 12819243183)) (node (lf 1071978771065200842) (lf 1103475376321282056) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 136905708437688) (lf 7674728314962298044424) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1695919) (lf 954868684320047168) (lf 1695919) (lf 1695919)) (node (lf 1107989974287311014) (lf 1008926169741606970) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16510542034) (lf 137999044263958) (lf 16510542034) (lf 16510542034)) (node (lf 3326231) (lf 747678907909849108) (lf 3326231) (lf 3326231))) (node (node (lf 8043492070650799079562) (lf 85770363158556) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35737953509409) (lf 918844283602698312) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332690018337) (lf 137999715713060) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 7010528451209908797478) (lf 3260743) (lf 3260743))) (node (node (lf 8412526040113556504708) (lf 1026915281496997932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460469257547055112) (lf 1008923971389489238) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 69826572574823) (lf 1103503966845255736) (lf 69826572574823) (lf 69826572574823)) (node (lf 3219847) (lf 999913472794427462) (lf 3219847) (lf 3219847)))) (node (node (node (lf 17716813828) (lf 136348770959472) (lf 17716813828) (lf 17716813828)) (node (lf 11879702701) (lf 9150539923744552026166) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573321) (lf 134699301928968) (lf 123709085573321) (lf 123709085573321)) (node (lf 1040505) (lf 6272559594774731063308) (lf 1040505) (lf 1040505))) (node (node (lf 14161191059) (lf 963886878691082324) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 8456634426) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 138003608223766) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 828759092217905174) (lf 3195173) (lf 3195173))) (node (node (lf 990878240020267148) (lf 981870489130188828) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235375299) (lf 1026930674659786824) (lf 15235375299) (lf 15235375299)) (node (lf 106993846205060452603936802) (lf 137999849930790) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3391829) (lf 792726998811541546) (lf 3391829) (lf 3391829))) (node (node (lf 1450151) (lf 98963160514612) (lf 1450151) (lf 1450151)) (node (lf 120410416455883) (lf 1008926171754922074) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856716849) (lf 138001863196740) (lf 62129856716849) (lf 62129856716849)) (lf 85771236130844)))) (node (node (node (node (lf 286731) (lf 119856096297018) (lf 286731) (lf 286731)) (node (lf 10994736881380117200906) (lf 1008905280094470196) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 121509793849541) (lf 1035953267077333092) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859795) (lf 1130525565817438282) (lf 1859795) (lf 1859795))) (node (node (lf 9887652997285959254020) (lf 1026915283241828396) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638579237) (lf 100064014712886) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134419) (lf 1103496267310956556) (lf 14430134419) (lf 14430134419)) (node (lf 3449251) (lf 7231862344203410636812) (lf 3449251) (lf 3449251))) (node (node (lf 7822122132367603810436) (lf 1117015863091724384) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953559213) (lf 8265123235300205346880) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 134701314785312) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 7010528444612839030810) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 9150404810258172526636) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167502018) (lf 1117004866230616140) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400238163494748198) (lf 1130534359763107882) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 8781505964177399201848) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 1117009265149542484) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 954863182198292534) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1130480481410842632) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 6789149491433807593480) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187975) (lf 100065759592502) (lf 1187975) (lf 1187975)) (node (lf 34638441930775) (lf 981894675969933370) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269653250196) (lf 1130504671472320532) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260687) (lf 6272586620770541846548) (lf 3260687) (lf 3260687))) (node (node (lf 101165338624136) (lf 7379472334386467536924) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115691372703) (lf 1035933474525855808) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195727) (lf 138004682096672) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211583) (lf 104458302767136) (lf 3211583) (lf 3211583))) (node (node (lf 12148056227) (lf 954857686519414828) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 9150621005030519259220) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 1130534360165761072) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 909831584239665214) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074084997) (lf 123154631475296) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 864791191529979958) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192783) (lf 1103483072902791176) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056381) (lf 936823494653034504) (lf 2056381) (lf 2056381))) (node (node (lf 14026940557) (lf 105563317846080) (lf 14026940557) (lf 14026940557)) (node (lf 66524279136309) (lf 119855223881786) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106603593) (lf 137999849668630) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277083) (lf 7674674278363839266836) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 864776897476165660) (lf 1286173) (lf 1286173)) (node (lf 869299194305118384) (lf 9150539933640156676168) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 53332287299617) (lf 134701180977188) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490121) (lf 828753595599355942) (lf 3490121) (lf 3490121))) (node (node (lf 161635054829607) (lf 94565517049900) (lf 161635054829607) (lf 161635054829607)) (node (lf 13490495625) (lf 1026938370301657174) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324303) (lf 1103489673596534846) (lf 69826438324303) (lf 69826438324303)) (lf 94568201674796))) (node (node (node (lf 10268778629) (lf 136348502573176) (lf 10268778629) (lf 10268778629)) (node (lf 106114751766673) (lf 9150548930943806783542) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 1130534357481406472) (lf 123709085524113) (lf 123709085524113)) (node (lf 991345) (lf 7231790286609372577804) (lf 991345) (lf 991345))) (node (node (lf 1220629) (lf 116558434009172) (lf 1220629) (lf 1220629)) (node (lf 136902151184565) (lf 8265042170506912530496) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558295504352788506) (lf 1130494776270176282) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 1071957873766367254) (lf 3260711) (lf 3260711))) (node (node (lf 990895282651824268) (lf 1026906484464451612) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 55530505183301) (lf 109958679838792) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 137999850078246) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 855777393594843178) (lf 3539285) (lf 3539285))) (node (node (lf 12416589989) (lf 8486367063997741006900) (lf 12416589989) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 119854284488794) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 134703328460868) (lf 811091) (lf 811091)) (lf 94567329038380)))) (node (node (node (node (lf 548899) (lf 9329049658) (lf 548899) (lf 548899)) (node (lf 95669055742090) (lf 1026919679543509044) (lf 95669055742090) (lf 95669055742090)) (node (lf 121510062301325) (lf 1117018060370149476) (lf 121510062301325) (lf 121510062301325)) (node (lf 2040053) (lf 1130525566220091472) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 963869286505037876) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387139475112869908) (lf 900825483422728250) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48933972369477) (lf 1130534357749841932) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260681) (lf 765688908372852748) (lf 3260681) (lf 3260681))) (node (node (lf 7822230220957885309060) (lf 1117018062114979940) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992669) (lf 981890279399964736) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 138000520839200) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 8191183115727181119514) (lf 3506485) (lf 3506485))) (node (node (lf 12013887651) (lf 963864884029112364) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 9150548947436481200212) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407143526567) (lf 1130507971886301232) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539301) (lf 936849882932101176) (lf 3539301) (lf 3539301)))) (node (node (node (lf 872488965) (lf 1035945568885194763) (lf 872488965) (lf 872488965)) (node (lf 6936768500368374268044) (lf 100062672142390) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 137997836271624) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 7231952413996934955016) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302667) (lf 116558433779770) (lf 1302667) (lf 1302667)) (node (lf 93696104730989123407855654) (lf 981896874993221690) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775720983) (lf 134700107087892) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 738671705165398036) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 819740901202378780) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935485086) (lf 105560633327680) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708973774) (lf 1130500274499485732) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3547567) (lf 765702102512386084) (lf 3547567) (lf 3547567))) (node (node (lf 11611185285) (lf 963864885371519020) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453641) (lf 116556689129556) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676941) (lf 134702523007032) (lf 15906676941) (lf 15906676941)) (node (lf 3506547) (lf 107758045675588) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221601413) (lf 126450951569419) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959783715651750) (lf 900819989488533558) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62128917192777) (lf 1103489669972656136) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941725) (lf 936823495189987336) (lf 1941725) (lf 1941725))) (node (node (lf 1204243) (lf 1008916277895102536) (lf 1204243) (lf 1204243)) (node (lf 11511308769138242404404) (lf 125352782102586) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 66526426882121) (lf 134702522892310) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522845) (lf 81369766608916) (lf 3522845) (lf 3522845))) (node (node (lf 18143888187405) (lf 8043681221830785957916) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115490054320) (lf 963880278936961096) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709958095056) (lf 1130496976098770982) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391821) (lf 8191183122324250886182) (lf 3391821) (lf 3391821))) (node (node (lf 15503646887) (lf 1116987274044571692) (lf 15503646887) (lf 15503646887)) (node (lf 50032947060803) (lf 1035945570495938646) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040902862) (lf 1103492972131467326) (lf 16040902862) (lf 16040902862)) (lf 10201653360))) (node (node (node (lf 7379382255801213173892) (lf 864776900563173404) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3691421747) (lf 1008906379606097974) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322190992) (lf 1130488178260787212) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 925761) (lf 666609716570521612) (lf 925761) (lf 925761))) (node (node (lf 117108257235091) (lf 1008923974476496982) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526425) (lf 7822338327135587500096) (lf 12953526425) (lf 12953526425)) (node (lf 122610245001371) (lf 1130504671874973722) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 107756837699606) (lf 3195179) (lf 3195179))) (node (node (lf 122058542669978) (lf 1035913683719208988) (lf 122058542669978) (lf 122058542669978)) (node (lf 97926681115943860034904130) (lf 1117002667207360584) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1603336999258325028) (lf 1103483075184492586) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277145) (lf 828759093157494832) (lf 3277145) (lf 3277145))) (node (node (lf 1515685) (lf 864790092957876276) (lf 1515685) (lf 1515685)) (node (lf 981897982089117834) (lf 1117012562812010586) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023669) (lf 138002265882694) (lf 2023669) (lf 2023669)) (lf 1116991672963498036)))) (node (node (node (node (lf 1335429) (lf 105562176880704) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 1035926878798266420) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 1117019159479058534) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023543) (lf 134706147213400) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 98966247964724) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915996881045) (lf 981890277923356730) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531270608053633044) (lf 137998641659924) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195149) (lf 828739303156154380) (lf 3195149) (lf 3195149))) (node (node (lf 1252047979033059346) (lf 1117019161626607718) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 69823350956091) (lf 8486511185782886891584) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909938767) (lf 138001460477984) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277113) (lf 1071941381092065306) (lf 3277113) (lf 3277113))) (node (node (lf 29140078338083) (lf 8043645201829859950636) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630151028807) (lf 1008922872280514644) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892581) (lf 138000521019440) (lf 1892581) (lf 1892581)) (node (lf 3457383) (lf 1071957873766629432) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409392645) (lf 1035947767908483083) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 7379562420672666271798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040730831) (lf 1103472077786349576) (lf 16040730831) (lf 16040730831)) (node (lf 16577650871) (lf 7231979435594699227144) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433735) (lf 10201415738) (lf 1433735) (lf 1433735)) (node (lf 855785096552530086) (lf 981902372551442490) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 103367511432038939215151126) (lf 1130517865612050452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 1071938082556870676) (lf 3211543) (lf 3211543))) (node (node (lf 10404369013426366930954) (lf 900805692213379100) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 35738356228129) (lf 105561572900928) (lf 35738356228129) (lf 35738356228129)) (node (lf 1008928926440472734) (lf 1130507971080994852) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342661) (lf 855774095059959844) (lf 3342661) (lf 3342661))) (node (node (lf 15369281669) (lf 981879285223211052) (lf 15369281669) (lf 15369281669)) (node (lf 48933166948361) (lf 8486484176279750525014) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 1103496270263746616) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 8191291225207982391364) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7231862348606289805445) (lf 136348770959466) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 167133284016172) (lf 918834387058524214) (lf 167133284016172) (lf 167133284016172)) (node (lf 12396716473473078771784) (lf 1103492968507588616) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8523800671) (lf 5682263784414951669772) (lf 8523800671) (lf 8523800671))) (node (node (lf 3422773267) (lf 109961364357192) (lf 3422773267) (lf 3422773267)) (node (lf 12953526455) (lf 7517061178) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769417) (lf 138001863180310) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 96760244731926) (lf 3277089) (lf 3277089))) (node (node (lf 103914386186389) (lf 963856089278496796) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033746499) (lf 9150593976835685220424) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 1130504672680280102) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 8781505954281794551846) (lf 3244369) (lf 3244369))) (node (node (lf 11208532105) (lf 819754095341912116) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 117656200806486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 138001460691006) (lf 131407076245678) (lf 131407076245678)) (lf 819740903416971292))) (node (node (node (lf 352267) (lf 1026906487148806172) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 9150611981338590085174) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1130496974353940492) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 6051225687487578062860) (lf 3195139) (lf 3195139))) (node (node (lf 117108525703317) (lf 1117010365533585494) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638576115739) (lf 8043735284817523802176) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224362949183415074970) (lf 137999044624410) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326251) (lf 765696601867157530) (lf 3326251) (lf 3326251))) (node (node (lf 1297089473536073756) (lf 1116978477548830748) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 125907840311491) (lf 9150548943038434689100) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369543845) (lf 138000118366250) (lf 15369543845) (lf 15369543845)) (node (lf 3440987) (lf 855780692129726512) (lf 3440987) (lf 3440987))) (node (node (lf 1450121) (lf 9150503893848021368884) (lf 1450121) (lf 1450121)) (node (lf 42336231399437) (lf 1035951067114553440) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 16845045830) (lf 2007219) (lf 2007219)) (lf 981884783653765174))))) (node (node (node (node (node (lf 286725) (lf 100064014286859) (lf 286725) (lf 286725)) (node (lf 10994520700901422022666) (lf 963869283820683316) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 121510062301387) (lf 123153758945376) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056419) (lf 1130517869235929162) (lf 2056419) (lf 2056419))) (node (node (lf 1663115) (lf 810742501127651372) (lf 1663115) (lf 1663115)) (node (lf 12282388643) (lf 1035927978309894198) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 134699570216972) (lf 14295916739) (lf 14295916739)) (node (lf 3293443) (lf 765688905285763084) (lf 3293443) (lf 3293443))) (node (node (lf 117110136348821) (lf 119856969007194) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371814563866) (lf 8043744292016778559552) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853149) (lf 1130534358689366042) (lf 14832853149) (lf 14832853149)) (node (lf 3244337) (lf 6789149501329412243482) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 7084369473998944649260) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 1035940072937799756) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 138000118513706) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 855785088968278072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 105562445430848) (lf 1204363) (lf 1204363)) (node (lf 1351106279510458380) (lf 1116991672091082804) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5436465223) (lf 136347898544234) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 666607516339306504) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046286980775231620) (lf 1008906382290452534) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002857885867424645268) (lf 105560632983610) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 1103478675661520916) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162383) (lf 8781532961585907662860) (lf 3162383) (lf 3162383))) (node (node (lf 12349284500) (lf 136349643423864) (lf 12349284500) (lf 12349284500)) (node (lf 1432213955031851062) (lf 1026926275673751616) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 12913288357932668993614) (lf 138002668584992) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3473723) (lf 101160975794208) (lf 3473723) (lf 3473723))) (node (node (lf 10773132750418740527108) (lf 900814490990870572) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736550504854519879) (lf 1026937271729553492) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1876169) (lf 138000521166896) (lf 1876169) (lf 1876169)) (node (lf 3285391) (lf 936853181466984510) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 119856096591962) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 8412580088802280210486) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 1130496974085505032) (lf 1712209) (lf 1712209)) (node (lf 2056411) (lf 882780299661443080) (lf 2056411) (lf 2056411))) (node (node (lf 7600842271574581133446) (lf 981890282084319296) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107989974220161190) (lf 1035947767908483130) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16510599383) (lf 16441933846) (lf 16510599383) (lf 16510599383)) (node (lf 3162395) (lf 6789167512429386874900) (lf 3162395) (lf 3162395))) (node (node (lf 981871590655615114) (lf 7379562406379015110684) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362543153) (lf 7896161336625625464904) (lf 4362543153) (lf 4362543153)) (node (lf 6510338129) (lf 1130514568150859812) (lf 6510338129) (lf 6510338129)) (node (lf 3293511) (lf 6789194543922755797030) (lf 3293511) (lf 3293511))) (node (node (lf 1368103) (lf 1035922479409578028) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039078920) (lf 1008923971792142422) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 62129856897103) (lf 1130525564609478712) (lf 62129856897103) (lf 62129856897103)) (node (lf 3416479) (lf 122052099637318) (lf 3416479) (lf 3416479)))) (node (node (node (lf 145140366778372) (lf 9060728944) (lf 145140366778372) (lf 145140366778372)) (node (lf 106114751783085) (lf 954863185017077814) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085556937) (lf 1103503963624030216) (lf 123709085556937) (lf 123709085556937)) (node (lf 1040497) (lf 6493920523659648335884) (lf 1040497) (lf 1040497))) (node (node (lf 12013756563) (lf 1008922874964869204) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297241) (lf 136347898544186) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909905947) (lf 138004682096662) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 855780690384781334) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651873428) (lf 1008892085954936860) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 1035937872572366920) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1130514568285077542) (lf 15504023779) (lf 15504023779)) (node (lf 3424597) (lf 7010591503803715354666) (lf 3424597) (lf 3424597))) (node (node (lf 12416508041) (lf 7527136372163099492404) (lf 12416508041) (lf 12416508041)) (node (lf 120410282221763) (lf 1035947768177016922) (lf 120410282221763) (lf 120410282221763)) (node (lf 7583965233) (lf 1130514570298343492) (lf 7583965233) (lf 7583965233)) (lf 819749699509993516)))) (node (node (node (node (lf 548875) (lf 9060565050) (lf 548875) (lf 548875)) (node (lf 783720904639398026) (lf 9150593965840568942644) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713566560397) (lf 125352782151780) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 1130534361910591562) (lf 1859763) (lf 1859763))) (node (node (lf 9887797112474035109892) (lf 94568201453612) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 29140480991253) (lf 1116992771199991862) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 1130517865075179532) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 738667310608580620) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957885309074) (lf 123155503890528) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953559197) (lf 8412697187890150195264) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 137999849668640) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 8191120065332397817882) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 819749698637578284) (lf 12013838499) (lf 12013838499)) (node (lf 7822338331541218279556) (lf 8265105231896812109908) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911075) (lf 1103483075587145776) (lf 16040911075) (lf 16040911075)) (node (lf 3391845) (lf 882806686732550200) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 981902375571374166) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 981884780365168694) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1103463281693196296) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7231871349203642138632) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302673) (lf 1116992773347541046) (lf 1302673) (lf 1302673)) (node (lf 31339772698647) (lf 109958679560250) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1103486372243030036) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 6789095454835348815892) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 7895981168451274506268) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 1035933474928508992) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195679) (lf 1130494776941264932) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244351) (lf 104459510726688) (lf 3244351) (lf 3244351))) (node (node (lf 15369281699) (lf 9150539918246993887276) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964805) (lf 1035944470984310868) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630363545429098570) (lf 1103486374658949176) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391859) (lf 936853182003937342) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221568645) (lf 125353654616164) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 9150449851752004452406) (lf 12819226791) (lf 12819226791)) (node (lf 53331750395977) (lf 1130504670667014152) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007277) (lf 74772696842248) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 918844285347528776) (lf 11879456905) (lf 11879456905)) (node (lf 66524816023607) (lf 123152819290170) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882133) (lf 138000118136854) (lf 66526426882133) (lf 66526426882133)) (node (lf 3375389) (lf 828743701202665492) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236565) (lf 864776897878818844) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624304824) (lf 954873080621727816) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510288929) (lf 1130525563267301412) (lf 6510288929) (lf 6510288929)) (node (lf 3162443) (lf 7453313359374526644262) (lf 3162443) (lf 3162443))) (node (node (lf 1324114369164140578) (lf 94566456573996) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14027399305) (lf 1035945569153761366) (lf 14027399305) (lf 14027399305)) (node (lf 69826438291535) (lf 1130511271360757822) (lf 69826438291535) (lf 69826438291535)) (lf 10201686074))) (node (node (node (lf 13490004101) (lf 136347898544139) (lf 13490004101) (lf 13490004101)) (node (lf 12953460881) (lf 963870384271835190) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229322191048) (lf 1103463281961631756) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 991329) (lf 666609715362562060) (lf 991329) (lf 991329))) (node (node (lf 46732801187861) (lf 1117009266021957716) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 900825486107148352) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350219) (lf 1130496975293464602) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 104458302767126) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 9150611967044938924060) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 109959619362888) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 1130525563401519142) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359063) (lf 8781505956480817807402) (lf 3359063) (lf 3359063))) (node (node (lf 11879620745) (lf 864790091615698996) (lf 11879620745) (lf 11879620745)) (node (lf 927853687049044106) (lf 119855224012890) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 138001863344196) (lf 811059) (lf 811059)) (lf 1116987274916986924)))) (node (node (node (node (lf 9518817198302440800260) (lf 136348770959418) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 94569476931722) (lf 1035926877456089140) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323533) (lf 126451354255462) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007269) (lf 1103512764549021776) (lf 2007269) (lf 2007269))) (node (node (lf 112711552868493) (lf 1026919681288339508) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387137825643986964) (lf 918839882200645690) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972254741) (lf 137998641578004) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 792710506137124876) (lf 3293449) (lf 3293449))) (node (node (lf 47832446984211) (lf 125354527146084) (lf 47832446984211) (lf 47832446984211)) (node (lf 864795044384964764) (lf 9150566950839874437184) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 53332690034775) (lf 134702522892320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 8781478926086960513050) (lf 3522869) (lf 3522869))) (node (node (lf 15235113123) (lf 981879282807029804) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 963886876946251860) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941351) (lf 1103489672657010736) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359079) (lf 101160975908920) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1409359877) (lf 117657073172566) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 100063074795574) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449862223) (lf 1130488177992351752) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 828737102924939272) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 117657945423930) (lf 1433739) (lf 1433739)) (node (lf 105015777091763) (lf 112157300195386) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106488855) (lf 137998641971220) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 765693303332274196) (lf 3227925) (lf 3227925))) (node (node (lf 50031738707987) (lf 819740901605031964) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015575691422) (lf 1116998268758081600) (lf 105015575691422) (lf 105015575691422)) (node (lf 8265145767599913156766) (lf 1103483074781839396) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3178821) (lf 792723700276658212) (lf 3178821) (lf 3178821))) (node (node (lf 15369347237) (lf 963864885774172204) (lf 15369347237) (lf 15369347237)) (node (lf 48933166964745) (lf 1117009263874408532) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 138001057890360) (lf 15906676909) (lf 15906676909)) (node (lf 3539315) (lf 999906875724578884) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074183301) (lf 126452897923174) (lf 11074183301) (lf 11074183301)) (node (lf 1450033) (lf 7822338321638029361206) (lf 1450033) (lf 1450033)) (node (lf 12396644407632502292552) (lf 1130511267736879112) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1941693) (lf 8191291192222633558024) (lf 1941693) (lf 1941693))) (node (node (lf 1543675923) (lf 1026930676404617288) (lf 1543675923) (lf 1543675923)) (node (lf 1405189058732695606) (lf 126450951569466) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 53332287332425) (lf 138001057775638) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178785) (lf 936830092259754004) (lf 3178785) (lf 3178785))) (node (node (lf 1279039888305635348) (lf 900805694897848348) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1597507) (lf 9150548940839411433544) (lf 1597507) (lf 1597507)) (node (lf 15101313232) (lf 1103478676869480486) (lf 15101313232) (lf 15101313232)) (node (lf 3457357) (lf 8781478932684030279718) (lf 3457357) (lf 3457357))) (node (node (lf 8486322024707295297670) (lf 7527091336166825705524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 1117010363385987158) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902830) (lf 1130514569895690302) (lf 16040902830) (lf 16040902830)) (lf 136349643530360))) (node (node (node (lf 1138699) (lf 900805697582202908) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 9150593966940080570422) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322158224) (lf 137998104789004) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 794689) (lf 8191020978444014092300) (lf 794689) (lf 794689))) (node (node (lf 117108525670547) (lf 1035945572240769110) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 8265060184905422045248) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 1103486372645683226) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244331) (lf 5906153494) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293661) (lf 1035913684658733084) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926090784102505085681668) (lf 954875278705459276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603336999258325028) (lf 1130504672948715562) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342681) (lf 828759094365454384) (lf 3342681) (lf 3342681))) (node (node (lf 1351817) (lf 8265042163909842763828) (lf 1351817) (lf 1351817)) (node (lf 1679437) (lf 1026943867859796064) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 134704133701702) (lf 2056437) (lf 2056437)) (lf 864791188308672523)))) (node (node (node (node (lf 1597573) (lf 105560632983563) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 98963563561012) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 126452293828710) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523817079) (lf 138004682096728) (lf 8523817079) (lf 8523817079))) (node (node (lf 6346382602072256233604) (lf 1116991673835913268) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857885867424759972) (lf 1008911876090232890) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531272257522401300) (lf 1103472078591655956) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244301) (lf 8781478918390379118604) (lf 3244301) (lf 3244301))) (node (node (lf 152837888065559) (lf 126454038773862) (lf 152837888065559) (lf 152837888065559)) (node (lf 69823350956087) (lf 1008911876761583680) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451415) (lf 134703328296992) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309881) (lf 828753594659684384) (lf 3309881) (lf 3309881))) (node (node (lf 55528894275619) (lf 864785693569187884) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 9150593983432754987092) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040039) (lf 1130514568956166192) (lf 2040039) (lf 2040039)) (node (lf 3359083) (lf 882809985267433534) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483134469) (lf 119856096428122) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 7527136373262611120182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 1130493675550572552) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 855758700689211400) (lf 2039929) (lf 2039929))) (node (node (lf 1695879) (lf 10201464890) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925158) (lf 1008923970718318650) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830145746) (lf 134700107235348) (lf 135254830145746) (lf 135254830145746)) (node (lf 3227927) (lf 6789140490831622602772) (lf 3227927) (lf 3227927))) (node (node (lf 10404369013426299748362) (lf 918820090991296540) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 35738356162593) (lf 1116998269160849472) (lf 35738356162593) (lf 35738356162593)) (node (lf 1004422578034032798) (lf 1103489671851704356) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162439) (lf 882795691616272420) (lf 3162439) (lf 3162439))) (node (node (lf 99517413499013) (lf 1008900882047959084) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 981902374027870294) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 1130517868027969592) (lf 62129856929895) (lf 62129856929895)) (node (lf 3449251) (lf 999906875724726340) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122439) (lf 9329164394) (lf 1122439) (lf 1122439)) (node (lf 1369155863667154988) (lf 9150503894947532996662) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12396716473473078755400) (lf 1130514566271811592) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 8523735103) (lf 666609712812425228) (lf 8523735103) (lf 8523735103))) (node (node (lf 5570256915) (lf 954875281389813836) (lf 5570256915) (lf 5570256915)) (node (lf 106115288719513) (lf 136347495776314) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210438565960) (lf 16844898326) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293473) (lf 828753594659684374) (lf 3293473) (lf 3293473))) (node (node (lf 103914386137229) (lf 963856089681149980) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 1008916276150272072) (lf 13624713411) (lf 13624713411)) (node (lf 7181475939) (lf 1103486373450989606) (lf 7181475939) (lf 7181475939)) (node (lf 3260753) (lf 882796791127900198) (lf 3260753) (lf 3260753))) (node (node (lf 1368229) (lf 819754095744565300) (lf 1368229) (lf 1368229)) (node (lf 99740291179273090748661770) (lf 1117010363788755030) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407076245678) (lf 1130525565012131902) (lf 131407076245678) (lf 131407076245678)) (lf 85771235967004))) (node (node (node (lf 614411) (lf 1035913686403563548) (lf 614411) (lf 614411)) (node (lf 3959840787) (lf 1026920779055136822) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 1130500272888872972) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 6272586616372495335436) (lf 3219847) (lf 3219847))) (node (node (lf 99516071190661) (lf 117657945751638) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576050203) (lf 8265096213702441074752) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956382669815962) (lf 1130514567479771162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3457325) (lf 828746997589868570) (lf 3457325) (lf 3457325))) (node (node (lf 158336117375009) (lf 85770363600924) (lf 158336117375009) (lf 158336117375009)) (node (lf 125908377182403) (lf 981896877409255500) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 1130514568553513002) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490139) (lf 8781505959779352690736) (lf 3490139) (lf 3490139))) (node (node (lf 1515657) (lf 918833288486420532) (lf 1515657) (lf 1515657)) (node (lf 44535388872717) (lf 1035951068054077536) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 138003608223814) (lf 2056439) (lf 2056439)) (lf 1008906381418037302))))) (node (node (node (node (node (lf 548869) (lf 100064887291958) (lf 548869) (lf 548869)) (node (lf 10994736873683535806474) (lf 963869284760207412) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306155323595) (lf 1117015861346893920) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056403) (lf 134703731114058) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 954857689203769388) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 100063075188790) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 137998105100300) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 828739301008474124) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283269) (lf 1035951069798908000) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414162721943142426) (lf 963875880890449984) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 134701180551200) (lf 15101305045) (lf 15101305045)) (node (lf 3260721) (lf 8191102050933888303130) (lf 3260721) (lf 3260721))) (node (node (lf 3422871587) (lf 819749697295401004) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289221) (lf 1117004865827897420) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012121219142) (lf 1130525563669954602) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3514795) (lf 855785090176237624) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 112159515082828) (lf 1335435) (lf 1335435)) (node (lf 1351104630041640972) (lf 864791188308705334) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6376005711) (lf 136347898544240) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 666607517547266056) (lf 8523800663) (lf 8523800663))) (node (node (lf 18120032266) (lf 1026920780799967286) (lf 18120032266) (lf 18120032266)) (node (lf 1499191) (lf 1116998268757737530) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 1130500273425743892) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211535) (lf 1071933684510670860) (lf 3211535) (lf 3211535))) (node (node (lf 101165338624136) (lf 774704901707366428) (lf 101165338624136) (lf 101165338624136)) (node (lf 1432213954964701238) (lf 9150611986836148224064) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 12913288357382577635406) (lf 16442392608) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3506491) (lf 1071957873766367264) (lf 3506491) (lf 3506491))) (node (node (lf 10773348923200854310916) (lf 9150485875051465343020) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736550504854511682) (lf 1035944469642133588) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2040009) (lf 1130525564072607792) (lf 2040009) (lf 2040009)) (node (lf 3309935) (lf 104459510792254) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9463472261) (lf 123154631360608) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 8486367065097252634678) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 1103478674856214536) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056429) (lf 8191237149027105013768) (lf 2056429) (lf 2056429))) (node (node (lf 9731940489) (lf 105563317731392) (lf 9731940489) (lf 9731940489)) (node (lf 1515577) (lf 119853881704506) (lf 1515577) (lf 1515577)) (node (lf 135254830145746) (lf 16844587030) (lf 135254830145746) (lf 135254830145746)) (node (lf 3195163) (lf 6789194534027151147028) (lf 3195163) (lf 3195163))) (node (node (lf 981870491076804746) (lf 8043645193033766928412) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362477601) (lf 8265096218100487585864) (lf 4362477601) (lf 4362477601)) (node (lf 53332689952801) (lf 1103496268921569316) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342663) (lf 7010591501604692099110) (lf 3342663) (lf 3342663))) (node (node (lf 161631833481250) (lf 1035922479812231212) (lf 161631833481250) (lf 161631833481250)) (node (lf 14027399365) (lf 9150593984532266614870) (lf 14027399365) (lf 14027399365)) (node (lf 69826572574799) (lf 1103512762938409016) (lf 69826572574799) (lf 69826572574799)) (node (lf 3383707) (lf 130849266401350) (lf 3383707) (lf 3383707)))) (node (node (node (lf 145140366778372) (lf 8456634379) (lf 145140366778372) (lf 145140366778372)) (node (lf 12953460911) (lf 8043744286519220420662) (lf 12953460911) (lf 12953460911)) (node (lf 114912724066449) (lf 1130525561388253192) (lf 114912724066449) (lf 114912724066449)) (node (lf 1040481) (lf 6789068428839538032652) (lf 1040481) (lf 1040481))) (node (node (lf 14161240211) (lf 1026937273474383956) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 7822320312737077985344) (lf 12953526453) (lf 12953526453)) (node (lf 52232909840411) (lf 137999044313114) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 855785088431357974) (lf 3211559) (lf 3211559))) (node (node (lf 990895282651873420) (lf 9150593952646429409308) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55530236715075) (lf 1035937872975020104) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789635) (lf 1130517866820010022) (lf 15369789635) (lf 15369789635)) (node (lf 3473749) (lf 7231952432688632627242) (lf 3473749) (lf 3473749))) (node (node (lf 1515687) (lf 7822284277342989189172) (lf 1515687) (lf 1515687)) (node (lf 120410416439491) (lf 1035947768579670106) (lf 120410416439491) (lf 120410416439491)) (node (lf 974931) (lf 1103496271069052996) (lf 974931) (lf 974931)) (lf 1035922481624170540)))) (node (node (node (node (lf 286739) (lf 7114014731) (lf 286739) (lf 286739)) (node (lf 95669055742114) (lf 1008905281033994292) (lf 95669055742114) (lf 95669055742114)) (node (lf 121510062301381) (lf 1117018059967430756) (lf 121510062301381) (lf 121510062301381)) (node (lf 1728691) (lf 134704133767248) (lf 1728691) (lf 1728691))) (node (node (lf 9887797121270128132100) (lf 94568201568300) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 100064014762038) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 134699570364428) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 6789149493632830849036) (lf 3211529) (lf 3211529))) (node (node (lf 7822230218758660702340) (lf 1035953268822163556) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058221) (lf 8486484164185122619456) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 138000118136864) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 8781415875692177211418) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 864785690750566444) (lf 15235063971) (lf 15235063971)) (node (lf 8412634141899923931268) (lf 963886875604074580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577847527) (lf 1130504673351368752) (lf 16577847527) (lf 16577847527)) (node (lf 3457381) (lf 7674728341350577111096) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7158066364012550996100) (lf 1008923970718318603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 1026920777309962294) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 1130484879457419272) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 747672309632122888) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433745) (lf 100065759707190) (lf 1433745) (lf 1433745)) (node (lf 65424767508503) (lf 109959619084346) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587159) (lf 1130507970007253012) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326223) (lf 7231817312605183361044) (lf 3326223) (lf 3326223))) (node (node (lf 32437539397651) (lf 774704905331245084) (lf 32437539397651) (lf 32437539397651)) (node (lf 105565935550638) (lf 9150620994035402981440) (lf 105565935550638) (lf 105565935550638)) (node (lf 123710025162959) (lf 1130496975964553252) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277119) (lf 130849266253856) (lf 3277119) (lf 3277119))) (node (node (lf 99517413499043) (lf 8043744281021662281772) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 116555749605460) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545429098538) (lf 1130507972423172152) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3424627) (lf 1071961172301512766) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000375941) (lf 1117018061242564708) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 864791192469504054) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418185) (lf 1103486371437723656) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007261) (lf 999873890375745544) (lf 2007261) (lf 2007261))) (node (node (lf 14026940553) (lf 954873082366558280) (lf 14026940553) (lf 14026940553)) (node (lf 66524816023605) (lf 1117015860944044090) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287348809) (lf 134701985955862) (lf 53332287348809) (lf 53332287348809)) (node (lf 3440925) (lf 8781478922788425629716) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236557) (lf 9150449837458353291292) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624304816) (lf 8043744296414825070664) (lf 106115624304816) (lf 106115624304816)) (node (lf 123710025212113) (lf 1103512761596231716) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195211) (lf 7674674288259443916838) (lf 3195211) (lf 3195211))) (node (node (lf 12282290339) (lf 1116987273641852972) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 1035945569556414550) (lf 1663051) (lf 1663051)) (node (lf 13503584177088541573198) (lf 134702925660222) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 109961364430920))) (node (node (node (lf 10268844169) (lf 136348771008632) (lf 10268844169) (lf 10268844169)) (node (lf 864788446912544912) (lf 981884781439172662) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8265082710607389065360) (lf 1130484879725854732) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 991297) (lf 7453151215494289850380) (lf 991297) (lf 991297))) (node (node (lf 10182836931262867980292) (lf 116558434123860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622837) (lf 9150485886046581620800) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 1103478676064174106) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326247) (lf 999903577189629974) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 1026906485403975708) (lf 14966579355) (lf 14966579355)) (node (lf 55530236715013) (lf 1117002666804641864) (lf 55530236715013) (lf 55530236715013)) (node (lf 195719848542276) (lf 1130534359494672422) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178841) (lf 882798990151155754) (lf 3178841) (lf 3178841))) (node (node (lf 1450149) (lf 864790092018352180) (lf 1450149) (lf 1450149)) (node (lf 981897982156300426) (lf 1117012562409291866) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 679987) (lf 1130525565414785092) (lf 679987) (lf 679987)) (lf 94567329153068)))) (node (node (node (node (lf 1138821) (lf 981890281211904064) (lf 1138821) (lf 1138821)) (node (lf 95668988559498) (lf 1035926877858742324) (lf 95668988559498) (lf 95668988559498)) (node (lf 121509793800333) (lf 1117019159479009382) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007253) (lf 1130534362313244752) (lf 2007253) (lf 2007253))) (node (node (lf 95118293049477) (lf 1035926880543096884) (lf 95118293049477) (lf 95118293049477)) (node (lf 1387139475112755220) (lf 954868679756480570) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522516036) (lf 1130488178797658132) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326217) (lf 828739301948194828) (lf 3326217) (lf 3326217))) (node (node (lf 152835740327954) (lf 126454038610022) (lf 152835740327954) (lf 152835740327954)) (node (lf 1564735) (lf 981890280339488832) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 138001057775648) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 7231979445490303877146) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 94565114003500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 9150566961834990714964) (lf 47833655337027) (lf 47833655337027)) (node (lf 1108016365720846502) (lf 1130511270421233712) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408231) (lf 1071957873766481976) (lf 3408231) (lf 3408231)))) (node (node (node (lf 2483101701) (lf 117657073336406) (lf 2483101701) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 1116992771199549494) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027448523) (lf 134699301470216) (lf 14027448523) (lf 14027448523)) (node (lf 16577781975) (lf 828737104132898824) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695883) (lf 123155503644730) (lf 1695883) (lf 1695883)) (node (lf 105015777091751) (lf 116555346772026) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 1103492969312894996) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326229) (lf 828743699054985236) (lf 3326229) (lf 3326229))) (node (node (lf 10404224881745549475850) (lf 819740902544556060) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1581121) (lf 105561572851776) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973726) (lf 1130504672546062372) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195205) (lf 8781478931584518651940) (lf 3195205) (lf 3195205))) (node (node (lf 12148056197) (lf 9150548925446248644652) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852101) (lf 116556689178708) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906480301) (lf 1103492971728814136) (lf 15906480301) (lf 15906480301)) (node (lf 3252619) (lf 1071964470836248644) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 126452293746699) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446957) (lf 7896125297933001785398) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716465226540220488) (lf 134699301781512) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1810621) (lf 1071931485487562760) (lf 1810621) (lf 1810621))) (node (node (lf 1812111379) (lf 109961364242504) (lf 1812111379) (lf 1812111379)) (node (lf 106115288719541) (lf 126451354222650) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769429) (lf 134702925594646) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 999883785980035094) (lf 3211553) (lf 3211553))) (node (node (lf 1279038238836817932) (lf 900805695837372444) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4765294659) (lf 963880279876485192) (lf 4765294659) (lf 4765294659)) (node (lf 15101296848) (lf 1130500274633703462) (lf 15101296848) (lf 15101296848)) (node (lf 3178833) (lf 855775193363628070) (lf 3178833) (lf 3178833))) (node (node (lf 11879637157) (lf 7822239241346715402292) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 117656200757334) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 1130517868430622782) (lf 131407076245678) (lf 131407076245678)) (lf 10201653374))) (node (node (node (lf 106507) (lf 963856092365504540) (lf 106507) (lf 106507)) (node (lf 3557187619) (lf 1008906380545622070) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229187940496) (lf 1130493675819008012) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3162371) (lf 8781316788803793485836) (lf 3162371) (lf 3162371))) (node (node (lf 117110136283283) (lf 117657945587798) (lf 117110136283283) (lf 117110136283283)) (node (lf 136902151184537) (lf 9150503900445091135552) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956933029675162) (lf 1130507970409906202) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260715) (lf 130849266253846) (lf 3260715) (lf 3260715))) (node (node (lf 158333969637404) (lf 85769424027676) (lf 158333969637404) (lf 158333969637404)) (node (lf 117111478853827) (lf 9150539935839179931724) (lf 117111478853827) (lf 117111478853827)) (node (lf 195719848296484) (lf 1130507971483648042) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359067) (lf 8781478938181588418608) (lf 3359067) (lf 3359067))) (node (node (lf 12416589961) (lf 900818889037381684) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921925) (lf 9150612004428334268512) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 138002668585030) (lf 2007267) (lf 2007267)) (lf 864791193341919286)))) (node (node (node (node (lf 1204359) (lf 1116998270033264704) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 98964503085108) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1117019159881777254) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8121147495) (lf 1130534363252768862) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 98966248079412) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424759956) (lf 1026926274868150330) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330785941) (lf 1130493676355878932) (lf 121510330785941) (lf 121510330785941)) (node (lf 3260685) (lf 7231979437793722482700) (lf 3260685) (lf 3260685))) (node (node (lf 1252047979033059346) (lf 10201579626) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 69823216705591) (lf 1008911877164236864) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 138001863180320) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359035) (lf 96761721258016) (lf 3359035) (lf 3359035))) (node (node (lf 29140078338053) (lf 864785693971841068) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027664488512367419458) (lf 1008922873220038740) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1892553) (lf 1103496269726875696) (lf 1892553) (lf 1892553)) (node (lf 3391851) (lf 7674728344649111994430) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630618117) (lf 119856096477274) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 7822284278442500816950) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 1103473177297993736) (lf 16040714443) (lf 16040714443)) (node (lf 8120901689) (lf 855758701897170952) (lf 8120901689) (lf 8120901689))) (node (node (lf 1433759) (lf 136349643374650) (lf 1433759) (lf 1433759)) (node (lf 1107989974287311026) (lf 117655261069370) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14899929298) (lf 1130525562193559572) (lf 14899929298) (lf 14899929298)) (node (lf 3277079) (lf 738671708655091732) (lf 3277079) (lf 3277079))) (node (node (lf 120407194837147) (lf 981870486714007580) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592305) (lf 918844282663174216) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 1130511269615927332) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 90165859631140) (lf 3211591) (lf 3211591))) (node (node (lf 125906229502117) (lf 1008900882987483180) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101460473106039095364) (lf 9150566962934502342742) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826572574827) (lf 134702523154488) (lf 69826572574827) (lf 69826572574827)) (node (lf 3473785) (lf 1071964470836396100) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 136348502524016) (lf 1368199) (lf 1368199)) (node (lf 167133284139057) (lf 918834387998048310) (lf 167133284139057) (lf 167133284139057)) (node (lf 114912858317001) (lf 1103496267042521096) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523604031) (lf 6051198665889813790732) (lf 8523604031) (lf 8523604031))) (node (node (lf 10403094675) (lf 1008918476918358092) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 8456585274) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900403601495457864) (lf 138002265882646) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3326241) (lf 91264163037206) (lf 3326241) (lf 3326241))) (node (node (lf 121506572181645) (lf 9150548916650155622428) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 1026930673720262728) (lf 14161584323) (lf 14161584323)) (node (lf 6778806339) (lf 1130507971215212582) (lf 6778806339) (lf 6778806339)) (node (lf 3342673) (lf 882796792335859750) (lf 3342673) (lf 3342673))) (node (node (lf 12416589991) (lf 9150404814656219037748) (lf 12416589991) (lf 12416589991)) (node (lf 99740291233317385855918090) (lf 1008926170815397978) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584211025) (lf 1130534361105285182) (lf 7584211025) (lf 7584211025)) (lf 85771236016156))) (node (node (node (lf 1155211) (lf 85772108431388) (lf 1155211) (lf 1155211)) (node (lf 12282405043) (lf 1035927976967716918) (lf 12282405043) (lf 12282405043)) (node (lf 6107619411) (lf 1130504670935449612) (lf 6107619411) (lf 6107619411)) (node (lf 3227907) (lf 6789095450437302304780) (lf 3227907) (lf 3227907))) (node (node (lf 117108257235077) (lf 1008926173499752538) (lf 117108257235077) (lf 117108257235077)) (node (lf 32439015923739) (lf 954868681635692608) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 1130517866014703642) (lf 15101305051) (lf 15101305051)) (node (lf 3522861) (lf 882790193923620890) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 1116978477951549468) (lf 1335331) (lf 1335331)) (node (lf 117111747322053) (lf 9150593979034708475980) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1103496269324222506) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 882802288686039088) (lf 3539291) (lf 3539291))) (node (node (lf 828759099600830600) (lf 954862084565925940) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495239061920104460) (lf 123152819372128) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 134706147213382) (lf 2023651) (lf 2023651)) (lf 100064887128118))))))
set_option maxRecDepth 524288 in
private def p33446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40e470f843d0a7214f429f84ad1fd9419e3e0873ca073109405386a50d5219e434087570e82115428a839e833b1b846c58d2b033a02b40b8816d1c3e33946829035207201ec82b50658daa05e282ac0d920a91ebe05387af0d59418e19980c5066e1084830c1770cb7029c82286d4833b067482d82a71a56192c30485fd19ca0b041268333066e0d4c32d81170d7219e436a81770296417c6829039029e0324649505f8c8a41760408144a07340e40a7807f1925416e325832f20a70cd41218352a06718242fe805f058240ca0cec6e11b1606746d58349065e0a9c15b8d6f030a07ac0fb81c71aa231ac818c6e5006e40b633c868d00c506763708d8b033a086c6a8821d1926014403f902d0c8a34ac0f88c6b20a6052c04e80ad2062051415382b71a0a33946b78fd581b206147ea505380f6414c0b8816d1c3e33946829059a06a415e06c80a720ab1a9435386a90cf219f434086d50d8e1af40bc81390a2a0462829c07b066a0ccc15b83371ade06141cd504d82da408a816c19d0dc2362c03d80af016a09341218d6f1b56061410d821d1aa2324c028809d029640b419783371a560e6c0f88c6a873705dc36a86d90cf21a0435286e50d22029c0e4806907363802816c6e11b1606741218dab043635441268d6f030a0a9c67281f118d6409e0e386e50cf21a347ea90118006018a7eac1171377071c4d9c6bf0f4a1baa4d7c11700c6266e35c892d8f821a3217fc6d7041f1f0c359419d8c8a06744dd82ff041e19a44cd42ff8c8a181c2fe81711c3e0bfc672420f8c9618242fe820f066a0b6c16081e306a50bfe70084c7096e26ba107c337041d06763708d8b00f606743f7892d1faa0cdc4d982fe9fab06744968333049a268c19786090bfa0b04171866f13a5270e3e387aa925b181c2fe81711c3e33944968e0085ff067430485fd204e0d246e482ff066a16b60f182c085ff40b44e189cd0aba26643708d8b02e205b41958e1f19ca34144c684e709ca0bfc15785ad1faa40443d05027866e1b846c5807b1b56409c0b88e1f206a4122813c64b1feb0cd44d8c2db06a524b626384b713711b86041904c8d07192c1a941a588120fba0cec92d0c8a33940d28e1f033a0ccc06182490a7a362c25689b10cb7034c06c9026833b24b419b819d041f02bc05a80c3048609246d58d8b00f61a0a0cec337034a387c672892d205a270c32286090bfa0cd415382db1b920b040e7820f1b16196c68280d9022e06741aa86e11c1a0b4e0428ff4833b1aec33e867b0d7219e434c80d900f6067401880150306354402a80511982324c0a8808a833b0cdc35c86bb0cf219f438c867b20aa070c16990531aa2067400a5055866e0a24168505383860b4c0d18d508dc30d6c70042d38cc60b4a32dcdc90c96191430485f50102052400c80d301be330414f81c3022e354435c828f0cf21c6416841a599ca24b4816864b0c8a18242fa851d0cb601f42738d050102052482680190052034c06f8d8b198226c419b9053066a0a9c16d811f1b920a7c35c81c30cf235443708183051e01040d25053810226ce05780c3048636ac341c6831a5526c61978333054e093408f8d6f13271b040c287af838e1a2e34386ec8cb7145c28e8513125a40b44e186490c8a181c2fe8e0d010a41342638d8b1362264c4d9855d0b5a1e8434587af0cb634140a4802b07e6414621b85528cb7139417f865b1fa924b632586490c8a181c2fe80ad016603040b8816d1c3e3414695851d0a2e139c81c8e0d07de131c49689b102ce10242a9479f8f8a1e7a827c6ed014e1a1c356504d8492084a825c185038d412612c9047814e1c04822c7c10d49410e12c87010cf21a9405384251c011a0e32282590e021c1c33c86830d4a1b6c05390351c3e14e429f817b029640e40a28d04a08307bc1a9503f8d8e40f633e903b8d4e029a81cc14b029a053c6608c93206f013c04e503588623802819c0b901760cd2818c0ad015e0cd2817c2b71b9140b62d1902b86624092814c66513a5409e8118d04a04b274c33289cea0471914810c08102910cc6331866b13a10cbe19880bf065d407e12885dd01820cca80ec61706fe14342525017a02e1c7a80dc06f0251406609981548e1b1f1438642df8c6a184c16f8642831f063c01750178f8e1c2a80ac47d09311d963de87649387270c33289c0a0271df43c387268eef1f1c3bb50118f7a1eba807c4b90ec21db63e3876ca01b1b3c387c7bd0e1d402e23f84e89fb718142fb8fdaa0130c3432c420d8492083223bc247042111b623680b108ed401e265900588f6125a801c01900560e32800c61905ce0c2414e4fff8dca3ff63e087009ff70c2c32c4ff98e863fde3d286be831f06340c786109feb10f41f94ff3888203123c0c7c10f013fc6284841e9fdf10e423a4fed873e115439e8feb8f821d5a262c2450bb512fe2628601097d3fa632485568a9f153c32c4fe7887211d405685389fc731742738c668a6f02141ae8fe28a6714dc06085329fcb017406783c900e53f8e201843707d53f862db86070bf23f7e28883130cb13f7630385f91fb70c3428886589fb3092c109478d8f8a1e327ebc5090cb13f562ae85f09fa7118c23580c49fa33f445cd84cd17893f4626884d717213f3e2428487005d3f362e080a69f97064412381d49f93133c226839d077d) (ReplayFast.packedGroup 6 0x439e0a780a7011a439635287c10d31438e1da8d84a1c3088412d50df80fe011c04e50dd95b216fc56a4ad78c8a2f9c56b813312e5436e019868700ce072434680130cf21cf41d041a5886e069286cc42f086637ca849c7470d13029c34486ae8d0f1b9437686790d0e1a343a29092a1af1a0486ac6a9014d434e05386a50d5219e4340868d0e82424e8498066a1a31edc3a050cf845a084a866c6ed0f0a1d12865cc1515ae080c12d50c98392431e0bf8216a18b06140e44da589623692861c35b074d069603f86450349430632586090bfa0b04855c353065d42861ad84b7074d4216842807f025e327c0ce8d57215605b46688cf100f24282855d08500fe06746ab812f215601e403d8cf11ae242ce8118249216300a410b50ab99a2327c850c0a70d521a0437490a1055a363c0f981fd218542860e3904b02fe35c41248216a10b04bc64f819d1aae41ac63e86e100ee35c405381850d521a0437481c90b0a366a83cc03300c5327e2198d9a833b04bc83c8c9f033924a6019908a833b41ac126864b21420d4c1978333054e05c40b6819d216631f20cec64b0c92059c03d90c1043a24a40ce8435216242141a190aaa14301ec12681d9056e07941978335066e05c485090c3216231dc8468c2aa18734cc8468c48a16301ec10e9048a14310d42198dfca0f3327c83586e1049a04bc63d90a1056e41e419a50a180ee093432583531a1e0ccc0b8816d199a361c8588cec925334a468190a1029e24a2860cc71192231cc21a90a8a17f029c35286a90cf21a0434686bd217b018c85dc003022d425e84b80a6a173022c12c90b78d361f0c38150b5810a10dc06250b380f6093432583531a260ccc0b8816d19a2369c67890b1886a053c82b50af946a26241018a86a15b427c05350ab99ce42a606c909ba136029a853c7b70d79429659d8b330b922cb2851c343209106766638cd519c60d0c0ce50a19a520d0c6e2508599aa33cc06c8117210a427e35e909d8f6e1aa284dc6ab21333fdc08b4c9f83ba327a84bc6ad04ba42563438708a127001c1d050918b56337a813c07900f633b264fc24d0c96327c813508f851e0b4408b871920b31f0435c4c9f8c96191c126807f20fe08d409780ad02e205b483c807b20b233246748d091a9a10d482b807f0296053404e804f193d4166097824d00fe41fc83c807b02e241646d38435211a07a4624508d806e422e0319089814e4116822868ca0b304bc126807f20fe41e40c1816d02e203043258647046a086c0f3864b06a60cbc153807b20b2339c6638d2901b210d405386a90d02348435e9087896e047a82cc07b20b21c0433c86a50de2081c84283431346172c05350859b8a10d4053505980fe191412c825b0686178c6de9059034a36e283cc16d02e2192c6768ccd1b0e01e406c8435014e1aa434086bd03ce0d4c19782a7022d1b2e3d286caa0b301ec21785ab040e40f681e86f29a7f34fc61e83af1a85067621a9048825f192c323819d20b201fc0979069049a41e411a907f8322085a83cc19d20f241a40978d51054e339483f81170d7219e434681e118d6420e01b8062a10315fc1d3507f81a603648268d04a0fb419c36a507b86920adc19750739ffe0962834c12f1aa235bc0c0905900fe41a40ce90731b56090c1158d8b00f641ec19a8333054e0d240e386e90f6e40cc35480c50842029a83dc19d20b208ac6c5807b02e2387c6729035014e1aa434086e920960a9c156832f0692372283cc269065d41ce0978d511ade060482c807f033a0864325864704aa08d41248217005241346828079205e092482c807f042e00848348421206a03140b88e1ea05f029c82486a9066e1a0419786e9054e071a097d059033a0864116822f1b1636ac03d812f02e2387c81a80a70d521a04374902f1ade412482dd04b066e0a9c197502f825e41640ce822d1b1601ec1178dab02e2387c81a80a70d4a19e4380821904b234ac82c819d045e36ac19b8343205e0cba097d059033a08bc325812f049a409e19a8333056e0d4a097d059033a08bc6d581f518d608b46c58d6f030a416c0a5905f1a0a0144834807f013e01ec10c9027065e0cdc12c90430e02385c33c8411081219dc3788df11c1a081401c8359025e0052496c92d0dc9416e6959073049a35bc83c905b18d541e682c819d045a362c839824d1ade061403d9027065e0cdc1cd5027a0b206741168d8b030a0a9c8138ce4a0b741640ce822d1b1606141178dab043207c46e4905b06860a9c83bc2591ffe071a83ac7c10dc941ce82c819d045e192c837c33513620cca82cc19d0c96191c82c8083016641cc11d50599926067469580770c96191c837823b20e605c40b68e1f19ca34140a79058a0e706748358d2b0486324c10c8333066e41cc0a5814f20be3412839c07702ee1b5c33e869b011600cc0f68c6aa0e31f0c363506f992606748358d2b048601dc10c86450452085c6a88029005a00f48268d05029e022c34c86790d8a41bc19980c102e20fcc70f8ce51c1a03642738138a0df0674134906b8c96191c11c823d010609248355069833a192c32380a9015a02bc199826b20d208e4836c23d20d7062c10b5069833a02b4057833304d636ac19b80b101520864322809501960fbc70b8e0d00fa410a7f6c3f50c8a10342048e011be2385c21283570756)) (q (ReplayFast.packedGroup 6 0xa405f9022a0d7333415882ab1aa627b60f38d748e3b0c5c32586090bfa27b418d871d229927b618b83048e3b1c7416d82e320d51c7638e8a8a84fb18242fe827d062e1acc183827b04ea0c1418d89ed229e07648a282c51491453e32586090bfa453615f914c93db18242fe89ed228a400415f89da93db192c2fa860913da292416c829ca29b0d3452451238c1233a4800821b143e33c40d08c0d03f2168c67982cb18491ace18b86b3063e0c6459b90af0c9607e41a750af8c960d3259ac1eb069d1ace18b830506361aca50ac305043218242fe8a148d670c1410c86090bfa1acc50ac2bf0cca42ba359c3050d661c7652482f50cc62a22359c2db05c6198c59a43058c1217f454582bf05b60b8c59b866f184909f632585f50c1217f4181830504fa09ec13a82d11516287c16c829f053a1acc89582be8d6718242fe8cf70d6630d438e82c12262075c0ce46b38c1217f40ed82c085a31acc8918a15186a0b4438cc1f703e233c410d8ce885a3339c6798cc3022e1ae435f87c10f4a1c6437582d120960d0c67581e119e1448e10c8cf718a2448c6408cd9228e32bc08b86b90d7e1f043d286b10dd6452c82580411abe076c69d5123843e087469d81ed1b251ace8918cf722920864031868d0d1e1f043e186e50d66412c6af914b1902087c10e8d3b03ae364a8a5c0810c8a451c65780ef029605140a380ad003202728a3c0810c8a451a8a4c0810c8a00cc01a8c81195e451e06f8159028d448e03d9143142a1c7419980c102e2330c68181170d721afc3e087a50d1a1aac0538431085a109c8918cfc8e3b0cdc8a28cf30d060b4438e871b0f0a1e9434a86eb00c6412c01b8ceb03ae33a28a2c2db05ce276a50ad14302da450450a8332a28709441218678942b05b4895864b0bea18242fe8ff504ce0d2419a829f0582074c50e85d5142a42162e1812e9feb05b4325908504a23fd28a0c16d0c96095433c825120dd44fe13d831f060544f6128913b8876176289bc6b30f861a3a894cced0b5633f27f1cfe3186942ae89482550c9642ac89491370c1217f41605139888214e289bc255226b19e43258353226144ce1ad8014a2630cbc0e9901ea25f10c46b1512d818e437a895c0df209940de05680b3206d44a68928251179a449e06085d8a24b095433c5099a132449264bc11701b2035464b51258d561bac05385cd0399442e3e086f0a197432c8858c7aa24741e488651218c8a0fbc88683f5223f00cc046511da096072c2c28d7aa237029c84e904aa22b1edc3745105822e3332865c221043a34ba860c6d921671edc348407580ea01e403d8ceb1aa605b4859505b8b563592818c0a7213e047a62ac645095a12dc29e8d6c8cf319e40ce905b1aca04bc8608c551aa601ec8824679833a43040f98678a05f1f1c38f4c55810a19141248217005a0fcc0608bcd86660b6c19a48538e0a1a06340869100c519e60fe905b025e42140ce86050bfa165c33c8d451a8630f4219858510a635242f183b3183a2d9c2d386631835214e61e8d430c8a069429b8c771a7e436a33cc12f20b606740c0867918ba440c86c8df303921a1c33ec3b51c1119e6097910f0cfa19e42de85c9124519e60c0819d0bfa18142cb81c90dca19e43808699010a42143229031179a069421b853718560fbc62a8077044200fc4294bcd825e421463085e304b6432c10c86e11889245e346908290a70fd4047467d833a17f4842905b122e0cbc30482c10cfa04bc88a88531afa359404182490426085c199821902fe05c40b68e0b19fa10d403c902e90a70cbc153812f0c0a17f42cb8bcd0492354c6bd84330b0a214c88bd04f03952f3632280850c0e17f419980c102e20fcc263802d042e2f346a951158c8a337c66680850492085c199802d01820fca48bd05b033a191488a891719be3334042911a922f445482d9085033a04bc32286050bfa445c0428597122e354c88dc249042e00b486083f305b644660608334922f18242fe8917058244641248d7b1aea16141568a7e922f443c16d9119049235ec2c28916a233191404286070bfa0cd4060817107e6131c0168217179b35ec6c38585096e2f3288bcd7d1aca020c1248213042e0864014817f2182413416d8cfd066a01e40b8902f086a382a88ac19d0cfa4302886c645010a0fbc64384091bed19f603d812f033a19f4882d105220f10cc6b1467da10a07cc03d812f0cfa086c6a18433221941ae59a8663166d416e097906b220e10bc03e910d21092cae59590a50b862cda33ec185040e1bc437986790cfa1c04373905b04b1443e17982e1065d443605386a50d5219e434087010dd2412c153832f066e178412f506ba21a04bc217807d20d61b8488781fd1889443e84681f31a5d41ae886864b0c8e41ac0f98234a0d741ac03f8219220e04bc217807d210a09248878216a22707f461c51118106092410982170432443e0bf902ea21b0674860510b843631da883c19d220e4302884c03500c5441e097819d085e01f4882c1fd03e631048468d2ca20735942c28df2a20342dc04750ff8f861a6a87ecae30406411e823825aa1f70a9c82550f999d6161467d4add8cc62b7287bc571138717c44e1878aa1eb170c2de8beca1e7032c878c051013943be03d8185218a081c876c6e721d71f0c379509da13a1ba2874c5bf17d1) (ReplayFast.packedGroup 6 0x19243228149028a00a401580df02d627146bb89db13c6377c50a8421085e0fcc6ea4a1580f6029c85186a71b5e1f0c37981e7040e06146af49e39a36336432485fd0c0e176421d84411bae37742a98dd1098e151c25b8bc293b735dc40c864501860fcc6ea89db049e357c34190ee93b7364c6bb807b1bbe094c21790a31397079c6d749c58c8a451410b822d0136030c1258d3b07de377c6ea807d085e2676851908d1b5e261e0fe8c508beb085c6bb42b38c960acc4c388190c9618242fe8647058a0afc0e8907f03b20b6c11a85f48567206432586090bfa191c19b85f5101e0b1415f81d120fe0aca2d6c2af19ee16b44ce880f866e14844078ade8de31bc47fe8258933b192c0eb82af19ee16b44c3c34f120116b62d682af0c1217f40e882c48beb265c4e6831b133916b615781d704fa17d42d68cea8beb33dc40c864b20fe17d44c38997139a0c6c4ce82db0695261e325864703ba08d22faccf119ee192c32385f5046a0764679834b067224062908aa28beb17d44cb45ad83ae0abc32581c5069e16b240cc64b0c8e020c03f82390fd116b62d68ce68b9b412c0e390c719d916b61578ceb03ae33c467b827d067a2a8c40c8b3704b2412418f870508421edc37481cb0bb2173468242af83ae0abc8558cf08567076411a41d784fa18242fe82b3228616b40eb914d02da2f3419982c104d2074c4e585d5210a27120ebc27d0b5a0acc8a181d712020cba0ebc27d0b5a0acc8a181d7120309a437089cb19da078c67590ef0afe170c2ea906883af09f415986090bfa075c45dc1f90581075e8a1833302e2340c05981d703c244c483f8ce9186a04bc813906a8b5b0acc30485fd139a09a419781f90b5917d64e6831f130d14862908319063e2cda290ca8b06362922159c1f905650b463398c228567192c1a686090bfa0afc159852114922cdc18f82d119b1148630485fd057e0acc290831b06322a2a290c6090bfa0afc66c82d103de36bc32585f50c1217f414e89db059e190c54442d19b5e0ab40f18d5e8567192c2fa86090bfa2b7c4cb826904c62a8c15981f9057e28cc18e8cd91b5e0ab41648d5f13c6075c14e42b395b62b7c1978333018205b42ec8521025e22ec2e181d315a909f630485fd04fa2b7c1689143056645340b68bcd0582074c56d8ad50baa4212159c2d1056609f429081e31177330c67986090bfa33ac16082ad14650b46159827d05a1203e18e8a3285a32b7c32585f50c1217f40fc82bf146642bc551831d19b236bc16482ad13c6357c0ee829c856709f456f86090bfa0b4445d82b3101e364c50a890115452856325834e901f0acc56f880f15460bd456e480f85662b7c30485fd101e240618e8a3303ce0b12407c219228a203c6bb91530436357c69d818503e2082c62886f522921a02159cadf0c9618242fe834b057e2a8c519831d1b260acc6d748bb99e209f4168864b15b6095c454c34f1545226610586f50f6e1ba436ed0c50d0715fc2e942d185a2148688788ba85a319e430485fd0d060cbc89882c0855f450c325816d20dd09f630485fd05a2450c13e82af229a05b48a082c10666078c7fa42af8a420abc54582d104fa18242fe86dd05811c663358c228dbb078c89a452184320b443708ced04fa409c8199143055e1c6410d821f19e231cc03f80c919861b743c286ed209633ac0f08c35006e423403184210d1a03143e081710d72340c290811c8dbb339c66180c900fe1b0436e8c97009e02740a5871f8cce05e238cc21905a21b8413e9027055e33a48a186090bfa1c6419a871d83ba0b0238cccc30c8a18242fe81711a061c6453782c103a60cac0eb901f0cf11c6628e851f215a047238bc7a50d671aac053427d85a2450c10c86e1055e09f438f87c70e1619141638bcd221e05b40b88ced204e340c38c8c35123e22a448082d90a3e2264846830584ea0a42168c6b305a2364c0fc86b3055e33dc10c9145142a35da168c2af0d6633dc66c8219228a35dc182827d0e3e1f1c385821b043a32048a38caf01aa0b4413a8291058e2852159c3431a350abe359827d0e461ef438b871f0f8e1c2c10c82a704f61c748a68cd9228a35dc8a58d5f22a636bc15782b2a2a707640ef8d3b0436364a8a5c2a7229a08648a28d7700f633641568daf2296086c10f8d93190207dc6289153018205bc6ee908d085a10c42139155a21a37528a9c0c9010219140a4801f0056423421080c507e609148a7cdd5085e377a8a2c0812289452e6d78081043234ec14881f103d631446c9914b190208746bb818b0429452e8a48cd9228e32bc06a9109226e452a159c2a7229a357c159914f22a3077469d514f858e0a9c8a680810432192c2fa860903320a748a79023017e084c6bb821b043e364c64081e1228e0484657828f1131453e153914d0102086401482151aee086c0f18d92a29b450c891c16d06691c7613d82a70d6609f439187bd0e2e1c7c3e3870b043233dc370832f19da409c661871d0c52448c1568cf3221e0b9c1a48cf104360a4444c512399ee0a9c8a1833502e2340c060832f0c9633ac15982c706a6075c0f085d919d230d4097906b886a423238ec64b2246066438e82c7055a0d4c0eb8cea8e3b33cc14882e7143d1ace10c86b30e3a0c7c42e906b19da08540c88ceb0562330a835c85d043241ac8a2c2150426))) (q (q (ReplayFast.packedGroup 6 0x44d632286c90d8e1edc3e186bd0dae04640bc90f1895a14fc2995035866e36d4153832f023a192c3248ceb1abe01e406c8319063a230481a814b02ca04dc07d86c90d8e2ae46b587b70f861af436b8119099205e281ac11d19d602b40598649128605340a78175194231e4568804f013e35ac2ab841108ca35841dd8aae9b6b047484e8ceb00f241ac35f87a50d5636d4053473d80661cf26dad12f1ada05c46af833d226a355a66dc57f0bb91cf60a7808a83bf362c1148d50831300e4032411d818202fc05986450c1217f40b6816f023a336c0c481df058a357c6b68d0d205a40d46a99145042e0864014802d028e0fcc0a58d6500fa1cf419e916d1aae459c8a087a518f21a7c045473da05a05dc80f86db21e21e94650869f228e022c63c41df99b605bc85781df105e36d439e482f8c9217f4303807b00ee01f46878c7b1afa35ec0d284b7098e154c6c08547105d1cf60c490bf19b51a6e872808a83bf42bc0c48cdb02de05b46ee8d291b0e01ec34d80a70d4a1aa43e087b70daa1af48ae833b067a37140ef8da68d3705bc06080bf1bfa10cc2ec8e1e8313336c08e816f02da030405f80b90166191415381891ada377485782ab1b0e371403d81d91a9a00dc0c1908d00c61a343e0873d0cee1a6c70583f31bfa00b41aa835d03aa00546f7857f022a0ebc1d1469b885637f20c4c11d02da030405f80b30c8a06246af8d0d225e40b481a8d53228a085c10c8029005a051c1f9814b1aca01f481d87c30d36022c63c91411aae420619e9048a06b0474816912f00f6422a816c033006a31e48a38ca0831306246dac435101240d20c4cdb5006e0624816873c9b6b06243a087b70d5245bc16390811b6945be0c487410f6e1aa48578cdb02da35d4840c07b014d35d66bb82ab1ae934fe19e825e93db37541558db88313336c0c489ed03ba030405980610c8a35141f98d4306aa0d7425b8d3f073d36d68578d7503b234ba4f6ccdb02da0a9c0c49081055642bc6da89eca103030405f80b9016619146ea83f31ba200b41aa84b7210207526dac07b211906268578cdb025a05140b6807d031216ac6bb82ab1aea07648468d2e83130a9c66d816d22de06242bf90a11ba2350c15581d91b69062606080bf017207542ee81891aa145be03e908c99b70474096814502de332c67190af22c6333403d80a70d521edc3a0916f054e336c66f85ab1012339266dc0c1017e02e4059864507e63374016835506ba075466d857f22e30ebc1d0516f82de338c8b1816d19b2047466590af199a331c03d80a70d561e94397880919ca1984192833b067a33540ef8cd0a2cb151c22d4809818202fc0e2c5910bb904760b780bf101204746719163038a459405386a90f6e1ba44f1c0bf0166412c0e390c7199907160b6811d19b2331c40486090bfa0714162812d028a192c1a78cd1067a1fd44f150bd817e02cc82581c7218e343a84ed09d0f0a1bb40e3800f000a26ba08ec80902de02fc059811d213a1e14376904b038e431c6c3509d8d2a1b0485e411d9012030405f811d0f4a1aac37581c70396002c2bf80a70bba201621a9034823b0474404816d0c1217f40e282c5025a051406080bf22de459c8b888050bb22a3c69585bd1f9a42740e55171818202fc3309160a2df1b6c35f811d101205b430485fd038a0b1406080bf0c8a29c48b6866122ba45862ec8d2a823b20240b686090bfa0714162816f016619148a48d1b1bba018c34686910d261f043db87a50d721b648b38117023a29c4069851922c145b63228a71063628b28b3c6db0d7e02cc3228117023a034c28a9161828e052c0bc515d8166191408b817701a64582404d15d025a05140b6864b198e33648b3834f22b60cf44f18809063e208a4f1ccc702da336419e816f19c6458c05f904904324514666820313c62aa28b5c5d919c9459e8b38c71006605bc6719163017e45948455169a05a1a928b3c16f19c6458c05f9165014e1a943e0868d228e442464a516580f601dc666914118e1458e2188cdca2bb05b4158914900c61a3434787c10f861a9435c869b22b945860a58146a2bb05b40b78ddd22ba32bc06a8119096e37428afc42d014d45760b6816f1bba03040598645228e037c640814700ee052c053842d084e10c48908dd4a2b7364c1588cd0a2b3090c8915157901e2a8a8a6d14d1a0908a60c58228a29b0bf46c547398f6e1ce28a5c23f1aa51d1e3988746a28301fc1158212a26b10848838d6f226309142ec50e5a1ca029a7f5c0a708b63fac35250f181aa332a877cd7105fa364a857c083151131fe0a5814f15ba31fa114c08304520852855d0c102ed42163318c10a0ff022c032906fa1661a72835c0d9022d41a60b682430665411603d8204a067104470947218f8a1c8280fc177022e3ff685386d89feb198c5eb4c978ebe1cc435146f98df21e143504bcd8cca2cda56ec07f019208bc87846898d121d7a544c191048e085a50ac7850d09278e060816f0bb2276e671866119c927161d9899d814e206682280648ef30d2419747638f8a1de22d6c6ad014d0ace3e28762855f09d4149427d84ea0c0a0a2c64504fa075c15788190b5a0acc6c98d1b028a02fc060816f1bba27146bb8217005a062c1f98d3b1baa01f4216899c938b27142ec8dde938b10d450a41458566346c6c988190c96) (ReplayFast.packedGroup 6 0x4746978aa3120245340e98b2a9a5f095c06080bf0bb201d48578d2f155216fc6c5821b03ba3542697c0c1017e176408e8075215e409c8a682031f9a1a940ee87c1122e34ba497c64b00ea030405f85d9033a0d3c857811d0c8a24bc89a8b3b16262a94599820319da35dc09a8133063e407c6665135a15e0cf41a18d7722a636ba497c075215e030405f85d9033a192c1a7811d0c92191c8aa833d226a33dc043814f02ce08e44975155a04e425c59d8aa51666172c8a68ddea26b030419e8ddf226a10a4217843322a944d608e8075215e409c82350d9a1b238042158e0ca25f1a94053510f834a375282bc33d05fa263a82ad02719da40d60c2873ca06710c467d4db585fa2b0a680c4311ba133563228d771afa19842738be8997f01e46b08c790072053c04649e38b0a4312384c58522e10c8633082fd06820c8a03ac32100ea04746618ccb19c601e422391630b8a3394384873da09e0722190c07502e2336466383210676335419e81f919a10c8603a8ccb088e030405f8321039215fc2ee8ce50e13161466e4447817e02cc0bf8185042e3332190c07502e2336408e8cc319960c8403c86090bfa0b1406080bf0c961bb437287850f821ab4380844722b60d3c12f89011f9a45aa223c075023a330c03c8ccb02e2336437687850d5a029c37487b70e5a1bd435080c1017e111c666818505fa0c8c10585cb22d5111e08e8cc300f2331c05f80b30426450410c873d18e10c8603c80c1017e02cc32289e30dda1ba43c287b70d5a1cb4053832105fa333410b802d07e6337c217916a873710cc690407580ea0e6c384844698ff08641094447888e01d468d444780ea0e6c08e8ce718fe047467380c1017e111c1568d1706924584650c5bb0cf11eb63e287ad0be131fe1cd8075065e0a9c2234709823a339c1588447888e41aa2fac18505fa086410244478d7e1e9437590bc873701d468641eb8c8a45b418c831d159505ce3228a41162e0c7c54d4075823a36d40b9817103d633ac03a8d6d0736111c153832f04d244bc82b814b029a053c650903718f1171606080bf0bb1111e6da817303d605c46b6912f00ea04748548cea873705cc06080bf0bb219e20f5c17103d6111c36c86db0f6e1e9434886bd0dd21aac3838063000604641cd8da7096e366a1cdc033000a000401880c1017e1c2412f80a70392052c2e285d90735111e0f5817102fa05dc0a584470d721afc3e087a50d1a1c0435586eb00c600c40008005006600e43848da70a8e17d2384c0c1015a02fc059825904be029c0e482190b8a02742ec8c928beb02b40598c7d1b2e45bc6d0444782ee052c0be8cbf213a0a9c197864b03d60d4c0b8811d015a02cc680807901b2053c63f81190e0a1c242fa87b70f0a32446a686910d5a014404f806300d2029c01c8447206637ba680cd030a86340265fd09d054e0cbc32581eb06a6047405f80b321061a3434887c10f6e1ae436c870502fa05dc63f8cf104b2086410d821319d931fe0a5817101b205340a781190bea369c6488cbf04b2086481b45f58c8a145428c910f120907ae84e82ad054e05c408e877919e6371406c81eb1a6e420c34687c10d7204642598dc083d704746798079018202cc63f817720aa1b6c05387a5084e10b4218869f224236e20b9c1eb213a07ac08e81731b6a02fc6758d5f01b241ac2fa901f0d7a31e40a5814d0f6e32843969037226a354c458c2fd064107ae08e81731b6a02fc0f58ceb1abe01e406c82ab0bea31e481a814b029a328481b8219226a354c17e88b115ba34b401b81831ad6081437a86f30f6e1f0c34886bd0dae019408c84cf02f922c608e8ceb1abe354c17e8d5b0c960d3c4588aa905f245763318aa6a26b08648a0822d1aae34b4429c03710a6096288fd0b30e0940d62fa8c79023a33ac6da80bf016605dc1cc86db05fa1e946a987070426450410c82591aad17d608e8ceb00f236d405f80b3029e05dc1cc86db05fa1e946a9869f04260864019808a8733036403c9135026d07ae08e864b055a0ac467b8daf00f203642fa814b22ba05dc1a786d90db61edc3d286910d7a1aac08c80a703d601941cc8dd083d700dc0f58d3a8beb04741588cf700f217d405680b3223e459c6eb9173006200cc01b8039190234ec6e6809d013e2b7410c840d22b6375421190489b6b047405680b3066e36d4153832f206a0ac467b807922ba447c2fa91671bae45cc0188033007232046e6809f081a37542119175a11201a28b9c11d19ee03640b986490c8a019434687c10d72046425685570a65459e88f811d19ee036403c8173018202cc322917300ca1a343e086770d72005408c8355095a0fcc2998dd50a7e459a8b9c0ad016600c40198039190245bc6e65167823a33dc03c80650d1a1a443e087b70cee1b6400a817906b245cc6e645f5817e02cc0bf81850be9447e1d491671bae447c6e683bb1bb5459e1de8ddaa23f047467b80d900f20304056916702321ae43e086990daa45cc0bc853f08de0fd4208911f190145ce05680b3029a053c6578c81009e45be208809ea2bb0474153832f056233dc06c814b22ba05e436c87b70d7a04648b3cddb096a37428aec64b0c9204740b382a7065e0ac467b80d902e6191429f8533095a046435c87c10d1a01a46ed83a90a7e0304056854b1bae0eec23784111b99)) (q (ReplayFast.packedGroup 6 0x46962de8ae2a34700cc04751a187ea086405386a50f821a642fe86050b2e02448cf809b12eb25f44bc85bd12e9467e6468c79190e0ecc8cec58521a5466e330851f100a01e405386ad0f0a1e9c35287c10d3217f432283210c0a165c0428d7b1aa6161456c85d10266177c6c09171086e00cc8b0808c8d37021403c80750c8a362c1098217043200b40c583f11aa20fd47f68037011e324a190c4e70d36467428f84e71c1a466c6be880500f2029c27386ab0f4a1cbc190519b8a3e201403c869b09ce08fc6ce80b5151238341248dd50cc2440c680c0a70d5a1e143d385e10ba11bd619a82a7014e1aa43db86bd1a011a6e28f880500f2029c28f84e70dea35f403a86a90f6e1af434d86ab0f4a1cbc70682fd0cc20c8c8cd8d9d067a348a8cdc1e31c1a18142fe919a8deb147c2738e0d100a01e437a519da28637528cdc59722062b6234dc69b1ba92af62f18ae29133151c56846f581062a2410b8d6502fe440c39e469b866a0a9c68043218642348a28fc0790c8a1a6c28f8899010a10fc8c283f31bfa361c1ae8def00720ebc55e8e13034a32448c68245049e369c6b6821d030a081403390b30de92af603c84251339226628f869b00f2382c55e843b2336093c1258d6d1b0e06148ce83d71131467621d9152a33744ec55ec51f1c1601e47098423157a030c127824b1ada46046c3433f8e020cfa8ccc42306b6465e1d983a0957b147c7058abd1c2534068359166957b147c6fe83b306b6108c03c80a70d521edc3a083a1103315fc2ea472d842e062c40c8d4c8a3f01e432284e7157a02d4061824f04a2092c680851f1aee37446ea83ef08060fcc1aa86832329147e6808445157a092c1278245018602d4273869b00f2191439683ef08060fcc1aa91870ba615fc8ca8d630a3e366a8cac43121ae463e3a086e907420ebc8628d60a30f01e48b88d7b1af200cc21891928e5b092c1278245018635f46ce8d650a3f06142e9857f03921cf4374851f0f6e2b8c37a872d040a095c1914d01957a093c06180b509ce01e43228d01230e0fbc1f983f506aa0d74341918ea3270ebc4ce518f80f2463c6fb8de9086246461d790d2a31f01e4213917b206a358a8c3ce051aca109c8c0c18522a71a0c39e433f867e097a680cabd0496340255ed13b0bb21a6c27386490bfa181c21f8df3098e459c8a984b70a2e154c55e51338106085c0109132a2fb087482b51338c96191c0418213042e03140c59186a073109c1d9845b0a2a0e92680d17d1af51a6e09981350d36340412891331bb9340667180752266377419a8333054e0cdc80f8d288d3704cc03c9181207211148c7824504a2092c8878d771a02364c019821d0d35462e01180c4a073460403c86490c8a191c8c58085087e0fbc1f983f506aa0d7420f8087231e094488790391ba1463e8c5918d887e17628c5d18109ce04d4099807522ce3754128833506660a9c19b901f1a4544ce03c82fd1b0e020c1259185042e382c0bf818b1a9a00dc899913b1c2544ce21180a70d4e1f0c33d91331bf9462612885d8a303139c17e91811af646146f95187819608f28c2c0830496085c0168645087e0fca8c1c57f0e79460617e917d8862139c03c864522fa111421d917f1afa343c8b8808507de00cc1fa90e6a2ff10ec12585d8a2fb10c427380790c9219143239179010a10fc1f783f307ea00b41aa835d083e021c8bd91710496085a8bdc07920730ecc81c51799afa3814041824b042e0ecc0c58d451033029c01b8818a2ef387c25b8ce49783181c2fe84c70c8a35dc6668d871b1612dc3308bc0a2e7324c0d28e16a21f37746eb8c8109ce443a8b8cd8718f6360427381a51af945be6728ddf01b20bf409e516d9c02348486c8429029e44328b5ccd919be0e6489a46af8d5e029a68fc2fd1a3d459e67184e719bd458e672842f19bd19fe3db867e93b7409c3229163159604f406c89daa2c7453417e8ccd1b0e198425b8526a2c30fd41f751558766019208ec3f508a901d603a81e3023900c60188066a2a7181c28985fd098e19145658ac109ce12dc66f5151828a44a46824c899912324c27391358b560f8281bc6450cc2139c4b14fcd8d4a1f043468d2f80720ebc03348098a8e3faa2e3d0b30eb5047603a85c7023a364c404819c823b01d42e3811d193e20246d5493b829e24ea68fc5ab0cba2b7a1ccc2fd0022004c09e83d90415047608e8075215e409c05386ab0f4a1cbc35487b70d7a04742e38cf100ea42bc6b882fd0c96191c4048dab1a26347c6d38cd101b2045c1cc82ab029605340a78d8f194e31f40ec8235206d347e8578d7105fa1984191833b03ce363a595c4b70cc22b022e3c0751012171c03a819d1a36347c03a90af033a171c08e90270c9634ac1cd80a70d52339c687834f0f6e0bf45548aa30e8216ac5954d1f80ea171c0ce833f1a352cae1cd80c1016619142e48d2307e634841aa835d07420ebc68f49cb8cd22fb2497c4b72061171e03a80c1017e17640ce85c7067a0d0c4e545c780ea030405f85d9033a192c1a7892f165642bc08e90270c8a191c69785c71a0a362c8a6905715362a8c11c904920860f5c70b81a51c19171e08e8075215e409c2e34d2f823a01d485790271bbe171e82485c18b82171c59b4b2b80ea42bc5958d7704364542595c257018202fc2ec8075215e) (q (ReplayFast.packedGroup 6 0x25d61588ce29133147c0488e1f064e37f4219808500f2361c5448d6d0b0a1bd48698dfc8deb19146fe83af076637bc29b8e128bc3165c2c28ad4867f08fc8a043278a3e024470f8e0b085e01e403a83271bba0cfc6b6824d0de90cfe28f8091067e361c33c807900ea090c19a82a722350cfe03c807501062a241248d6d042e0cd40bf82a70f5d0c9e28f80911c3e0c9c8578d1f1b0d0c9e28f80911c3e10bc03c80a70d4e1f0c3798d6d064e361c2d582fd030a082a193c0910a3e387c2178079014e0c9c6d385e1067d0f4e18f85c303950cfe05386a50f820cfa193c0830d4e1f0c33d86a50f821a640488079047e45041098217192208640bf80330647468c04583d3064304c400a40918122147c190832706461394042880500f2191405386a50d521ab43e087b70f0a1a643ab87410f4e22640ce8d931ba20bec6eb8cbf221d173e10e897485f70bec2f185d10b9d226628f880500f2024419083270646139405386a90f6e1af43a086a50f821d5c36a8075048225c456b88991bae0cd4153906b19c1226603a89710c92462c56f88990ba3021432283b3023a16f42e8411d87660214322811c95af01d4120897100f2029c35287c10daa04cc56b8dd706662ffc19b817695af090405386a50f821b5403a8ddf014e1a943e087570d521edc3a080850c8a0ecc2ef85d188b6115c28a83f5073e0d541f8432380f20bf404286451b7a030c1f9835d06aa090410088050c96191c0538d010d4a1aa435586ad0cc21f043db87a50f0a1d5c3a0872f0f4e34941918d2f034a08e44cc8ad70ba2373412b8d9a9b9b17441d08257075e365a6dec05f04021914042880500ea192c32380a70d4a1aa435587c10f6e1e943ab87410e5e078c68086610646349469781a50a6e10dc11c83ef018a2b8c4cc846704ae365c55783af1b3534be6d0833903ce36f2692cadf0c8a02144028ae30b7a178c6cd83b3023b465c1d283550a2a04741f84d01900a029c35587a50e5e1aa43db87410d4a1f043ab86991c0236ac68082fb06460ce40f38dc89a03021432291731c2e32fe10e843712eb45848d14709806e019a193c51f064202444ba832709ca021432280c307e60d741aa880500f2029c35286a90f821edc34687410e12090c8bd91950b0a34bc6b047098a3e13946e88d5f0e123732193c0850c8a030c1f9835d06aa08044028079062e0bf412980a70bfa18142cb8d010d561e9439786a90f6e1d044028d6f1c0237c419383af0a3a0e7a5ffc9711a4925d6048851f12ea13943228321010a201403c80a70d4a1aa43e087b70d321d5c37490d722f62ffc81c8fcd034a14dc21b83ef07e60fd41aa918f0b0a32fc6865039900a01e427280a70d521edc3a086a50f821d5c87e85850bbe40e287ec4e500f2355c2f190fd18452ffe3748741010a01d4322851705f63f3429b843707de0fcc0118355018a463c23485c90b862ffa8bdc6791ba1435e28f880500f202444ba84e5014e1aa43db86e90e821a943e087570daa17f419086050b2e01d43248971230e462c86b8ad915be16f48bd88999a42154c44c517b876616148b28d0ca1af01e405386a50f821b5409990d722f5462e03a851705f63744199833702fa34828c3cfcd1bed435e35287c10daa01d486b8ddf9bbe151c690517b80ea357c199833702ee343286bc6ad0f0a1e9c2c291a092e3021432289709f9b01d46b38dd7030a161419a82a70399377e6e88333066e05ec69049758a3e17f419086050b2e024403c82fd12ea340633091a695af469456f4abd86ba032420f49759ade06143228085100a029c35286a70d521aac3e087c30f6e1e9434687570de61d04397820512ea36ac2c0821d06ba324c20683f092eb19147008085100a01d419382fb1c2e25c621b80d123160fca17dc3b305f50c9e19382a903f2372217dc0850c8a147428b839f08aa0d541fa83f08123147c402807900ea024417d90af1af635dc1268335054e33342c1c0d9125d0bee28f809109ca0c84042880500f2191417d8583018609241f98dd11abe0d742c291911b99160e17d851f012213941908645010a085c01683f107ea0fcc21b8213043217f43028597100a01e405386a50f821a643ab91a3233e103404d85830a2e1a6c56b84591ace16146fb469b8b7e170c86e813312e113960978dde85f7024428f880500f2362c6a98d7709ca435c17d44e59af60c84042864501860fbc1f983f506aa0d748bd918685f71ba403a8335054e4472048c321010a147c40280790c8a0bec06183f306ba02448578d7b1af200e48c940918642021432282fb01860fcc01684e5047e085410c851f0bfa191419086050b2e02141f9835d07de201403c80a70d4a1f0434685810cc2160c22281a5234e01e405386a50f821a64042864507de0fd40998091224231e463e85851a01160e3248647083e026c8d489748b0338046978df089cb147c8cd8d8a85f70c8428f880500f2191434d90af1af6029c17d85371f9a35e217dc4e509ce42bc6c08d8b0cc20bec0f18abd1ae10bee8578d81100a01e405386ad0f0a1e9c6c5866105f646842c085830be21ec43d487a303c635c42f185b1184546862ef85d08d37147c2fe8645064218142cb8085100a01e405386a50f821a6434d86612336084c10b802d07e60fc421b91a1235304cc8d3cadf15b2) (ReplayFast.packedGroup 6 0x14e429f853d095a02141f9835d06aa0fbc1fa832100f2029c35286a90f821edc34c87570e821afc6f180390262358c37b8d9b101a443410e808e901b0ee422a46f7810a19141f9835d00460fbc323824112e203140648ff0826300c40428645012210f41f9835d00ea14e41f783f506aa14f4256832100f2029c35287c10eae1aa43db87410d7e378c01c86a70f8619ec34c853f030a005409891211bf60ef422a46bf873e08261da83af1bd900c60488031206a08246f943d199be34bc6b2420981220c8401890350c8a01d421085390a7e0bf403c842f08460f441eb8ab5101a20444548dbd21c6385c35c86bf08d21f043d28d2b15b6031436a86f7048205f410482571b5522a621083170c1217f4454913119ca35bc15882c5146522a618b864b0c1217f4162880f115143f618b864b1b3634841a790f1867a2a8a81ac64500ea108429c853f0856109486c867d1c0a44ec69182451b3a0cf403490c102f900c61908031206a347c6f95035806201e405386a90f6e1af40488de521c636f481a50e38c8a01d46f2853d095a339486bc0d9023140d6322809100ea379429e84ad064201e46b181850a3e454c672451f80f2147a6f2c4411c0100c61908079014e1aa43db87410d4e1f0c37986a50f821d5c17e809100ea19140188d1f206a14f429c84ad0a7e19f41cf83a500260d5c1058de50cba16f4557845b078e381281ac3210062347c81a82fd012210e470281e31b3a178c32e8ae2a1a7001c03350398a7e116a81ac031064201e468f8d651ac3440c81a4031812235840188e0d1c3b11046de4031864201e405386a90f6e1d0435387c30de61b1c04880750c8a0e6401880c3049e387429e4d61a0720c8403c80a70d521edc37480911ac238346b28dcd88821b726b0c32100f2029c35487b70e821a9c3e186f30d8e1a943e0875705fa080418b809100ea19141cc8dcd1a86358429e8253095a1a0c1d35039812240e412080311c1a432622085d880630c8403c80a70d521edc3a086a70f861bcc36386a50f821d5c34682fd012201d432283991ac20ecc56f839f07ea0f541fc84ad00622044104853d043202c422080a1192540e604890391132383281cc32100f2029c35487b70e821a9c3e186f30d8e1a943e0875705fa024403a8645073237346a18d610a7a091470ec4ad1bbe0e7a6e6c0750c8a0ecc56f839f07aa12b4105853d030a11046b74d6180ea19146a1853d095a0e7c1d383b50afe177470e4d438872110470b4adf8c8a0ecc1cf90f108a90c8604880790c8a0c84042843d07de0fcc1fa802d06ba2b7c4a29185042e085411f82191a8638046cd8de3085200e488691012191350e21984251be245cc2c0803920de023a4a2c0850c8a10f41f9835d00ea14e41f78317025a192c3248d7b1af210cc21283af1b1636040d2918d08ca31ec0b382451a1e0d3c0a78d71067a251256fc64500ea10f429e84ad010a0fcc1ae8355005a2b7c5449185042e08fc05386a50d521f043db868d0e8216046a190d31ac5350e1cf83a7075e16146b04adf8c8a10f404283f306aa35ec8498d428643024456f8dcd064210cc6bd80831512458c6979106864337340488079014e1a9435487c10f6e1d5c3a08321215e35f46bd90af0c8a0d6c6a1843903c636046b885e30766116c878839e9a8701d4322853d095a438c1cf43219b9a024481c83211a8601e46b180a721a7020c35487b70dd21a943e087011b36432410c821502fe071c1588cdca193096419e8d209a8701e405386a90f6e1ba46a18d652206072c1588cde9a8701e405386a90f6e1d0403a864506b6350c86780c30a7a12b4864839ea19f020c35287c10d1a085c0c58d2d006e019c864c3b51ad5350e1ad8083014e1aa43db874100ea19142c283a7095a14f463bc0c3042e0c8e0bf873c8643020c03c80a7047e08a419f8213042e08640bf83211be61a9c3e1867b0d4a1f0434c80791a86321c01b8322864301e405386a70f8619ec35287c10d3231dc01b8ad51aca31e41ad832098ef1a9c3e1867b0d4a1f0434c80791a8a31dc1ad803306430c84045503980f2029c35487b70e8235f46a98d7b00ea19141ad8585074e46642568d811f9b10e429e4dcd81222b7c18b86090bfa362c7068083151235bc6e683d7058a339440780d9056234ac5198133203d37366c58079014e1a9435487c10f6e1a343a08dcd1c0137be25690309b9b0d6c6e68ddf876a38726e6c08300ea19141cf8067095a00cc01b853d1926354406190ce83bf1aa43db86e91b16020c5448d6f03be06040e382b119c92b7e2208adf1b7b093c0e24adf9a4a2b7a697c2b1213934966808df31af6108c8bf8df69a0310ac2128d7d22fe381256fc44100f2029c35487b70e821ba456f8cbf9af62ffc1258cda97ff358c6bd80830496432256fc64500ea110429e84ad15ae0d6c1d3839f0afe0ed42ee824b1b092b5e6be917f22f1226622091308a3f0364193c2b12061024628f8091064e37f444c86f51bba387c219807900ea029c35487b70d7a2b5c6b6824d066a0a9c8358ce295af10cc03c818515ab161439e46f580f20bf470f86f50c8a37f42198085014e1a943e0869915aa369c8698ad71c26069421b85cf19212b5e2f18ae30b922b6a56ace1f1bfa10cc05386a90f6e1ba40f18e1f1bfa35b40c28585039a))))) (q (q (q (ReplayFast.packedGroup 6 0x19146b5853d095a25026b5c03100f2110421e8dd109ca37542c2835b233235ac6edc73f15bf1f0c3a743df87be276e2108425085244c470043df8732111403a86490c8a0f7c3e4c5570a7117d604283ee87d30ecc1d243df873200c403c8441087a029c35286a70d521f043e187b70eae1d3c3a083df1ac635946b7835b13b62b7a1efc079014e1a9c3e1874f0de61a943e08699087a030c05b803107d20ecc6f28df30bea0f7c1ed85ab000e1f221f4c079014e1a9c3e1874f0de61a943e0868d0bfa11043028597087a00c41f48df30bea434c1ed43e980f2029c35387c30d8e00c432283e905fa04f456280d90b0a33921f4c079014e46740ef439987d20e646e84bed884e37f21ccc39907d200c48988c86955b2ab45f64db5814e1a943e0868d00ce001439e439987d20e646e84d6ba26a0f6c6bb83f9067e32021ccc3e900620e6465045458a8a148a293c6610a4d32860188c878c8a18142fe8dfd1c02165c3308bed17d22ab62de8bf08733108406180b700f210fc6f98d63014e1a9435387c10f861a6436386f30e9e17d41ed800707321f266bd833f0426321c10c808e8beb02c405b807907ea0fdc1fc8de3190e0cfc0298d7b0bea02821f4c03100f2191430285fd084a0ecc1f491310b2e1f246ee8d5f09ca16140538be917ca1a9435485bf0f821edc3ab874108b614641d247c987d2109403c87c9014d276e89a83f91aa60cfc63c49438cc22fa23e4c425076644c435487b70e821a9c3e1874f0d4a1f043ab868d006219143e48943010a0fbc1f983f506aa115c87a919692870ecc212803100f2434c8cb91030b0a0f846b68d0d0b7a45923e4c4450c92154c01886451c3e34ac0ef85471b690e961cf83a506aa0d6c49d91031c190fa61d98425006201e432286050bfa0fa46ee8d5f0f9213942cb8585014e2fa45f286a50d5216fc3e087b70eae1d0422d851907491f26061842500f210fc6ea909310324662396cc81067e35da1f4c3b3084a01e41f480a70f9201e405386ab0f4a1e0c35387c30d8e030c05b8031025a276c8bb872d042e12dc0bf8ad519951f2635487b70e821a943e0868d0766109435f43e9884a01e41f480a68d3712c46b543e9887e030c21286a70d521f0c3db86c70e82024440c9196812300c403c801106b604f417e8ad680631a6c556803107d209340e2819c80632ab4322809100ea1a6c29c812d00c2192c324803120f63fa40688129064201fc3e6816702661f22018c69b155a09042ec80750c8a024429c86f70062453c4a14aad955a0fa46ed8ca09bd31b540be4ddb87d2365e03a86090bfa34861218333066a2ad61a482c0955b1a6c01884e523120fa2519d13d09c91f663ec86630fa90fa601883e91ba1250e048864500ea1a6c29e84ad006201e44a0ccd901b224ae053909f02310fa6048864500ea1a6c29e84ad006201e44a183e91b7a13940ce84331bb60ed44c843e98d3600c4048807912821a6c0188aad0d36250c1f48a330856024432280750a7200c4096864b0c92191c2ec80b504a2092c6eb8d931baa35dc0d283ef190208e40b38d1b08ca053c10e892a94671a6c0188a33155b0ed48c48dda9467024432280750d3614f425680791323029c35286a90f821edc34687410d7f434c1cf43e99286191404880750d3614e429f803100f210941d983e91b7a13940ce8d930bc63faa1f4c3b3084a250c322809100ea1a6c29c853f0a7a12b401880791322139405386bf07d126461d984250bb209441258d771abe06144c8839f06aa0d6c49d8dd493231d143c286ed0d0607224a1c1e30d3600c4048807922622506272843321262046219864500ea14f4256881106aa0d6c49d91030cfa0e9249dc645115302141f948118866191403a853d095a0e7c1d383b50b0a35aa1f4c4330c8a1a9435487c10f6e1d5c3a08455073e0e941fa835507d2440a34dc075018600c434d8dd1066a0a9c21080792152337234dc075018600c404884390d36375c19a82a7084201e48548ce08d7f1aa43db87410d4a1f043ab83b30c8a0d6c8cc839f0b0a12b46ab85330bc640e234dc031012210f421080c300f201d434d8dd5066a0a9c8548cde8d37108403c80310122110427280a70d521edc3a086a50f821d5c1d9864506b60e7c25685330a7e177c22d4691856217862d58a3288bb10e46fb432180be090406241319c0a385c2d586050bfa17846b34031812201d432586450c8e0c8410082fd006210f429c81310d7e117437b8d9b0d2244346de90fd010e087470085cb04722662348c4291b7a380222ec0850c8a024421e83f306ba378c03a85390a7e0fbc1fa8201025a192c32486470d3644c46cd845d221a021c10e82391a42059c0a7892688bb00e41dc80670d221edc3ad85e508b91a6e21e812d0c96192430285fd1c02165c214910d010e45b40b389410d36250a35fc131012200c421e832105fa10cc21286bf1b7a095e0428645087a0fcc1ae835500ea14e41f782fd04020c5c3258647226220440d2846504720d3c4548209155a264412b8a929153192c324812d02ce365c63e8d13075e24ea408c0791ace37a40c28039075e019c34687c10cee005406c8ce08d7f02143228091087a0fcc1ae80750a720fbc03c812d0c9619246f88fed22e6385c1d784651a56059c49d41318c8a024403a8031087a) (ReplayFast.packedGroup 6 0x202c09e813b001e035c0a582050432087410d913b197632346a48dbd00aa02c404e4581849e42bc6c0852788760712048c39900f2024405386a50d4e1aa43e087c30f6e1c0436386f30dd2149c2c08dd10062036c100845d00f2191417e8ac7027a003c102821d221a1a0c408d05b1add1a0e03c803105fa191456590c5102245ba2c0c5271ba2149c6b1852700f2024405386a50f821c041cc80310c8a1a0c2c08e01155a204632285c90b862ffc56346838a4e35ea2c0c083014e1a943e08701222e1cf4153817f03d6085410c82588a4f036c03c8091014e1aa43db86e90d4e1f0c37986c70d4a1f04346839900621a0c293858105fa357c4f184e48b0317f43028597006201e43228ac71596202c09e813b158a003c06b814b0b92081466085810432087402b8c930d37032c04e45278bfa02443028597073200c403c86450a4e357c6bb84e5010616145f2873d17d205fc2df85bb842a086482345278062024403c80a70d561e943c186a90f6e1d042dd8d6f1aa61a6c40885271ad91a6e06190ce8b7700c40ef80db01221a0c2fe86050b2e01e405386a90f6e1ba403a85bb0d3644cc05785fd0c0a165c0188645155616146f28be6955700c406d868300f2029c35387c30e9e1a943e0868d0c8a160429b8e0d06b60f1c650469b8c8a362c88e8585158a0c7c5f445bb8062036c04886830bfa18142cb8079014e1a9c3e1874f073202dc0618439086e16ec6c586f50b0a3352341c5fd0c0a165c3228d670d36385a048c0db00f2024455d868315562b5c8c08d5e95af01e405386a70f861bcc36380db15760e64018864505fa202c09e813b001e052c1028219043a086c8a98ad69557036c03c868301222aec8c08d668d07036c0488abb00f2029c35487b70dd232fa048c0910d060e6401880790c8a029c35387c30d8e1bcc5558d5f05fa202c09e813b001e052c1028219043a086c56bcc7921e634b2555c6a90f6e1ba421d86dc8d07077c1cc80db0062192c32286090bfa359c6eb818505fa37b410d8d4903e60af41a581eb1535024601880790c8a2aac21d917f1aee029c34186a707520ebc3e18d790d8e1d3c29b80910bb22b5c0578ca187b62b261fa847095570e6406d8d671b02375c041824b0b77085c109817f043237b21ccc1df073219e41cc831701b6077c6d085bb14650e660ef8d9b03be01e455580a70d521edc3a080db00622b248578398959336ac6d08ddf08722042555c1df01b636848bf8399994235c206dc0db084210942148e0123120e62224c2fd056228b21ccc4250852380421085d9049635ec2e980310c8a374417e8ac90892167c55540db83be036c33c839897ff0c6c12f4399873235ac5ff8dd1215e036c6b580310c8a38046bd85e305fa2b225ffc0311ad6036c5ff83989bdb01e405386a90f6e1ba40189049038e0a9c0f54de38c8a178c3308bf097ff18142fe8e010b2e378a1ccc1df1ad6366a06dcd6b00f201d406d8251066a0a9c85f8cdc81b735ac018864501b642bc6de84410731036e6b580db1ba103768c08d7681b735ac2dd803100f2191405386a70f861b1c5ff82fd158e2b2c09e800f01ba036c6f68ac50ac218943d6c5870f5a1e5a6f6d1831ac52ffe03c8d6b014e1aa43db86e9197e01e406180a70d521edc37488191ac643145ff4de5a1d22f926f1c5e317cd377e2fe86050b2e19146c98d571b56369c6d2c6610b0a2fa26b5c3b300f245d2650c07903be029c35387c30d8e080401890ef027a0364668468380f2354c3418db497db16fc5644beb9b4a369a5f3c64517e22fac2e48be68def2fb42108241085610c437b89712262436237bc6451c26381437b853897db1084322842508462fb429c86f71be5117622e8d7b194237446fe8d218c8a0bf43308aca9943380455dc43b1bed2506220843b1c25210e261853c8deb00c403c8e1f1b0e1bd470583df86b644d21d2c64515962b0c28c8aba83bf078c0ef43999ba235ec4a08dfc83bf01d430485fd1a42077c0188399226237442728d5f0c8a18142fe83de87330e640ef8dd71abe00c432286050bfa10ec6e885970d3613920efc3990062077c21083a52262210c643c645084201d429c8031025a192c32490d91bee02141f781a50a6e11940b38de322da37ec1dd89529087191421080750a7200c4096843321b2385c04283ef12e214dc232823f0412453455543a5874a201470f8433190d0e96210913083bf0e6403c81df108644c405386a90f6e1d0435e83a51022358c0ef8399108601e403a8031014e1a943e086d50c8a14e429f853d095a18242fe851f058a331c0f5817c874b191403a853d095a438c6ef83a4908700c432286050bfa10e42208d4308ba359c1efc5970d35077e1cc803100ea19141ef913103be35b46b38d6f0cc203445658843108a031417e914a83bf01e41ef913103be029a4edc14f206d077e01886450c0a17f42cb8c8703be1a6e2c28be517d216fc5f343df87be328403c80a70d561e943c180310c0a17f42cb89db1ada35bc293c69b0a4d276e03c80a70d521edc37480c3016e00c432289db0b0a2b145f482fd063e19846c390c70399276e03c80a703bf00c43228e1f03be250617e865f15950f7e061839900f210fc21d8e051bee0d6c05386a90f6e1d0440c83a1076a38421ccc9db07be357c1cc807900ea)) (q (ReplayFast.packedGroup 6 0x17f43028597006201d467f8d0519d6340c5e080d10cc21614041823f10aa0312048c25721b200c4221814500ea191430485fd012202040a4874f058a034c11f8783155601ec05386a90f6e1d0435e83e9155a12dc8484091a1b200c46828ceb19fa1614048474f8c961924322874e978300c48a8444383c6110a5ddc07b20612b2e666901f1a1d2aee018814500ea33fc68289712251110e01884431776030c05b825700ea19145658cfb029200a40698217157625c46fb4bbb818602dc018814500ea191421c8d43087a33fc70281490b5600a410b8d80959717f412b86050b2e110c06180750c0e2b2c4b88e171ace384c2c2866119c2131c56bc4b717a52b2e12b80c3016e01d43228acb029200a40698ad5842e2aea3c1c5fd0c0a165c6c389430f052b2e21080c3016e00c40a28d0519d633f4894807d042e2b1e0bf8ad48887078c2218421018602dc03a86450a8a052401480d3042e35ec6b18cdd00f62b16158909a95771084018814503be01ec05386a90f6e1af455685ab1aca174466f4aad99ca17446b741df8842030c05b81df1aa6333403e82b1014e427c8824545806233ea221c2570a8a078c08ec0c3016e191403a81490052085c06986090bfa0b1408e843d088520462d58ccc8887108401881450886250c03d80a70d521edc35e88110b0a33942e8c2b1022d110e2fe86050b2e108406180b7012238346b281df19be061403d85d0823b18242fe82c50c0a165c06180b70c8a01d40a48029042e034c01583b3088a108401881450c0e110c26383f107ea2aac08e8bc100f6029c35287c10eae115c22a8547155a16f46954aad8c8a2fa428c8bba955717f430285971c3e361c6b68ce300f616140c285d185624264542411d876600c40a2811d128601ec05386a50d521f043db87570e8211542e8851519ca254e1938d6e9287362c2c28d52823b17f430285970f0601ec08e47839b16354c666866105622a122a2c421006205146828943215e409c894843d1a06029c33086a50d521aac3e087b70f4a1d5c3a087830ba215124a1c0311a0a0ecc21081450c8a18142fe859719d616144a99129087a340c4a0894292a700c419f90db18e525060188d0519d616142fe86050b2e111421084431a06198442b811d814e1a9435487c10f6e1d5c3a0811c8e9f020482f8149003e037c3a780c484af44c40188441087e108405b825700f6117412280750c8a029c35286a90f821edc34686bd155a2aac67f89410292254c6704aad806201d43228cfb0292037c8848cb4955700c403a864501b633f4705814919be254e0698945896e0462497c031088210fc21080b700ea191406d8cfd1c1635940a48cdf01a6202e158892e84af117412b474f819205aa37ac065073e1a6e833868c88bb10ec89841a5806201d43228cf71aee02040d24257a262091405b843f04ae077c03e8421048a029c35487b70e82036c4a088192142338212bc03100ea191467d81a51af5077e01880750c8a33f46be81a5a162052206dc819012301f484991988063077c0188679012200c42109188806302440ef80310c96191422e81a50a46036c17e8ac71596172c1a78d2b04130cf454d40db8122069440280db09ca37742198c86834b1d3c0d2824f227506960d28dd103be1a6a0d2c74f0dea11740488421006204b403a864b0c921914215843104ae37746ea85391a3602140d2853707de11940b38c810412053c4a94257812210c421580db03be00c417e880b04ae40d2405c2010c9619143238e0b034a08e4648821d13291d3e22e80910842036c01886450c1217f46eb8dbd05fa359c67082b1058a28b237ac091084236f40ef8d930d3700c432586090bfa0d3c341c2c502e707ac0b9445d8122036c0ef803108ba201429185810866321c6fe45cf867a05ca2c0c64b0c8a18242fe84e51b16020c544834f1a560cf40b988c50a4f0b8415e4523993e36aa22ec091073235dc6bd84311a0225146c34399a30a3492048c1df012219e4048825101b601d419a8399227a0a9c03c8d671b7a338455d858312810e661cc80750122094419a82a700f2446a1ccc09104a20e6406d913d00ea0cd41538333066e36040418a890dc2085c6b3821902fe41da048c39901b600c403c8091215e029c35387c30d8e1bcc3a785270a46173c6e8845d00f2191417e880b027a04ec2c0800f01ae03640a582050432087410d910d22d61a6a2e7c5230a4e036c03c8399014e1a9c3e1874f0d4a1f0434c80310c8a1a0c6eb84e507be375404281a5086e173c64046838a46149c06d80790732024485780a70d521edc3a086a70f861d3c37986c7006201d432282fd158e2b2c405813d0276004400780d70296081410c821d04361604341869b1a42172437a83a713c712b429e469b9982324c6a880550d351a0e322803105fa202c5658079016210e421b86f51912198404e8cc100aa35422c0c64515962b1c5f68e168a4702448578d7b0a4602448578d770a4e077c01880750c9616040f5834f02e5160685780790c8a0a9c5e08ccd0a7a03646f74523812242bc06d8d811aee149c6c580790732029c35587a50f061a9c3e1874f0d4a1f04380803108721bd433085230cea19c412f452781b601e41cc8091014e1a9c3e186f30d8e093c2c086830a4e375a341c24f01b600c403c864505fa) (q (ReplayFast.packedGroup 6 0x1ba487d833481b7365c048c03100ea191404880db19ee364c04081490056034c08e8dd507e60fc46e880c3084210fc21b843d07ea0694272807b07a2029a17dc42b1ba1047606d803119b233dc322808100ea052406f8caf22121a343e086b90d4a01f406980a70232108421684ad0a7a377206dc09101b6047485781df0c8a021401880750bfa181c17d8e011b3633ec6bd814900f600ac1f983f1084210dc21e83f5014e37dc6fe84c70d4a178c6f186610f822f6c3ab851508b10bee322808500ea17f430382fb20be052401580d301be0fcc1f88421086e10f41fa84c706420e6c1e880a700f633344178d8687a31a9435487c10f6e1d5c35e83d119c2251470943d18766178c22b439b9b16330470b807b006a2712190c14b006205146d38cd117d6329c6b88dab1b421984595803500f60ecc101907f1372026c63e42fb806201d43228cc3204e341421980a70d4a1aa435687c10f6e1e143ab87410f4e0bec49d835506ba33e41d7839f095a12dc29e8d0285f700c4682843319e210dc21e8cff1a060bec6f141df887e36f208ec54501b6019c322808500ea18242fe860703be0524162802b07e6047421b843d19c2359c70b8e13098e0ac433084b714d9077e03380311a0a33ac87c843320aa077c49d835d19f20ebc12bcdb50d0e07ae00581c883bf00c4682843321f233ac32285fd0c0a165c21b843d03be33fc4a0883a80cf00c403a843f230a24ec015835d204633e467d8ceb19da00e41d780670d1a1f0437286dc81b7036c0f590af1782191404080750292037c0488031028a0fbc12b80610c960c847008cb91afa00d403d9169014e172c1a7839b067a048c465432181b607ac8578bc10c8a020403a814901be0244018814507de0184325807d0642029c21783d7069e34ac091833d11890c860188145215e1a943e0868d07a216ac19043d18d4a1f043469109198107ae1e880db01220fa430485fd058a00c40a285bb040207ac291842f07ae16020f5d14500fa191404080750292034c05386a50d521f043db868d0d7a2ab42e881eb205a018a0f5c07d014e1aa43db86e90d4a1f043808699043200c40a2825b209216f40f5873d03960f5400281810562023c664822d18e1174666885d11aad16ee322808100ea0524069885712a50fa60188d05178233c467e8ceb00fa10bc0418031028a029c35487b70dd2330c1589117038e16f40bf85ba84af036c0488031028a0fa485783ef1782191404080750292037c86c878304ae35f465c807b006a029c35287c10d1a19f403242578c8a01d42fe8607108601f405386a50f821b543468031028a191404080750292037c82f814b0872095c2d58d2b10670cf40bb47839782191404080750292034c86c8031028a1e0c03e80a70d521edc35e8811106616ac8bb8118906725146c34811902233923c1cd7d19be382c03d84b712550fbe6ce8d710b5636aa1f4c0db1556191404080750292034c01485fd0c0e2aec42180db155602043228075029200a40698abb21b220cc05386a90f6e1af449780db01222aac4198645010201d40a480d30c1217f416290d907d20fbc8a282190f0520ce30385fd098e18142cb807d1c1a337c7059103096e20ca3c1c5fd0c0a165c42a9049208e161486e8319222d0fbe6ce915b19a22fac03e903087d32aac040864500ea052401480d3157643641f7878307d201ec6b04abb81862b52555d0d90062341467e8ceb0b0a01f4018873d222e06041548ce903e633ca0efc08318ed036e06d8dbd03bd264e158811e83bf077c2a2cd631a5e33720efc0db1b7a036c0ef85d904960f441f7c35b085601f4322808100ea052406980a70d4a1a9c35487c10f861edc346867b0d7a1ba41f78545125f332c62a81188a8b191404080750292037c0698185002a00d464a84438562412a1f7c645010201d40a480df0643442465141df81b600c467e8dbd006233ac2ec824b19da0614215807d22a5036e03a8645016e108406d814901be077c6f98cb500fa00d484541df818602dc322807501b6052401480bd03be164430485fd03aa079c15f42579946360401a915483bf030c05b864500ea036c0a48029042e037c069843b0842077c03d80a70d4a1f043468257221232ea12bc0c3016e191403a80db029200a410b80d303be01ec49740db806210ec21080c319fa33fc06d8cfa812300c40a280750c8a095c0488cf709ca02040a4914900560c8403d85ab1baa0fcc6e88421086e27146eb43218122069411f8d768123095c03a86490c8a191c2218091215e09043a78abb1782111404283ef07e62af41904091888600c403a86450122151404283f319f600ac0a445458122095c2218031028a01d43228545010205243a780d3047e254c4c985ab1be5264e42b8d7c92a733946c58d6f0562264c55648578c8a020403a814901a600c40a2807d085e16ac6a98ac519990fa6322808100ea05240698d8b1c3e2ab403d880521590246221864500ea024429e85fd0c0e130a048c5fd04ae18142cb8443006201d43228091010a0fcc015835506ba408c67c8d051a0643e41d784330cc20e8442b9092812317f412b86050b2e110c018814500ea182430390d901220fa43a782c5098e08fc3c1807b10aa16ac8818e0b19be198456b48558c8a020403a814901a633948bb895287d3) (ReplayFast.packedGroup 6 0x19c29c853d0a7e12b4343852105fa061436386910dba1ae428f8cc68dbb10ec19e8aa307ae454a363c11d0276019c325834f0876191429e85390a7e1a1c29082fd095a1a4435686b98c1217f41eb8aa3058a203a356c51f19a11486322843b0a7214fc325834f1ae2343c6c2833d0d22148455183d5152a10442328d7b1af20eb454946918c1217f4341452180f218242fe813302f61b6c3d286ab014e0f5c16285208d0f12b403c864b0c92191c11c81670a8a0bf40c286910d0e1ab463a821d132e08141eb903c8d5b0bf4343833d20ae2a8c10e83d70a3e31c2348c2fd006231246898c7d029e249c49c821f067634cc0f88d8e8a8b01e43228d7118f6343c0a7833d02f6252c4a386db07ae1c5a033c64b023a0d3c03c820906421a4417e86ad0a8a139c694833d15460f5c05386a70d561f0c3d286c70de61cbc03388b104360aa46a681f11b891ab633e8da68d23021c325834f088a18242fe8d711a1e45c433fc2c50b9d0c8632586490c8e08e40b3832105fa19fc34384e71a5245f464846878c8a2a6c4ca833d043a31d233fc6451a2631f46d3814f09ce24fa190c6451ae231ec6878d87029e0cf42738946841300c43228c45189230e47f182fd041104ee09d8d5305fa04746ab864b0c9219141a78d0d067a2a6c27383211ad919f6273854583fa0f4632586090bfa0af41a58172827704741e8864b0c9219141a78545064204de06380790b760bf40c285e10d4e1f0c36386f3040a086486f814b027604dc06c91668bc317448af8e128ba3108c05345bb8c92154c3228d711a1e361c6c08583867a139c2a38b0a8a8b192c08e834f0c921914323841b02ce0c8432586470472192432285530b060bf42a284e7127e2acc5618a9b132a02240ba8c748b0719242a98d7118f6343c6c38d8107f20cf42a38af487a300c462282fd0c9219141f4832188821f2208ec11d016602fc05680c1064233f403e85c522a23414114833f042610bc6748c73043200f40ef8031186a0fd41fd83f919f233fc1e4847086430c840188074864300c419081fb18b90c861e8864b0c9218242fe82c5064208a419f816703f601e40188645188230cc6358c39187a30ac158842f007a053c49990e707aa24c2190c6090bfa0b141e883208b0300c4325864918d63f8c6338c391a42311419f816713b630aa048c4e71a4202422a2cc911a52384c0a783f912790fa63248553006219147f18c6718c230e42a38ac2864307ec190439b85fa1782190c031188a0bf41cd411d806204740fd8c34823b00c403a811d010608fc10b802104520cfc109821907a201e40fd90d90062317419083e9089303441f9c43901890fa62fe86050b2e00c43228c4118d631647f18da518cd0f4608e833f0c9218242fe86470c0e117420d83e908820f446818cfb19ee33f46758cff18e60fe41628cc3098e0ac425b8a5687a304741f484410c8e192419f845d0836080432285fd0c0e0f446ea8dd70e5a37746e883f909ce336426384b716f10fa611f85d887a301e408e8201113234941e88d6519be37cc70582b10b050f4644c85fd0c120b1403c833f08ba020c11f821702fe084c10c822907a203641f484e704d205ca1f4ce131bfa3534648835b007a0fe404780150cfe1a721e8c6470c92106c322916719c231c41fc8ab316fa0c7c52c43218062318461e8c2b007a0fe40efd0e5011d04760ef811d0c1217f416280310c0a165c1e88c511baa357c6e884e519b216142d5832114fd0f462fe811d0c0a165c0ef91510c120b1417e83d11aca337c7069103056228c21e8c1df023a454430485fd058a0bf40fd839a874b347c6b7439b80623104619869118d5077e08e86090bfa0b146bb8d53199a0ac40ef42b78302071a0efcd8b0c0a17f46bd859712861974542411d8c1217f4162811d19ee33ac66182b10bfa181c44c8cfb098e340c25b865f14d9047608e86090bfa0b1481386450c0e226426381df056e37546af8dd11bba336425b84e714ce0c8615681f71b5d0ade44c913108ba0bf430385fd098e108432485530642459c15b80d91aca37cc4058e0a8643191451683a512ea35b215bc42109ce459c6b680d91589077e30485fd058a00c43228c41186631447f18448823b18242fe82c51aee35f46a98ccd0562333432285fd0c0e22646bd84c71b0e12dc2738a668123387c324809081b7099c06240918aa6385c32282fd1a422b0c2a38d2a80eb07ec6284067840a003c0c2813d1aca139c6b6403181220474033803103be0672018c067073601d408e809100ce09344b88335054e42bc0188cfb204e330c67f86f70766029c35286a90f821edc34686bd21760192033c11d01b602440338678823b024408e8075049a0cd415b83330c960c841a9839b8c8a020403a814901a6417c0a580912256093419a82a706660cdc857805f0e9e2b2c058842100f6418c0538c9b006a45a2190c091023a01d41268335054e42bc0188cfd204e330c85f842b19f506968348ab522b1047606d80910cf20474210918901210476048811d2286191404080750292034c014905f029602441998335042e0cdc1538acb00f6029c35286a90f821edc36a86bd02ee045c663411d81b6024418b803119e233f4675811d085e108c5198cfe823b00c467e807d012201d405391110d522f0467687b704a2)))) (q (q (ReplayFast.packedGroup 6 0x108c05386a90f6e1ba404881cd02fe061410b8c448123091440c40678062019c04881e9186904ee10d8d36823f00b41c9411d848216442ea409180ce024401881e918a10246325811d069e019c85780911b3a348c6be833d05fa2aa4551851f1c3a047c706413183b608d2048c067023a192c1a781e9215e00c462482091c3a024208ec067006204ec03380310262047403381e1215e00c46358d1f1889047603382412192019c018811d02770784628411d80ce00c408e813183c2317208ec067023a07842c0411d80ce42bc22e81e10062311417e83e880cf019c6758cfd00fa047467b8cf1028a192c1a78ce7067a04ec09891511a0a020c21780a70d4a1f0438090491a7e08642de8323042904c667b81450c1217f409883d70cfd04c603e80a70d521edc3a084410c8a17642e980bf0afe14f40988cfa827704740338cf119ce33dc19e864b069e33ac67e807d0c1217f46819033014e1a9435487c10f6e1c04374813b057a33cc1548d3f144e293c3fb85cd222e0f4c061857f0ba6341209dc03103fa30d206ec04d1fc9019e033811d1b2637540188c5100f2191468d80dd09ca453c05386a50f821b54380813b040a36bc1a1825f0bc6375c1e682531fcd081601889868277346c03c8d931abe453c05386a50f821c04272864b069e37540188c510c8a377427381f503fa34ec6d7818106861cf412f85bd162103766c98d1b0c960d3c6af807901ba36bc1a182051bba04ec17d80a68277110409d85d9049635da102c0790c8a10b42739049102e2a6c588821904063f646bb40dd9abe00c462880dd03e234ec0c084410c8a17642e980bf0afe14f40e484ad19b21bb406c87850d82046209dc6a90f6e1ba46e64131895a430a06ec0791bba10b4098917f08760372098cd1b1b263774273864b069e19243228dd70aa6151c1a38b0a80cf04ec08e80790c9618242fe834f00ce02cc05f81311aca36747068d23067a0b1466f89010562289c52782fd0b9616fc6be8c7f212d04c603380bf0166192c08e834f027600c430485fd058a04c410982051a1a344c61c8d2b198e0ac4190833903fa345a102c2190c1217f4162817300f2081419e890107ae4122102c6090bfa0b146ab8dab22b60d0419041318c1217f4162864b069e04c41028d0d1a1e34ac66382b1073508160b98079067a24041eb8811014e1aac3d2872f040a16ac1e88d52840b35bc6c582b1116104c61f790ef22ad019e325811d069e04ec03c864500ce36747068d23067a04c41028e0b074a14e412986db0f4a1aac38380a70b8234fa1d2c421074908166918e0d00f219144028661014e2c5c55486a502661f0436a817b0a863822098cd9d1a460cf4706864b069e35f417e8aa31552047e2df8aa480cf192c08e834f0276019c08f8131040a148419c8d170062444a290cd2b1a1a18242fe82c5198e0f4615883218cba293a102c0790c8a0cf41028d6f220e0c8429c865b04a50c866b786050bfa10e46b385970641081619e80790c8a081421780a70d4a1f0436a83a504a614e21d2c0830186084c10c9048840b0cf403c8645040a14e429e84ad04a61b643db86bd19ca03644c942538a7e05f2102c0830186350c1098219208504c6325811d069e04ec10283a504a604c46b643a58cfa34a2129c64b069e094c325834f02620cf430285fd0b2e37f42c2865d1661094e03c8e1f100a139c05383d10b9e1aa415387b70dd207c40e381811aa10816018864518d630e47f18c67067a198458b411f8c960d3c03c86451aae148c6d581311b4e0814129853d095a0e94668915b01b226ec08f43a5810605fc0c08215045a34ca129c0830186085c5638d9a840b191409b80c30a7a12b435641378106192c323906d042504c630485fd09ce1a0a033c64b023a0d3c09d80790c0a17f4129858300ce024402e813700fe031c06284390b2e148417e81310ba21a9c3e186f3040a06141d24205840a082c10d85ab03ea3542290cd8b1a1e360419e83218bc6429209bc11d0276192c1a785830c92191c11c8167026e1a44033864b023a0d3c3228321087214e429e853f0d0d0c8608e813b0c960d3c2c1864902ce04dc0c282fd00f20c843e186a70ba204c60988df686430bf403c86f31a3e081410e8c92826f343c63d833d029e15143338950812300c46358c45187216ac17e90f080cf047409d864b069e1484104809100ce16ea048c321041204dc0488d6c8b0735c468f8daa827704ec125808304260864100811d00f2160c6ce8d23067a0e648244583823a04ec12591270c8e192c041824b0426085c0c5823d02fe008410c820100f200c41cc85830882031406386c71891160e325834f00f2192432286b90d8e031c062843b0aa617846b38d0d0b0635b22f0c0790bc21aa43db86e910320722363c031210230e235cc0310c9219146248d131b4e031c27380c50876154c6d0854716162b0c18d8be28277171409d46919a1a45f463c45bb8cfa35b2290c64b023a0d3c6a980670b7504ee08e813b1afa0bf46ce864b0c8a0d3c691833d1552147c22085390a7e05f436d87a50e0e199469f451f8c8a2a6c55486491c16145c2a88a9c827704ec21d811d00f2192c322834f0a3e354c6ab8d0d05fa0cf45518a9b07ae139c0538d6d0d4a14e43e0853f1bd1147e325811d069e04ec21d80790c8a) (ReplayFast.packedGroup 6 0x1dc83f4687884a465a342c077234500c60188fe2811f01dc047420780f6081a09cc079027104f603c813c811701dc04543dd80fa0f721edc07d07b5023603b808c841701ec10543e180fa0f82341c7bd0f3119fe3e287528cfb1edc3b8467b8f6e1ad233bc7c1225d12963e084a48cc31f043a6465f8e661ca232ec7330e29196e39986fe8c871ccc36945f18f0e1df22f0c7870ed117463c3874a8b9f1e1c36845cd8f521e8a2e5c7a90f3517063d487548b771ea43a445838f521e3a255c7c7095516063e3879c8afb1f1c3ca45638e621dd22a2c7310ebd148e398873a89531e1425445218f4a1dca28fc7a50e3513f63d286da894f1f0c25344fb8f861cda27cc7c30dc513de3da85f089eb1ecc2f844e58f6217c2255c7ab0be112a63c48562802b1a1400a44a78cf60052252c677002911de0418476841b020c10643eb810a0faa052c07f0149028603f80a08543186415042a38c320a8a1f6c08507d90fc604283f083ab017c0ea42178106085a108c08304210856041821488bb185c25344478c8a13da1f7c64509f10fa632284fa87b3191427a407380ba01ca04fc07f013d027603f809c814701fc05143d78c2a15f21e9c61709550f4630b84a48737185c254429f8c320a7a152c61905490a7630c829c8733184c32141438102050a0a0c0810281051e0408146867f191427e4067879e019a191c05f1f950c860188c6685f700c462e42c580623162114c0311899084e0188c48841300c462041f7806230ca0f8c0311869076e0188c5083af1bc410341a5a156018a0b9c41108e1058e38881618f521bf20a4c5b30cb105160b1865702c104ee2db8234826f0cf412c41318b6e106208ec2b120d50246338817c80eb0ab484e4067808218242fe81a50082019c19780910082019c3bc864500ea047453781fb006230cc62682ad1881047603a81450082090c033833502e21de48b384e71ada37146c382ad1fa901d602080670ef2090c19a80b303f600c46198c4d18820ab403a40a78e621d42033c5fd0c12019c160409184d21b82033c1f7054e019c020824306920ccc0b880310c8a3f8c053406780ce01041218349066605c403e809104520cfc370821903ee00c461a8c391fc630f461580d9007a053c04581390d3202fe3e086c4812301041218349066602cc0fb80758062310462285ab012231aa033c04104860d241998171018219146658cc3088e338c8b3842d00ea019c053c9cb162101d6020824306920ccc0b88cc322ce331c32586490c8a0cfc0b38c71029e251c334896280cf01f440885dd0afe413c0e640418062192c30485fd0c8e019c096807502920d2c15f8145008231746ea8d9d1b72337c4f68339144e02fc8578d7d040604c405340bf8082348c02080751b3a05246b2864b069618242fe8067057e337c4f68dd51b720ce45278a270fea04b40a280bf1afa451410c90a30b960e6470640bfa096080c83940a7930a260c18d898c808301f403386090bfa052415f80750c960d2c0eb80411a3636bc6c980a71abe42bc0ed8d771a76086c17d90a2814f0d0c0968cd900fa051432282ad1482289c1eb90a30432080c8a28d768083019c03a814903ae01f409686090bfa0afc0a2864b0696191c0b983d707aa010485781db046a047409d9023017e07c40538d171a12343c19c82ab04362612053c12d0c1217f415f81450c960d2c09b9147014d07c66898d8f1ae20aac104413b825a18242fe82bf028a192c1a580d301be07c40538d171a12326c19c82ab211d029e19e80a720920aac09d8d7483e3344c6c78d33194e0aac109411d80fa0c82020c06700ea075c0fa8040814f0cf482480a7144e1aa410187b719461af408e41e580ee088401e808a8293019c03a8149006231740f28d6503e235140c08dd519be0ac40e386e50f821c0430485fd058a367409681450c960d3c691833d144e09641018219228a35f20a4c1fd03ad0106325834f0c1217f416281d700fa04b40a2817307ae0f641ea8321008202fc05681491a1a0ac482790bc829304dc8a38323067a029c82486a504321f0486f86d5029605da09bc13702920cf48659048829331f46998d71043e00f40ef404186420204322814901a6037c1cd8d0d1a12326c15881810082071c1d2c015142a1bb21cdc6450102052406f905f02960c8c19e90608647355c6538d3322b606044dd811c8643331c6688cc9067a412410c821b228a33320ebc07d025a051404080310c9618242fe8c5118920d3c61c81d7067a45145448219058a41241eb85ce83af01f40188c49186630e419e81d7185e0354190816f18ce10b405386a50d521f043db86d50d7a05f408b8119054e14540b94321806230cc03e864520be052c0bb86d90db61edc3d286bd0d56046405384ad084210b429e8c6683af00c46228c490c96191c8a380df185608e4811821d02de268c32f8c66823b035408b407580ce04b403a81d703c201d4857803118ba311408e85ab18d50816015801907920e4203ac031040a01d2120c67302f9081603386090bfa0b140fd820484130cec10442138676423a104ca2704062612102c12d028a0204018864518823174619807d05620244635842f0b5631148a28229067e08fc10b8219187a30ac014803d03be408c1ea816f14e21984633409180fa00c4122845d18c2)) (q (ReplayFast.packedGroup 6 0x1f8e32a865302ce059402780a08fbb014c05247db8ce221223e6c55d0ae2202c3c9474d80fe020c2da81bf04750cfe19f875f016a02cc19a87cd0bb31ff41a8433f8ebe1f6c19f85d90fca1d341cc87e9016e02d405986310fce177419a87ef0b920c7c7788f8b055a3d6a3a6c75f0fca271405a80b301061fe43ee8203066a1f8c18f874c8ff31d7c3f28997016e02d405980810ffe138c09983350a7a1fe44018203106a147442e4803810602047848f0305523c2a3ffc75f10061ffc101808501022aec41e4803944e13fc042808114291ffe3f280b50166020c19a874d9e863b841568f648bb31f6c43480b7016a02cc04187ed10c60cd443785d9104e216a19fc869067e1d323fdc30905390cfe3af8997067e20c43338836867f0cfc186875f016a02cc19a834c867f12b43ed875f016e02d4059802701020cfc29a87fb0c62075419a87ff0ff2200c18f8a2702661f8a401cf891dde0ab47ac47ff8ffe20e428c88448fff145428e884a8ffb07ec09447fb8ebe0e623fccf131dae0ab478347e5816a009c2ce81d4867f1d7c2568399016e02cc04280810c0214ec19f47db8fb61ff433388068fb721a4401875f0ff6265c4e287db0fca201c09984e3016e02cc04180810ff214f428e8f0d04061ffa3fdc75f010a02043fd8abb89fe28561f489018c020e62434c66310d120a62328556904f0c7c48044f589ea20062f084968fab178427a47cb9d6e3ab40a78e668ebf0bd43ea875f142a200417987ca900309a418582c700fe020c11c82330ca616dc2da81990cd620044268859104e188c13d855d05ce1fc418287110e16160c255857508f20d941b883d110512ad62b88ab38b061c42556c27305251d7e3af8a14938b0c344e24a1585e61f323e8c5070fe91d7e17982e70fa20c343af47d185ea1f5450a802505e6005c17381091466080c3e84aab9d66053c72f4aa384aa0c5c1a74a9d8aba15c2519c08314662a740a781511d692a76519807f0106398c0a68e84953719ac4264a67810a02042808a66952b0f542d84a89893229fe1498a6f8cba1daa3afc07f004a005c040875f0289299e24183e88fab0bcc3ea458d8b1a184240fc81f0cd221ba52cc2f9132d1c962e6872494af0bdc4cb4a418b0615ba519c07f0106020473e8efb02a63aaa516c5cd0b5d289e422831f0ff5211e336866b108d285633187e290d319ac43449ed83da0d4a3e4c6190f91276e78c8f2d029e3a82342c03300ca41bc34249cb861a0d324e2c07f0102142c0b348258cde198c412474d8e9a21224ddc65706a5265e3198398832b1204261419383260654308499590220c4c04f43e188560d6c1d38ddb07c1264e1af8481072616641c644a5830212924c3c42f06b616141d3497580fa10b433b497181fa0a92115c0c9045602824b1c16d0281254e0258072929719ac3318b70928725044a186650cd22ce24a1cc270ce62cf24a0c66b0cc619bc59d493f8aba15d249ec5ab07b91b2e365869f011924e6837808a8da7010c369493381060924062492f8776125449780649263035406c8e5a925f44dc078492d816202bc2ec49298306086c103432d82da0924196492781920282480c2030b7e3db2462c243066922c6458835285e30bc414f48b18892155a44cc55b0ae1215e2be878a90ab156c87b48438a16154241dc10105d20a7a417c50707a1044e06f8140821b044c00c810c9033120c1e8481785ee0e621cac5ed0ae90e2e1c5801d0729204606580a0901f014c206835d0719202e32e8290900b18341eb47f78a02120c22e47f5890211723e4c3090cb11f1e184829e8f8b0e141eb47c38c7613023e0c5690ace00ba3dec48307b11ede08282a28f6b03ec22e47b381da055a3d8c275060d1ebe0c582108f5709a41a547a988fa13aa3a2c249224507ae3a290d10d1607ac86a47a780fa10bc33b47a58a060fa23d1c053013d1e7687f873e8f37054c04547998a1605aa3cac039075e0e843c7c69b00c91e263c48f8307763dfa3c4c3af076a3e023c3c047013d1e162db841c8f070aac08b472981161ca40bc477d81ca05023bcc33d03491dd624484ff0a520f623b9c68d00c91dc603c87ae8ed3143c32c436186c20e323afc10f0a1e059a3aac48107a11d4e0c09083125a071a3a8c27f05391d3e21386768e9b19c4431474b80660ee41fe874980ca41bc0464741a0b24192224c24302e2112239dc1710e291cde085811301c20a72399c48120391cc62a584548e5f0d5c1cf472d87960e32394d0ff0dad1c6e156906a8e2f1104368471584a23fca380c67b0d391bfe03485c708a91bf61de854b00d21be686081788def15fc36846ada16619ec85386ad00c91ad60a9803b0d691bce13a83008de30ff404646ed8a1a117235ac21d0d6908de23d82368827152c0bc415f8196057c209809e8dd300b41c746e5877a01a2371c6130cb11b762a184b302f23ff408c46db8cee4192369c49501e11b4612885da8d8f0a9c81846c580ca24b482546c1a166019211bc4ab0e1508ce11b865504651af619b832c8d73032c20880a08d6b022c37c820683af01ec10d818303ad1ab607884cb02311aae12d867304b10d861b0835f0c211a9e2f1842908ad0b0e01e82210d4d0aee15d860305851aa686683a08d4f01dc85c41df80ee077a352c07712510f7e03e83de8d23) (q (ReplayFast.packedGroup 6 0xe325c6c37b07ad2d461678a3e968f135c26c88d2968b2e7c26d8b4c94eb29d457e4ae797c211f45ce4a7589b62b9a4f3c90b11b2135447649d79402279c16689d69487290c53a483b968e20ec5a28d28968f2d1c5a88bc6968f2e345ce84d3168d2d4626684d916a12f1e5ad84cb178d34a65c984cf169534962b085bd0b5d2cd659a834c9a47134426d88d09a43234c26988f29a3f02c429a4d1b810201fc0b44ccb9996107253aca7505922c8268bc0f105fe05e2689c3851a1f0d741f64d038a1e340a521c2cb059e290a686c35d07e13426027809c9a0b3eec7e183af1ca9340e07d83d29033140440c4d01870a0f424b3c5ed0529229e16588a68f4319d44b346838592262a2c4c2a90f421a0c2c4480186da1fa4400879099ff11ec5df4cfd8cda2fe267dc0eb052928365b9866716b520164028a0c94ff29fc24e4cf985e60d4a67bc5610b923152679c4890f8533c61b6849c99db01440524ceb84e60b2c14848058cda2012674c663176520b6336882c99cf197414a4ce584e60a52671cc130cce2fda66ccab30529324666c866f1921337e3c887930cba178466f829499c306d411a4cdf8bde126a66ec3710add33664bf8669129d28365128667141933567588ebb029e39da668c43707d92f0e2668bc2999b1434201843707a2121424188a8995f0c2c6574ccb915210dc20f4cc9859629e2663c2db05751b8e18586e29987330c33486631629330e58b866f17e5330665f86650cc62ed265fcbb70cd62ee265dccbb0cca199c5cd4cbb976e19c45cf4cb9997219a457a4cb9960619bc5dc4a0f941e32e43328663180532e65078c050cd6301a507c6670ce219b46134a0b9972282c3328a0e9973199c3388a22996b32d4591c66d0cde198c5914cb5996a19a433a8c06996b2cf43338b208f3732d4337879a996b289433489f0966719bc5994caf84d208f2379d0170de5329e24d8ca38bc21e42650c7bb0e1a0acc1498baf8bde12625d3cbaf0b862e9a64fc5bf0b922d9a64dc5bf0b922fea64ac5bf0b922ea2649c0ed11052d1626884db168932463318950991b17cc32c4c898c26250a643cc871606199457f4c878cd219cc5db4c818b7a2eb263fca030cca27fa62ac39d0b0d2cee18d8abe963f2c7c339867518a92c7e59d86670cca2c7a59dcb3b0ce22c8a63ecabf0ce62a6263dc36d200d2dae3398675141527a64f4867113dd0b465e6866905a12d965b28b6a979b2f345994c79858e0e6263bc2c915590e261658aac83830e240e083d690d725ec0768bb48e331c64332866318411c6638c8c2490bf217c332866b10d5217e432866310bd31d663a86650ce627ca63aca230cd227ba639c6630cd6288a638c99518d719943358a2498cf2fe43328bf498ab30143348b1e96ab05d40aa4af58cc62c024caca230cc628824b4c0df022120ee26a84d709922d52416c66312d120163318a0e8f37198c4f94715875e3152348c62515e91a2603f871487bf00f434443db80761e6a190c42b07bd0bee0198690858b108c1ed41f782de201205ec16f17c902ee01d882c81730c2441d403181962652011c645028e00ac82e80c1115205b40204021804202ec10b801f0172408c813805d03ee07c406c82c50046191405e88a905f610ac01883210a7a12b402086c7066913c60b784f08e9b0c3c3a6415f809e057a630c58504ad31762a48178904719943398822844f06841134c5986ca20ba4c8c9910002003437a4c5580720ab4032868d20ea072a628c60f0581313606580a29893086c09b4c45887e092c2eb4c41830a073261ec055022130e6283845c986b18ac3108627183d30ce5b28b690b7a2db25b2c5c30b7e2d9249cc033127113c607384f08e2b017406387148f0f031c3c34c2f8906111a615c16f02250f6e1ac83f707b511de0c88476927324e40314805887a13cc29c45d5861e20122e9c5d3018617525ffc04d079601ca5f6c58503912cae0a98b2a97d714341cd4be98756395224bc47d092d2f9e37381c697cb13cc0a14be3854e0cb25e0c07700fa3a425bec42b0ced2de620185370fee0e32595c22101152c461b684cb1f6520b60a9808c8e03143c3fa44c780761c02018c513017a02e402e8023003e181c2fe864503ee24ec81184c7096e00c441646898442023a22cc68908b12bd62e1858695af2b5c71a83bb1f192b5e1da83ad1c652b5633b892b0d1a4042565c5130aa11c0e0d08297156615da340c033011e1a0434e41958c76065227cc4f90e052b1e84a825880cf019c17d429985321962562c74321a23fdc86a800902312b0e2198079007a439a55ec60b0bfe130a55dc07921cd2a2631b8194944f1c3414b4a158b6e3fea380c1530e01239e0c0873c90bb0d6c1ed485b834215da380c08d0e0203c23cec79d0119212e2da8658909318d417283988f2b0d5c3ca48458c66065241ed11f04b5046e0e689b3023520e62828658900b16d40df880505391afe349874307661afa41bc357075a0e7a41ac181039120c608781090a1e0f42413c4550d831b043ad480b808e031c0394807816202bc2ee4803881a1ffe1ae83ea89e313c481040ab815602a41ae8057005d1fe621f836307d91fbe44a887b01da239a171c63505c60e623f4c36d0bd315742b745e78bce17a454447e78a16154a3f2c36b0add04be09782510ba9) (ReplayFast.packedGroup 6 0xaf2297c52f097d224e26b890890ef224c43b80ed11c524160218eb491e323c4482890c860f09d410183069fab037c05e47698c2e0c4c3b446e980361ba268bc04f014934062868d008c7718ec261465381aa345a11cc6530cae08e270bc0471c2d20460288810927724ec1ae80409f97015c1e84fbba00a11ec8074efd863e09ec1804eb98882462273fceb91cfe054477e4f8d8cea116a355c221222a1c143554f8b809e20423a8c50f07350b6616c87509dff119465a4eb982a639fa550cb3115420c7c5234c6188663182757c4b51bd93a26125821696772c1c59d8bda9d033a040a8814d1d113a0674081531dfd3a1e757814f1d7139fe743814d1cfd1fb642787ed03421fca383c4fd0e0d3e26019808a9f0f198c7c1c66b12453e06335888c9eff198c335897c9efb0c340b34193832608423ffc43d09e61ffa7b6c43d0ffd3d9628385509ec7198c3358bda83e3087412c4023804607c27adc2f302513d6625a84dc9eaf00cc0324f43815a03042384f35886e343a799c9251e5b1994490438f80320e3a792c27b06053c860b7814083af399472f81d71cc50e3e015838e9e3313f40be4f13887211c2786c40308e11cf639e8f4b05623e1239ec2ad05563d5a291c5230d45043e2d3880a80270124087400d801a004c39e473187621cc2785c35d1a5528f617987ab86161eaa4f2c80b03fd2756295905107b120f641e8a3d059e275241ec2cd0596279208fc83d00c9016602c811f0385115e211845686c7182c22383e906c634aa783c43d07d53c0e307860309813bee195835085af0c2416b4ef1861206e416b4eef8916130a597c2dd06a10b5e16b87509507404c2744a1995062cbc1648a189dd305640a14e0d806a035c0a681391c1a0192770c4b31bd920de21888369daf109425a883687e7033c02e817107e53aee215835b073d3ade06b8138925f00d44974eb586ae0eb424a8374985f140461746a9886606043544ead8c1a17fc1604eab84ea12aa252c037094a1dca1d2c181074a0ada595c03b16551afe21286be9b9b026c6e648298a1220a23dac50f0f6907062db81c08f8b16cc3e2468982e21a22751c24504dd3a5615482b68d5316143548bec9d270ee40c446f58d7e0ecc7fb81190022000c37a418f8096063a748c5070aad3a3602480729d0b1e342bb4e7d81da0aba72ac0570719099611e823b04ca085a71ac07f010a1072708ce11149e0b2c4f94e339eda3a8c10e8f7c9c3f180430180e89c3b2a4459e82c91449385e06380a09c272f745b984cb17712e6e5cd8f7b06863cb2708c2cd059e27825a8cb5113ad3836838868e9b5f36bc3318dc497a318745e845958b2a18423ccc30d0f31382e23e849a9c1305c41994e0580ae043a30fcc350c3d380607d8551028a13c422e4dfd8406088a6fdc39d17b937de6fb8f631d2a087c79a4df79bee086c1108e929bef3a3410e8f3293070c7418d89829be710e429d4df184060c02378c03f0de1366e0c58214977f2efc6cd8bd4804300840b3816b0102377c06f912b00ae01041ae802e87e30fc42b3835d07ad37be08c80090ced37b606a81189bd3092410b4de58b56081a6efc02d00521914810904d018224ee49d80409afb02b46be4bd1986a2f426bccddf13a533fe25f883a972f35e467f8b969bc704fc2234d239dd238dc84e8f5094530c6c5144d219a4634826efcc2504062b92141c281050600ba35cc0530d71377621c846e9baf233c26b88d2949329242e48a46968b37746eb8b4495df18ec1604a7594ea2bbc58084d5164129d653a84d909ae2baa6eecb73177213546034dd789b2135c5ae4dd59f0e3dd419e8f2497370ce419d8f2091e323c447f851d11e52416482851511f92a5e5cd8bc509962d6251fca97063e28fa28bcb150a2e2c826e8c0e101c61842535c61d14d5373628887848c3f187c5e94dc591de236c26588fc9b7336e43398669124536e64638665119536be6d788ec96a32d4431e82cb13ad101e2038658933f36e43348665133d36e64e88673134536d633288da9b5f236426588fa9b5719ac5474da78aba1f926d2c61d0c422f6a311c61d0c462a3a599c66b166516c610085b09273088449c4bd18c4a2f426d0c669144916c61e785b09b3b0fdc4134d9b87aa2dea5dec47d08f62ef23e6c2730f992c1623e847b16092d061b88b409b2f19944fc4d9396e219a45764c558b7a31526c7c9cf034228826c5cb730cca2dba6c2cd8517e5361e3328bd89b0b19945f74a6b8c4e18a45354d818a16155a696c55d034209cc6964d7d816214f26bdc6690ce62fc2589cb170cca2c4a5a0c36d168135e623e847f1725229e23484610189225645388949aef0de41cd4d758bde13a26b8c5450dbd35be64b84549adb1ddc5e34c6798ce199c3388c1094e719945394d6b94de126a6b3cd370e152cfe1b8836d167d35963ea849a9a5b12ac3c58a9c89eb0db427a4c9b993634b46024d5f8a1e357a6b1c12d02c935862e887909abf205c30087b49aaf143c3aa4d538a2e14645de48f18a2e146447847cd83421f326a8c43d0a69328e24d8ca30bd1353665185769a93168c5074d4582ca059c027810e9a8718bc25d4d3b816214ea39fc20f0e7d34de3bb84e89a67132426a8b5314ae235a696c5bd17f934ae21e83ec9a530bcc0954bc788fa13a25cfc01b005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c069811d13c624aa190c0e91cb639b427184f3064239ba0f5c0e91cb6039c0728e5901a600a46378c6d088607ac73b8593074e1b1c0ea41eb83d607a47108e951cd9110e7368e7f1cb107ae0068e751cda396400f8025023a39c421c80c5019e388473f800d1cea03a472d8e6d1cb2034c495899100fa0ebc7378e6b09e614da006c0e91cb6110c00682a70e8a398c03d81ea801b00347308e591cda12dc069903100f642bc73144439cd239b40698e590886421c853800d1cc212dc81890371cc6091c1d34443801a410c73043a7805201ec10b8e62801b396473684b7005200342c28e7703d601ec7448e6283d7396473684b7027b034c495400d83d600341d340e99cb203a47308443056239a4153813d1ffd110e09e80e91cc239b472c84431cd24154569909d1c41110e09e80e91cc241547368e59003e009408e8421084a031473880cf05fb34bc710413d91ce39dc0748e61025a387c72c8e6d01a604740618251049639a473182b105fa110c82a813d0862138c73a8eef0a79239e736843301d2398403c85ad0d16239c5f68e21000a422a074c12d20ae03a472c9049049a39a481c9054a09301e472c812d20ae03a473680d300520754153904881d339b400f8025005204742108433086239dc73a824f03aa031414380e9091e122c6be505780f239b42c88e7703d210cc48bc1dd1c4219dc48b8e5ea0ab39b472c807901a6412673f9030a087396481cc2ab20913ffe08e83349337266c08c44438d9244542214fb98562071a473c58511ce3ee279aca3118c13a560f18a9e935f00dc8214595806e26ba2c9c5930b292b6603d9088936726cc0f18e60936707ec7108e5900ea415a129cf3503ea397c06784391cda39740f481fd1cc2399c1a182531cee2b6473484751d2a14fc78c86ea84a739741a1818117da1bac88a84fd0e0a097c129903892630eac39744f985620ada08ec4f91cc2047473a9055126201e40048e5b02da3964734905b056226ca08ece5902de396c0b88e6909f23984158811d136726cc7ff5055886239b27ffc4f91cc2415471081f5056e397a498c6b31fee396482a8e2103ea397c27c8e6120b624c40b68e6903c23ffa82dd0551c4213e47308117055a3ffa82ace6d20aa39a40b68e5b00f205c473a8e59086212dc56a5055a0aa396282bc1f91ccd415627c904f9a5e39824cdc99b00d13e366978e6889f313e47c69048a08f0d0c72e4f8d9cda07a47c69059209e39a40ee8e21208e397a827c16d02e2396449889451ce93e363468f8d03ba420c72f504983ce399a823c33910a6086410d84771cc5410e0ee8e5ea07b00dc72f4fff83fa399a6f1c1e71cc129160f481e303ba16447108e5f1cda291412785da89f3078c73241e1855606040e386eb222a3fdc86a8009022d07360f08350834f13e40d3411b8562046c86a9031222a003c0e6411b8012002c08d425b8bc609341248e611cc6378c72f90c51ffe096a81cc5e31ce20f3423a46bd84361af44294809884e20226f7c75b0eae429c6f7503780f643527dcc1f51cbd394e1a1817c948b291401b80650d1a419c54f8e77088210fc73a8e6f1ca63aea569c43115a639d27c6c1e91c413cd60fd8e649cff12d4739425b8436096a729c4b11ce50cb6731832d1cb5391603d807d1cc639bc21b89329bc7375c0fa8e2083973ffc0e54dd7876631825a3c4031e692b6621c918895a710ac2128e6f1ce202141f94aa19a5e396254fce650766318473085e3084a077472f803700ca1a5434b90950a8a3e3412f4a45876239ca518c3b51ce528be2c2835708660e9a2c6c58f0b19279e189809302d5268e4d18e4507663ee24d1c3ab075e394a26dc9e71bae2d1c26d88e48f9739fc3e5499995422b6418c8a84931f29f4594831915a526364c68a45063e2a7a4c6c31d063628ba4c2caa1063a0c6c5184983930626144c7831f1345260e4c1898d06322662649cc47067a313a580cb01129e03b44f84885992623ba438c88710e203b44424dd58a0a378a5cdcb9b1ba92d4602986150c2e2d4281ac05702212d461ae8b5088af0fdc22b46c1877a1b0422d5033822230b2816c011073d324e649889e9fbf033c7464a29863a28a2790ca6515720c6458144ed958229b418c8b088817102c2768f6c9df30414188850f1a35335623d84cd093128ce0768cd4870b16cc1c2485980fe02040a287df10b228ca1c2c50d070a38d21c0c3810ea91d7e05a80b3066a1d7a759c5b71fbd100604484009d530c2c19f4aab95563aa2741ce831df20544759416382c637f23afc75f1e4121463328850a04f053c0bc4f218f560cfa3afc2db0ebd21663f588590406204a3d2c02b091a1e9479083d887c70f8c29583d8a047032404f501f8766350280ec5970b51405e3318b088523447c12f41878302061c14850138cd62572808c5ed05213ff6833876e9f073ff480886631ffa3e0c808469b8d363aea808c6131e65403e44d8665113d270e4e1856ea00f19945dc50058c26283a7fecc8905e619447f98c8905e603ac0954ff383f60d4a7f8d0ff01753fb683387349fd7155c65a4b51881a0e4a531c4110f451e7675d83f90f39275e5a889d714c60b245804fe98a6215427f3c64f0aa13f960b885509fc703b44af4123824607f40924fd985c2049a75acc0f11c7199460942bd85b6) (ReplayFast.packedGroup 6 0x7ec7ba49a3886e3c32169c4f305a5092e12587ae9323180462841d783ae268c1da83b1075a390a0ebc1d713220eec1db8e4a93233ec41de8e4083af075c7d949879ac23f224bac30d0d8d24ae4958a1c92cf239c63d48b18a160c3445889ca92c70ddc1e8493d81d6358a497c1d3198d24b631888169257199450f491782da4172473ca410ecd075e0eb8fc0912f16d4185826919c121f6076815490bf15c4559872490972fc4099897c8f9f2fcc099897e8f6f1edc4f78a21059a27723dbc7b714960b3c54647b785920b2c59c478f8f1e306c2e48c208f1f16fc2e18c168f07384470e4753983e309c2de8c248e8f2c0c07689508e8b14341e8472584ea0a5238ac1ff03ab09340ea46f586120bac377c29d093f180c1cc42998c261804303849f05320e62291c03f06ea148c04646eb83421e3438689670ae11b960d0878d0e1a1a2e808857085cb0b944cb467d85ba0d4a199c68b066619f4186817104a20cd416d86c68d972cfc5a4836b16e91b1e13683528d7b18f4507468b90be167438b467d84a2382231bc849128516be21286f4866705c4128873b01020ccc7be89c50a0a44e227bc55b0c5613da217c141028e05bc1ec400b885e002a2cac87d11d203b444b459385d21fea2a6c4dd0cfa1b640bc453b8862150c258839f1ffa137228ac319063e2bc217fc41305fe1b4a277c0d7125d13161d784348887059c0278164886b1e3c75d43e1840634920e6c1cd198d0e9e17081d106520aea180c5af0e4a0c021a4c0df02850cb6027809e864f18dc0e982c10643183c26142fd8a5a375215fc5f30bfa285212dc03f029e1b2c09c4257861e0a0c15142538cae3fa2127c02b003a0422124c6550695091e28a8bda844f2f7c6a98bf0841b05bc6a841eb8c02183c15f41d98c2a212a0ebc9a3077239320e4c5b708e1054613a81a1060e080c1138151052907162408d008323450c199411d86221eda08dc2031df9045e09687b080eb05c429d405f881a343200fc0df1dd10036186834e80170d6449e40098812028a002c0051cda396408b8433003e39da002c009000a39840058117122d002e02f800d023a01ec03e80791cc639bc72d819112c6083481084ef13cd00160058e6500ea0cdc00286930d2a13f484a8e5d0122097a002c1171c42018c000800480eb002403a80059cb2045c710867721aa422c56a868d222a001403481c9073a39b203ace59022e388403d80791cc6396c5f1909c8017002472c81171c4201d484e8e67054e0d24005807b00f20cb2005c05f01a239c408b8e210cee046a004ce59022e3884734904f022e38844d781171c42422c7348e590002002400581c51cbe075c346905920ea3ee473081d90f06399a0ebc11700c638820e2ce69022e38840e28aa11cc1071673481171c42002472c90390b29046e34686e51ce5017e73681c51ce2017c08d8e7680bf045c710805f1e6a39820e2c05f1cc2045c7108dd70766109473b82570afe0714731917500fa07aa0e2c07b084a045c71083b322e9017e0e28255022e388402f824f1cee075c7388a9f1cd9078601c899c83af39b40f081d7168e39ba0ebc05f049a39a41238e63049e39dc0e282550b56079c0ee8e670672075a0f0c05f049a39a41238e63038a045c7108e6b00720ebc08b8e2103ce07740328e671cbe1a5419c821b158d017e02f811d03c239c485a8e6f1cda045c7108a31085601f408b8e21135e26720f0ce6d038a095408b8e21153e291473b41c59366399209ec59d1285049e1e38f0c822f397472c81271ce207ec0f481f503fa39947308e5f1cce0d0c15682b70dd644543458ff709fa1c1408b8e5304be002422585ac824f046c73b83cd1cb2033c1298e75086a07d472f805d023a07a40fe8e611cce0ab415b81e1222a39a472290d48237046c6f181c51cca046c72e811d03fa07cc7108e5f030239cc3a99083054e1a34349907509fa072409e81270afe39a438b86bd1cea398c4ba81eb988a39ba09ec2511cd2049e19e854d02f9046e21d811b1b7a398208dc11b079a399c71080751cb1046e0e2892d1cce399421d811d1ce6092409380c50106398c09e811a824f39cc02e8e21024e39b41da87ce827b399c7398249087604f482381ea84930944125824f1cd2398c73082a90672412c0f5d11520ea1c1434682590436397c0fa8e2100d20ed473641c5887603440e2857f03f616447108e611cda167c23881f91cce39cc1da81eb1cd6100c737842b06b60e843a3869700ca07bc81e41eb8e2a39620e2c43b098904f666d90c481d30cf40be401f9c42007c21080e90237071473040e9803e047484e8d2f054e0cd4734401f849e09447c68e60801b0474012801f0056396473680e91cb600342108433086210ac2128e771cea39bc73884f307d607dc4538465049e09447308e6904a60bf2006c00d074e110c09e8e58801b110c0f58e611cda396400683211cee161408d8e69048609247328e6304b6431473886ef0e8e261c5178e6f0a6e39aa190c44303d6398472c80d304a2092c7348e6305622eea006c44303d639840068e7501d2396c72c80d309e639bc03e83211cee09441938e68864303a472d800d1cea13cc73784e3088607ac7308e6d1cb2161408d83e11cd216ac1248e6283d7003473a81eb048e398c1278e7700f6396435780a70642)) (q (ReplayFast.packedGroup 6 0x1740624aa780ba3f4a017c05d005d2a7e02e8fce95071e7c3cb489181da224253ac371119929c6101830094c73d0c3f348ff8cd623fa52ec5b70dc513de32e84f68fab15843ea4a598b6e026c11d4157826602240ab44e789ce2d3a522cb4b16822d82521c56118a928e61ab83748d530d5c35449e985d2259e184834c929f16cc28487c88fa70c341a941658fa60a8a02ec05d02c9206e1b6855b12cd017640d805d1eb525363078c388ee741d43b947d781b21f5a4a4c425073d1f5e27181388fa7183c1cd41658fa619943eb414582ca00c40a2486588f618ac2ad836d1385206e40d8669103619cc43246918ab60e742b788570d211cf639e8eec90431cf477682a91dbd206e40d8820928f03ac1e9481b8cca206a0a8c78b0f2640bc32d865d02a123fe3368b5891cf0bcc36348e586120d4a05cc1010172183c61c8603102e283a465c1dd2039232628783d2916f198c67e489f913e2aaa098c787225a1424098489f9d06054c0a68e7a90ff19441a9487d81120012439c66316dd212e7e7839a904f11fc57d47f58fea0cec19e8ee28feb3b9c1a18ee48fcb198c3358b88891f1914308848d891e123401747d1960e1f3e3348bda885310a42f1845a8f870c2c1a94417882e1e8a3d4c4d311f1081e7e88c0317b213245da4185830a081a21fc43f07d91e8601b88268f0b12cc86b478182da1df223ac0ad018211d23bbc66512691d9643f80ed11351d4e4bf866512f51d1e5ec87278cca2f72391c5a7128519d627f852b07dd197e25a8eba8c873fe486b45f1861e06c415245499a422362292c78f0ea5145e42e8ddb1d75130604d85b7199512762ad87e4868301bc0ff41559a02182c3e2408f8626055432f849d011e1e840aa865f0982023c24e88730616195c28b8acf17c204cc1a08a43032a2e7457380ed0a4a1c8c39387650b9e17c424d87b30f520d941fd8087079e1e145bf45258266291460343418cae14941a080eb0f9d0d065f08133055e1c2c389902f0b9e09f41a090188a4b2f8409980ed1cfa1c2c389902f0b9e1f4228bc6750939023e24e867509820554189849d10e608640478a5911fd023e422808f14b222da047c7c3011e2964472408f826612b423e80ed14ba39f438587130eee40bc2e785e10f5213a452287b3093610b41fd803f011e14943c08698893b21cc425865f02aa1304189830b093a2c2c4a48b211636211457e847d01da145c2d18b188a2f156c2d38aeb06da239c24d449d89820c2c18988731096197c28b8b15128e2c3c4228afb0a922c3424e85a715d112762ad80ed09aa0db4473849c8a93145c260830b0cbe168c58a451786161fd4338830b0a2e211457f451790e60c4c18586710a2e253433880ed202a1d843b587770c862a9409990190a922f1a28bc67110e60c4c1858517132e0b1c4a68aa502661d1c73e85431ada1c2a28bc4910cbe05542608313061e0c2c553894f14ea23240998517178e1dec3878a63058e1e6a439c155061e0c2c4f4830f02aa2daa28bc5171679212e185859d0feb055465a47d1948a2d5460347cf8fea2e723e1c67312c91e6e03881288cbf0c2c0aa8b2286070f7c85b90e085cb28a455740e7828e039c82e816f0f850556189830f0616197c0aa82e50cde03ac3e8879b0cd22ee4076897e85cb0b9432f887d063209ec0aa84c106260c3c1818da105920a4c385902f0f9e3c92181c66f0cbd0b9632f82e502aa19a43378a9082ab0b9432f84c106260c3c32b8873109628e418181550aa10c0e07587d115a5055628989e104ea24dc5388133132e0b1c15781550e1640bc1a08302909721cc4cb82c70cbe1304189830f10fa0be444f831911960abc385902f1e4a19cc42548cb81d61f4444248c380fe08ca172c2e50cbe21cc339892290fb197c439867315c521ce334865f8cbe0c2c42289428cbf197c54f4747826639f4806887c8cbf1304189830f0616144c32f8b13118621cc46587470cca2a923a3c47d026613a43bd870f0e8e198c4644747932e0b1c73e866513dd197e32f82e585ca0c2c4a1465f8982144c189830f06161d1c52c865e949b04cc23e8d67055d2546099847d1505197e189830b12a2324457a865f19852546185915c8eff2b1c36c465f88fa04cc274877f0cbe44fc5264747949e254455489f3162e2c0c3a3847d026613a43bd870f155a0b1c4cb878295072a0c7924ad393c224dc0768a648f9f19a43e74a4d8cc62932383c2590e0e05f2563d0a721ad2ace80190349543120441746cf9af62c5a0aac1550d9e1b3438787771aea0a4a54fc6570aa129be476888101da2272260c30b0982250a531cb01055e27c2260ca630c66122429484c094c70c2c58f4a5d858e265a4fdc1e3215e08ca41ec83d13f62bdc1648a5c931f29bc14a498d931a263a522c31b04f92906336866b17891e9621783e881ff29ac3178a9081e703cc07f802e8d670bcc80d4127886e049a1f2c3e50f4901ee03d86b293ab13fc4ea485d8856217215fc509057d24c62128930946303447514a2f8a1a35da1f1c4ff07c520de2588836943f053475b4a1d85ba3bea30ec63d0c391ef628087bc942b032c53149e78a0e0f4a0c7c05d031d1ab606a86ac850f0a1c160426586160992010c64b0041187e2858e008c3b187430f420d89e608324f1c5090aad26ce10e8f88935f) (q (ReplayFast.packedGroup 6 0xc241638736863f10e42a842ed8cca2e2a175c95300e6041c15242e99216133c47d429d8ce22f22123c67114ed089e2df85bd17a507661238226837f2f143338bda81ef03dc14f40fd81fa06fc6d786f505d60e643188dc50ba607d40ec8c9f1dd63e5c25a88d083b307644738e3883b316fc64a85c909962f3a0dfc1bf11620b9c0ec81bf145e166c121c24311d90a465c68f9083b324840dfc1d91b6a06fa13fc66514a507660ec81be8487090c23d880104d7199448a42438cca23f2112c5610b7a2d920ecc59d0b460bac13f85f103b2089447e824311460c7c45a41d984fe23bc45088b3063e09ec0ec424391ea222445188b50ac216f45aa422588f6200414e888b121e22e454183e083b30bac2ce85f111d2221c2b085bd14e106fe46b88f9037e23aa0e0c62719ed06fe23d85a3100224420b0cc9f16e103f614882ed116227a418482e906a6090c13282ed02c207040ec900709962f744af85bf0f96372407e894f20462dec74e81bf011226da0ecc2e906120d4c4f482ed02c20704121826504aa37047cd894f0b7e401c4bf8bdd0f9603ac0df8224838333040ec84cb0e4d05864f4830905d20d4c176897b17b22ed461387cb08f6132c31380eb1b8212643b387610b06058481784f50382303a132ceb922761552112c47b09321d9c0b086651716274c6bc80890449076666081d91002238a0ecc47b0e4d070618482e906a6309c12a81bf139e070416b81991bfa2b820e0c9cf151a046c57041bf85d20c242ea85b5037e070413581d9082e2e7c13244f586da13d449f82710332164a176c30905d20bb2148c291141d13d62ae84f485230ba418486f5125a174c4f6829119363e6c71c8a9716de239e1da8f96852324b42e9867106120ba437a88170c060a7c4f680fd125a0a445b88b49193e34cc7cd429185d20c245ce88e7036207bc04e8290973b13542678b90852338dc7ba8e9b052241e2113cbc5180a147411342479aa6091c1134b6f8cca2d72061c0c322312d961ce87ac95bb2d944954a2f8a4a28ba176c6f513da0bb23e5c2a516de2b743e54b8d9c6e0ebc7ca4b7586da353463d4b65979a20e438c41bd837a1fea41cc2eb06121cde82086f48be30c2413485f103622e7439b471d96ca2db213fc2eb05ae09fc31a871c8e9b191441c42a39afa155214ec9111486243a12bc09d08d2155a0e0c30f03821d340df85d5053a03f45ba41c1837e16dc15181c10c1a2e320e0c1bf0e9a0a8c12b860d038120e62da861510712f1e5c884d316912c1610d8852904f2c144134b7586f60a0a1c0c50707011f065ba88d681eb040c07a87c09493292452747658eca23aa517c5d31f3522de33c804081ff188407f4649916e338a1f2c50307c900863248020890b12145174a1985f20492356c0350d59131601c84c4839b0b6c0e64731884a1cc2166c2cd1431290e3158a428b63187c2d88dcc97770d9c2af856e963b19b458e4b9d809e01244fd81fe84c709a4173830f06a508ee11e823b04c6085a57dc50107da03040898afa91bb0db41b588dc946b28d44174b8f89b223ba573c66315cd2ac61b6836b15612e067c38941061233e40fd8f5a96eb13644754af98cc6291e5238b57099a2d32523c4d309b22e52413c82715f128d61c1837701ee2a7c61c49eb8a161e6406f8f7c924f08bc49342ed85da04a24ecc0ed19a92666185826919f1258e1398a34883f0dfc20f40f3953e03cc084802f06ee0172079c45d12c603ca4c2c4d709a22e3a167c98513310b3616782cb059a27aa167ca47059e27625b7c78102da044c14f4b6b8bd615d25b0c66f202d2d5613d8a70969f14a47b24a7f81da29fa5a0c0af16812d1e28087f696830cd4006437d86fa0a0407b45c58b8a0cd259fc0530f312cf613a898e96730da45c04b258cd22c92591ccc914212a9618981d88c7719bc552410b9ba2042a245c48b0c7504b60968306964318f46604b1b8a16402258cc20302663c3a58bcc711de2250a58ac2690fa52c3e2da8ffa9127224c4754b0d86a60d342a884490aad2c2e16e8b0186560aea57fc4ff0cb12bf600c80a095f730bc21e85008887110c0508f7c8a03120c28083e98f4a037c1f44af5815a34ea575c3d90c9e184207bc10701ed0e1e286838708ba0f441bc80f2870f14342428a9f01e60e1c1e94ae99f961172573c8fd099a23ba56ac17101890c9e170832695a72a9c2ab4acf81be051a563c52919e50e6e1cd82ae81ef03dc017426d85b609b41a84aaf89fe155c2a8852d154d0f9e335908487c714ac1ec83e30fce0f9c6684aab94260b3c594498f88f603b44c784989527037c0854a5985e6145251dc47d1ad60aba514c0ed0e052836189809b0a22059a4f2c66716b123fe13489e5195d17c617385f09163252c6c54515938a22c442142e585ca28ec172851515250b9617283191452294a464c2f306a10e6e0998d66837b183c41741af953e11720b2c30f073605942438485037a06bc0174891a0423df230fc31314b113c60668072828b143c30f87b501f623242ab855100a61044278814490eb224443a484b91fe283206dc26d01b5017602e884a891f0174247448d80ba1232079c05d01e522c602e88b084af017412b47c180ba1f0206dc05d01b50a0e02e8282914f0174453493380ba24ca39dc05d0e75112602e8448818b) (ReplayFast.packedGroup 6 0xe221ffc6630c822a3c1658a2287130ffc5a786230f761efc2e5838912ba25f44aa897319ee25da1c4c3ff169e18f433188b1066231c45478bdb183a02241c482cb073a1f747c382f31d2d0ffe311863d0cc60cc438c87e518e22fc44be8a8f01120b2c1ea86410f7619fc24783fe87131c3428389470711123e2228e9088a319b43358a4109a62d62217c66b0f52235a172c33d0e0d0b3e37a82e5073a0b3a1f4c663171e236a1afc4d9092d041e3088197153d029605280a30032041a1a1c0ad1a3d061682590ed03090d0662685568633014449343118cd62b6a187cbc317310bf65ea8c0109922ec2178cbf712da05d459342a58a22130207cc0f905c60a92177c62b05410b9e6fd8b7285a30fa41f68d2b0182044c22342a1873a0bc2113c22714890a6e2288b8685333a047438004820f02b40a040f7820e03da140c03722a906e61a080c4836f19945e384cd09b22d4a0d5c66b0c7503e607c82ef0549059e1b88ca719b9058617e80c48217233c53a88d481f3152408580f9027b364c33281018ce62bc207cc13d021603e4197830f020206ac0dc81b702ce174c10a85a9132e123c140839106ba0b440b083188503042c09e81010372059c2d48997091e0cbc0fa827189ea0d0c1404167820206e407c829b027a059c2d489011871040615282a102ce0a944cb813d0532168c08580f9065e0c3c188865700ae04041c58271091e00ac1af835d085e095c17381fb02c21472173c48f0ba60cbc1738161893e19cc3328160893f1f442658c8685cf38fc7d38ea11f5e10cc3524101820236e214cc2a5054204f42e98167054a265c2d1810b01f20cbc18783110cae0a6424782e7225a155c067855103d207ec61584390a3a11c41fa84ed075a3ea439e831b14910b9e08580f9027a0a942d18167132e0a64247832f09ea127c17344f59f3a38ec1da8fa0893f174c1a1836d03623eba150c49f054113b67ce8fa31e723a7c78b8ac31e51123e4c682cf0d8e206c37a42998caa0a6441743799e2615421a1c3bb075a38f218dcf2b1ef20d0c7c2416196122ca4581881b166103e60b0837901f20492178c55b0b0e215c2b841b1836232545d342d983ea075a14fc01d005a021424785f483632edc6408bb282c305840d886ef0549089e2c985c917450586085831b06f2059c1138509053e18c4085813d054a265c37785a7073206646cd81ef0c060bc4075825705ce174c19782d9190e267c1688a9d0f161e4481785e109da058471944ed86da31ec6518c7d0bde37c216cc983059e1b1c17288990f160b641688581099631f41f08b3a844f042c113831b8b46250a113c10b044e0b9e1738c110ce62ca2173c6651649089e1bc8167053e042c1978619027a16e42e98943132e169c1cc83090716180c17880eb05ce321c16884f519463e8c23d822717790b9e17282e70d8e0db426582d1194631f4276831b104d13d6365836d06e213d237ac4ed0cca2cea363cf21147e0c6c18e8a2a827b042c09e429f82020a7a318c1b712e10b9e17382e48b930da41b68b828b270dac1b68b768a93042c391451d97363cec7508f7b13b60b0a226c6730cd22dc21bcc10b1b710c667d58f6b0b563eba184c64515fd0b9e4c682cf05b2156c2b7849d06da2ac452a831915e50b663c885e119e2321a14fc94d053d0a960858942850338fc1d78fa682cf2c7c085c0b905ce1e6c173810b06124104152410b85ce23940f7844d061202e4173861920020b6430786090c061834140875f146a059c085806d0a3a0c2416c80b905ce167c1bc451d81721864800844d0c1e0a04173830905b21d7c51a860902ce169c1338549069a0c5c5578f871102147448188ad11da254445f4549a0020c86301832082cf1b1c3e9826913961f4c2858b1b118a05b40b881670fc610542a9412f8a4a04ba228c3711769113e333891c889b02e41bec5a7141d03f659c8ba081730c24173835303de0b9c472844d04ce0df405c82e70ff603f42988f02889b0b9c4b3437d85ce283c4cb80b886f31fec0ff828103aa0d4219fc00d0426164c89243358aae1544175c0d11e250ba6488836d11d5098e0158390837b049440540fd85ae0cd205cc83901720b9c28a8a0e81730b9c05c40f791ae233422888d2817303f405c830901ee1b1c1754107889a242422788de81ef03f418482630a92141c17482d70ff60a9419f86090502041c3e480f7037a0de41be85b8837b03f42a482e90379147647d89030a3a24922a4c30901fa0ba43fd8281054a041c13182d7067e03dc304854906fa128c1bc85b90f91152617486f501fa1fec307874508da075c45842e985d220e42e442e981fa02e42ce8b811e650a0e174854882c3058438e40f7850603da226c44d08a62382174cd2105d117c62838ffa8bab09a41a945c9837216a22e2c665172116fe71783ad1c59105e7238be91c9d09c602b8390843f3cc4747821f1e8108961128e3081fb0cdc1448add170203f2121cdf7066108967af83af1ec103f620b833701fa0b1c2df87fb04e21714121859b11b2248447d88ed123618ac23d82248487171420b82428b8b0cdc07e82c711ca0cdc07e81fb058e04a22dfc417037216fc121cdaf1162090c49045bf83de0c2467c459384a217122c1c67116b90586619816089eb19945a1434b8e2a0d2a20bc33701fa)))) (q (q (ReplayFast.packedGroup 6 0x9e0a0808500fe009400b8027010203e40f6856b05320ae442489c513321fcc40a87e10fda070c44f827501d60444280885f052a3d9442085eb0e16144c0998d3685730a6415c8635102d0ae60f6814110c605040f687da853305040f68849103d05061f982bd058e18dc0a0822781f214542454141858e07b415e83f30c6e05044cc88490f3607b407c822718e222c42f781a10b0e2dd46c3422797722eac5da8b4b0b860bba0a0c327109233040a085090399050631c81d3050e2c2c2b5859f1092266407c82270a2a050414c82b90be22e5c63888b10e32179c7f18ca28be313fc29590510ce90ae658580db165e07fc19482b8853315ac113838b033230f4676829911622dd44af415183420542177cbab140226b41778b928bdf269c4db881b1391179e23d84cb1001172e0d0898e8b93156c42f458796e62dd45ee43f387e62c7a28cc66517910bbe0d082ee89ab37a415d4469935206844fc446189aa18941ce85191f750af616382bd0a0e073431b42bd857a0fce16f8a0e85cf0b9c60f42bd909232d20f6c461093e07b41f9863f002e03e44e2802508d2044415e446981f22714533866b0ad6005c01381c301021fac3f8883f0fbe204c0d081331e01118642381ec87e720940f6cf87058e25042c386bd039a195c2848353048607b409441cd8aa2155c1d3812907e60732129c8290a12278c5238b0d08c211a41d38253018916e6660897d17b62cf4571459380aa070a2c3c941058e145435e41cb850a073c57741b39fda28e2081c8850cca1d9204bc6090bf63aca041c1cb04b101b604188c280b7025c0d9806d0706040c02d42c1850a073c1604581846a42bc0ff449f893e2502187c985061d0d36829834c8ae309a42a445698bfa32322a4c30d19f113d6157893d04f90d860b78a6285d70bac1b09020899b18f407c8782898303e433182cb128203e433184c10cd6266449144c198e61304331866b151e1f344e844c18c7a1c621afc36d06bd05460a88a9c859731cc1658daa86c709d44b14315811e0c5216bc37109350ae603780c484872504090c6bd1f0e028c12182c70f360f9c2668243058e3e1c27a82b902422664051838b0cc619ac3f2833112fa1b2c0d080891d1504864cc8d170f0e048215cc4cd05ae31ca085c8dd0215090e2668f8705ae028c16d824309ea0ae2121c4cd1f0e0b6c3cd84cd1f0e266416b84c104860d8a260c63d098231c215cc6630571122e16d81250252122c03581108a3b0bcc3cd44cd899a3e1c17984f59d223d9421c812909b701c40ce44cd81f2133405184db099a0e241658f87133219ac5308a5b126a26241b884ed81da068466f885a89b719ac59144cd81460f9c7c38389133213063358663176e2e244be89d106e228a224fc9991f0d067606784708323117457483d1071e042207fc4ad01fd03060c880c1065e074c36881e30339064e8a28192891f13fc2ab44518c8a2baa1f1c1dd13f50d0626c834082c3271428583e302c10ae64b78a13174a0d0448a84d905722d8a221c3710aed10be26c8cc087e319ac3b2431f863e155a1f4c47f1d55028e051894081eb182c07a87508147169405142b985ba1e6a10acb470fee20641ae8afa8147028c35e418186560d32051c0a304860852051c0a307d2060410a82dd0ff9085610a80a305720fc40c08195085d0ae61f880a303020ae40ca845085730b7415c43f18c7a283c0c080a307d20d8e33e86570aae154421c86b308e10d8657e80a485d7142c186844285a3198c31e82d084873d941758e9081473e1c05182430ff90b463358c7119820d044be42bd8cd62162051c0a3042b08540c040a39f0e060412180a30c7a283c15cca1d0a0e3d94748819508720ad40d38f0b10310ad67b28e91168e3f32151c3f10081028e05186bc84870b6c0c040a38302028c10ac2db0fa5029628589eb1121028e0c080a30caa26c2051c2b503020f5c30685ff0ad2028c1858235215e37a415e40a3856a029410a8243189a0a8c051424387ae15a41214215856a2af41eb40a583020b6c15a83d70c1a17fc2b482150ace182c27f836305a2029416081e9024237dc7c042b5830203e430a9003091e0c3428587d3001a19f46a282b5057238148268b3f06c1123e0c0848f0fba2e7c121c2150485048616d8120892f09a4247c2db0f850cd61638514830318f450781811282210c6c084390a16169419a8f43168211c21ffc2690cf10f56189874c868303b42f38ca10c810c26066823c834f15441a881710a7906064a0833701f215ac31e8341043216d465788970b3609a43c3832303fe0bcc2d283d5021a0c2426d866b0eca389c7618ec91d7e00dc0c081a704bd0c261ea8941068216d4657878704d2166c44b83230b4a07fc17982c7061603e430a83090cd61d943e086230c821eec38682b307fe2ab41498baf14c10ffe4ff901514110f564a083410d7a09a42cd85b5061618542f8830907e2174c45b43418b4a0d021c4c0f918e50d061c483410c7a2c8426c88b087130d0407c866b0cc62edc5c4897d151e288c5b8836904e60b2c53f43418c7a283c33583890b4a25041ff87e50a0e0d0431e866311620cc438c863f12fa2fc4269808907aa2f6c4918aa105e6343474c43ff89061fdc4ea88191a2614021c4c63d141e1f9407c866b0c460ffc4a085a50b36) (ReplayFast.packedGroup 6 0x3c741fa846d0a7e0d1c0be417f817a3c120b4c68507be086410e81659e62092c7a041639e9a3d2c34680cb1d1e01dc5be41179e8208643d740c1819e38ac0658e8f006601dc7a584331ea20ed44ce409782c60c1202fc1690402045a020c875119d008e01085b50c0e17f430286090c8a192c2cd81b50ba60b0404b80411276017c210823d04760f8c0fd81f902fe082401181db04520aa43b840978c1217f41ff8679065e030445d40218b6a1854189851101363acc7f080970ad2181401081b505810416287810502c90b3660d8665183d02ae201853713461ba41c5838f01561fda160c61507ae191c30842bd8b36174a148c01713ad0a0e25882828517226c16488c685070eb441b87430a42138213fc4f31e0d09b621c8ad484d7005c5918c0e84cf1a2419942638e7601fc19941b980c204a209ec6d720e21b6485380d921ae04e425684e30a65036e06d81b8817322c409e8263044e02e46cb42659376155a131c2c704c6265c0f842638b3a089c3388227095a098c6da82c7027a089c5b78d5f07321804283882f1d223d9421c812903f6033c0d389a3168d098e1138263044e04f413282730c5e11ec33280b916d2236c2d1899916c611a442a4265802e09fa131c6651699094e0b88932844f2dc4113887284931bcc157422796e227942d18b5f16e2113457680b905c627dc52882730c52235c52b8817125a07c43008b67133226940d08855113211ec3c98b490cba33ec61c41f196ae19945a941eb8cce2292042c07f010a106a0e1c0170599062e0c580f9038501460d0805082271854089405181f2277a018c05100622044118854e83a7291c70941d188460fdc40641cda0b2419c25b8431205a25120ddc405080d06de23d8166835b2d7c3328b628243006413141138b663f5a081c8eb099623e2079cad7052102d646d891d073a23f2059c43b0bb5019e16d80b3016a06ec03380b5036e03cc0fd82db0b4e005c3e981ad05b60cdc00b82a714de3b047638103043209643829115056e07d475e410385b6005c7638ec1225a001400b82a703ea3af435582b681e70b6c059851500ce02cc05a81b7198e0cac08180db08420ca455382db0a7e169c1d4801701e60fc47118ecb03de3af409083f50f4103ce00b859f01e5040e05a82db002e1f4c0818113016a0b6c03385a7016606dc66387d30206005c194832b154e3b2c76385e5124106de05a80b300ce0b6c0db81bb8a2a04320dbc1d305b6169c00b851501e606b61f8811395ce3b32079ca6f123623b445f8913113a23ec23d827509ee0aba05ac2db0166019c05a82bb065203ca05ac0b300ce074405a80f3865617aa05ac1e304da0b6c28a80b50f5634240e7859303a6074428385a71df6092455380c5022611dc20f81eb13aa04840d640b58a0e30e44f38601090e0e0c16080f281670df4033c0b305b602d431c806703a60ca475682650b2d02de7bf8752816b0b7c2d440b385be02ca041cf4b08623d4a033c2df05060b6c19b8017054e019c4058e9b01660ca42d4857f0c72074c1608f51016a086413480831ee902d616d8337002e0a9c1088f691882445438281f1135d02ce49785a880cf0b7c14185a9002e0b6c15381d31a45009e3b288850b86165200bc0f9057a06dc00b859b00ce005c2ce80271536213a00bc2c70376005c0ca8226802f019c0dd89c505be02cc04282b510d2009400b8111016e02d42ee807f01021fcc437882b0f1e28cc3f041bb9a920b7c2f341b780ce06dc2d187d8836f019c01388511099019e07c8066835b14942e990250ea607b438c8b191b09060618b8040829318540a441619a0a105c1d983b91f69039e593866902c1019e0738067133218da0b0caab1825039e0b085a501cd058607385a3058e019c4a185b5036a225c85788fe81cf009c135891080cf019c4a080e680cf17bc1f982c700ce14540ca848a80cf17c42d285f107e60b1c07381b70fa625d40c0826700ce028c17581bb035a12340b0406781b6099c18686150292229c3f3843d03c607ec03341b787e617bc07382c70be207340db8af9014606640e6863d162e198c33585b8836f0fcc2f780e7058e073414581b704a50a2e1f985ef0be20b1c2cd80e7039a187431e8b170cc619ac66085b90e3225f460e8bdb08f6276414587d48be3009c1f380e68bdf3e1c07345eb8a0e2b4a073c2bd07e60b1c2f580e70bdd0bb61768b8681cf14542cd8195044e04344cb8a6f158e14942e980e71d6236143a9813303d917be2f582c7132e17ba2f5c5eb0b4a17ac2d38027058e303c3cd802704d517ae1f982c70bd617c40e6859b109214942fa8525144a2f7460f8bb915ca30941738c3508f609d42b087ac8beb2f4433289cf17b2288460d8c21176a2b842b0820308f609d451684e48be317ac42485ef804e3ad20e6c507039917ae2f585a3124a168c79645eb804e0b7c1358c0e857344b415c45e7804e19222e6c5cd07c115e63318aaa81eb15e407a45d58cca25720a4c5110291161e4b78a1301da2e9215ccd17025507b6572866515c1009e15c802703da3cca280c30b0ba9127666c8898853b199414e444f889e241a127c24f09090dae32a835283030c340c042a183420a82193c8fd11b623bc40d891c85df0db423042bd92860ae631a8c78853318ac3f4885719ed05061b589870939)) (q (ReplayFast.packedGroup 6 0x3a3c01f83fb06ea1cd48338f4b0cbe3b72070c0ad019a3d34072881901c103961d48f4906b21244256875502be3a3c01f83fb06ea1cd48338ebb1e95038629988f11ea5033604580c7800210dc23940ad878e11b4045cf4b1ea20fd42488f1d01163d243a28819075a0d5c240853b015a3d4c22f853502e205bc15d8f051dba036425a81190d761b0c27d856306e6130426f40b1876a02c2045c4031e9a10ac2088bc11d1e3c747a883f50922000476e80c701920ed404540c9825207d40fd8f311e8a43941ef40c7896a0d6c29d8ebb0a2e3d4c3a184e3087214e47fb816f21ae3c12058c69b1ead02b67a583ad01530aa40f8408b97fe38aa03cc893124101d61fe8522806703e4086400180023a3c06380c91c5500060008f531e3a022c7a78547084e059403b818a800f0ff46b786f0800305940038f1d01523d240588e2b03121a3434980bf09fa000478280e1019a3a3c05480791e9100060548f4902ca022c0588e2b03121a34330803300023d3c05680e5028602f403a40cd81523d240b2808b016238ac0c4868d0cc200cc78e80011e9e02b40a780e91e0a3d34072814309c60b12058c0331e3a000405680c71d1e02c40548f4901163d3c0638e8f0066000400386f10d3202fc06687811afa3b743eb8f04819b022c7a780c71d1e02a47a486f10d3e13f40668f451e3a20cc7a3403381523d2478e816501163d3c0a58033019a031c7a28e8f07fa1bc434f86a309fa15143538f5504ce3d1c19e817b0a963d42019c0331e0a052c0548f49000e3c740b28e2b03121a3434980bf09fa03860bc853f0686138c1954033829602a47a4808b1e9e00cc715874b00f23a3a019c14b01523d2478e816501163d3c06680c71e8a3a3c01f83fd0de200cc34f86a10d4613f484a85450d4e3d541338f47067a05ec12e844b03bd02a67a880c91c56031c74780011e3a02b4054814b0163053c3be8f048153032471580c71d1e3c740458f4f08261b7c2a280b101520d747a58f4d07f21cc2058c08b1e9e3c742a580c91c56031c74780cd1e8a02c439440a9818e3a3c00086030c1e02a46ac8d5b007a00ec7988ec101c2063a064c08b1e9e3b747a880c91e9503a60a981da819312d42d740b1800202bc10c8221043a3cc47a0818d042101d6271807480670004301860f015e356410c821d006501d61628f4c8067064c7a04007864200060b2808b1e9e3d440038e2b00663a3c0648f451e3a152c03a80b1000201947a38693067a3c6203ac4251e95000603a80331d1e045c7a480531ea2001c7158f1d01163d3c2a580c91e8a00040b28d591ab602c403286c10d2e178c2a28f5508aa1c5c1fa89930b1902c60018075095a001c715816513363b7203ac0071c560594034808b1e9e00cc7478f511e3a152c0648f4500021a4c27e807501d23d1a03ac0b11afa123c03a411780663a3c03c800081a3108c7a640339e3a001c71580331ea200040b2808b1e9e152c032868f0d261a5c87f84fd0a8a409c78281171e9203441fa83f9045103460b2808b1e9e02b405d808d08aa3b0421180d0822f001c7158f510066059403286970a8a1a3c87f808b1e9e152c00080ad07fa1bc40e880bb022d076e0ed8ec0800f3d2c0638e8f00ee3c747a8800101163d3c1408f49000e0fd41fc8f4d06ba3db413f84e31e0a053c106832b8272036476e420d884a40fa003c08b1e9e109478e8f5100020594398875b0eb2434456f90ff041a001c1cf82a9896a3b72106c0c71d1e3c7405d8ec1015a0234106814b029e138c14fc3491e090a0678e80c71d1e022c7a783fd0e62092e3ad90d11dae3b72114c7ff1e99083605680bb011a217408b407981923d140638e2b01163d3c7a5842502ca02c405780390f2a01942bf868d0d2e42cc2a280790bc6175c7aa407981163d3c8338931095a10940b2845708b63d3429f820d1e0a01e486a400181163d3c7a980010a823d42000cf5300023a3c03b808b1e9e109c0b2818b81621d3c3ab845507ea0fe41fe8f4d1a1e3d22000cf4b1ea605940458f4f01923d1478e80011e9a01f40c58f550bc620220c5cf4d018e38ac0458f4f1ea60594114818b1e9108a621380391b39062e7a6835b01163d3c213816503163d0481b90d1073e08262588f508317014c7a680c71c56022c7a78209045208b42bd818a845338ac1408f308413022c7a7868d20ce08248cc400181923d140458f4f084e0594000868d0d2e419c2a2822908aa10a41aa83f5087e3d52000c0c91e8a022c7a7842702ca02c46ac800108aa10a41fa8f55053e3d0481b824b21a208a214fc7f9087e31142c7829e8497031c715816521a508a60b2808b1e9e03247a284291eaa031c7158687041315fc4034001818e00020f2c14f1e090006715808b1e9e05943ad875721661d3c000806482d312cc7a8416581163d3c7a8816387623d2a08bcec101a3076c7a640cf82a61d046f6408b8196033c7478e2b20f2033c715808b1ea203061da8f4a81171a3c87f80cf1c563c740658e8f01a23d14057808b1d82054c59583db1366045c798408b9ea21a3c87f868d20ce03047aa80cf1c56032c74780331e3a03447a280ad02c63d2c0b483c71e9220dc7a981db011607944d9821902c9076e0a5814f1e0a037c5f2416981a23d140658e8f019e38ac0608f550d1e43fc0b4869309fa) (q (ReplayFast.packedGroup 6 0x3747a486d30d6241647578f4a802720dc39f86d2800f3a4c2e381d080073d2c0098f491ea2000c003853f075a007c248850707a2038c76e84b51eb21dbc8339059039a3aec86b8f5302fe3d3200fcedd00ee000400180311d1e34242db80070a123d440098f49075a12d400f81f108ca3d3c20c80e51e0a037c05e8554803f3d4425a80770002000c0188e8f1a1216dc0098f49000e35646ad84bf0a5214c4047801f0a9e3c140728f4e806301dc7a880131e920eb400180070a7e00c47a784651dba12d40f884bf0a5214c41a48f1d00f63c1203bcedd00ee3d34215800100060cb474780131e920fec7a883ad096a1cbc28b874309c63fdc86b8acf1e0901de0008003065a3a3c7a880070a7e3b7425a807701063c7403d8fd51e0901ee3bf902680ef000c7a880131e920eb4003853f096a1cbc3a18ff70a42435c2708f050486037c05440319ea2004c7a483ad0006001c29f8425015a092c22a4013800e004c27f8f4b00ee00c47a685370816155203bc007002614242518003075203e455940319ea210ac1ad8edd096a2b141cf40139ea2000c7a580311e9e2854747807b1e9a004c71582a90161004e03b8f4b00f63d34215800300623d3c50a8e8f1ea2001c29f83c91dba3c7425a801303e2053c3ba84bf0a620a7a03bcf4b00f63d34215800300623d3c50a8e8f00ee015c7a880070a7e0ed471580dd03ea07ec07c8f1d1e623d1401e822105ca1ca47a3814f1e0a25a40b6834901921ef429583f509b501ee0188f4f1e963d44000807b1c560ed400080311e9e01ec715835d0806000c50a8e8f1e963d5c3498521011612441e38e5481173d44003853f1eb23b7203dc3c9134500c6222803080670f2c0f840318aae001a001c0071b0200c47a48f1d000e052c29f80031c5600e40bc86d9216601941dd8f5080073d440188f4900063a3c0ac8f0502ba001c2858d591ab63d2c1d680330812119420a8f4d0a9e3d4c1f784bf0962139a019c0311e923d4478e814b000e14fc00081790db2434441b8f5308720f34238403180063a3c78e81591e0a052c0038001006610440188e2b07923d442388edd0872036436e8f5280633d2c29f81790db213f485980311e621c241da8f5080631ae42088d591ab608b40188f41010601ea01fc3f5081a034422a40039e3a000c71580071ea2052c29f8f4b076a1be47ab4003800600ce6c08006802705e425a80e10da9000e7a580131e923b740a580070a7e0f2478e81790dae43fc36c90a70daa037407d8f5100ee12d408c8003011a0fd472a835d16fa3d32009cf511dba004c25a8f4a8027001c28a814b00661d0c0098f4a8067052c003853f09fa05e478e401386ae0eb401f853f1dae0e8c1cf8ebb1e9e15fc2198f4d1eaa3c74394821914623d1410e8c451e81001e6ac8d5b000e004c7a4808b0066052c06383f508123a3c01f8f511e963b7425a808d0d3a429c86b8f0502b606ea063c007018e022a054c0f91879022e7a680131e92001c05483a91dba0f347a88f4b1c5612d401c84348027001c1e380a8800f3d3c7a880cd01163d4c0548f1d000e004c76e40e1a0ce41641cf80110231001e7a78f1d000e3d2402b80a9075238ac07081171d1e04a4074411780020cb41fa840d1e9a108c37f40e19e3a052c7158f510dfa3d3a045cedd0066052c7a780a907523d2c0708f1c806702a4045879b006503a60458a9303ca21e2003cf511e9e02a41d480e91ea63c7476e84270a8212cc0038f0501b21e1436e86c3029615140568454800f001c0568def08a9001e0a58159000e3a3a074cf1d1dba02a40748e2b002701c47a88f4f011603e408680130296037c209813d1e0903a67a78f510a96022c0308e9302521a4c27e8179029600ca072c643126103862a381cd20c902b600083f507fa0cb474740a981523d3c000808b015a3fbc67f8f5081533d4404580ad01523c747a483b70a962d143318b5a815b3d440548f49000202b44cb8fef1e9e0edc0f882a91e9502b67a9863d1ea23c740548f490a860a0c7a540a981163d2c0568f5101523d4c2588f1d0a86146454b40a9815a3d447a580011fde3d3c1d880a8815b3d4425680ad1e96015c04580011e3a03e425f81110296038472a8ddd06ba3d3c7a683b1082641f475d40e180ae022c05680f90222052c7a88f4b07ea03847a787311ae2104a070c0011fdd02b67a5808b01c6037c8018edd1e0a0fd405684ad21ae1b0c85385450db23d442618633168a3c743988f4f08223a3c0a7871e815b022c0908f510b4620ea045cf4b01c212047a8808b1e9e0ec405684c30c66212a070cf5101163d3c1d880a9015b3d447a582a91e9602b47a483a91ea2022c7a78491126203843a140ad815a0ea47a8808b1e9e1244000837f09420ddc1e58e2b1e960394747832d1e3a1ed42a582a911e503967ab86930d2e13f42a280e509623d4c78e854b204e1cc478283f904fe3d32072cf5701c21a4a056c3a91ea2022c7a78491000212b42408f4b015a1ed46ab8bff01c902b60458f4b0e6612b41d48f511e9e1244000832d1d1e02b47a483cb01cb38ac35f80e18a421374066c54b1e3902b6498803f07fa06ca045c001011602b47a480cd1e9a0d640708ddd1ea63d2c2488f51075a14ec78e40e1815a3d240668f4d06b2022c248800107523d4407080fb065a) (ReplayFast.packedGroup 6 0x3a3c208846c80673d440018ec10016007c2a1808d006a1be4032401f80063b040a58153142a3a3a005c0131e9a002c2158f4a801f000c7608f51092a004c7a68edd024a035440580331d1d002e7a8800b018238ac0078011003e3a3a007cf51001603047158003001e022c7a4400f9ea2002c1d68f4a8017004c7a6807d00063b040408f53001e3d54220800b1e8e004c7a6807d00063b04000903b0b5a19dc87f90950daa00ec747807f008e018c0a5814d013a3c1410c816f018a091409b8f4480c7004c7a6807d0cee1b5441980a88077000c760815300220f6c419817704323d1419b8a30801f004c7a6807d00063b040078f4900c63a3c01d801101062674046ce2b0117049406e408380063b040318e8f02a63d440098f4d00fa020c71590d50d5a3b72041c3a90006003c7a48001009a049403940639ea2018c060801f1c55018e0098f4d00fa000c7608063010338ac01a899c80c7003c7a48f511ea600046ac8d5b00c63d3c21c86b9142a10441e483130392153c237406380263d3403e80010a961abc36d8545007f052c01f87a280670fec263400f80263d3403e8f51006238ac0018ec1001e007c74783fb1fe240ea007cf5100163d1c0098f4d00fa00c4715835900063b0424a804321aa40ec3d3867b0e7243ac36a837507ea0fec74780470f0e385c0a5821910661b4c7a2800f045637947a0403187760782005cf511ea600040b88031087224cc7a080331e92002c71583bb15b20622005c0031d823d440198f49092a3d4c0098f4d0002002c7aa86890e763a3c04083fb098e035c782400b80063b040198f4900863d4c0b88001006210e449980131e9a002c224808100fe3c1474783fb1575002e0098f4d1e8216ac7a480011e8a0f340fa8f3112521bec0538ac9001500ce7a98031006638ac1e48171000210e44998f4103ea07ec7988f4500c644f47aa40638306004c7a680031d8200042d586b502e63a3a019cf510182000c76080351ea600c403290b302e2000421c8933206e3d02018cf511ea6004c7a680031d8200047a780110a963a3c03f873b1eaa00c47158035000e0ef403286c11e921a3434b85e300a6442c2a28f45007e0284115831904323d0479881831bc900c67a88f4f00263d340018ec11e9600c47a483f7016200ca018c3cb006100ce1fb8904806307ec0088e8f1ea63d3c00f800100fe1cec7aa8f450bc6089a00fc003075206f2008c0031d82054c008401d89c622a2009c08d1d1e007c023801d1ea63d440018ec100023d2c2588013013e0fd4204840d1e9e3d244988fed1209004e00e8f531ea23d2c258801f00063b040418f0501ae0234747814b00263d2404580311e9e058c019401f803a3d4c1e78062803b00740468e8f081a3d242048f4f07ea3d440018ec11e96241439c875b0e623c7200ec0031d823c2c7a4843d01063c140468e8f1ea2007c00e804707d638ac27183bb1c1a3c7200fcf0b1e9202347478001013e052c78e80031d823d440418f0501ae0bfc00f8f4e8107020c7a984f302de02b40a5905c815b02b47a78f51011a3a3c0418f53087a13cc4018f4900063b0424a80431dba3c742a5865281631ce43ad8730810702b47a78f5100063b042a080b11e3a05e404186d88163023474783cf015a3d3c0318f510a82109c0018ec102961e1c1fa840d1e920edc22a875b0107429c04140ad811a3a3c1e78409015a3d4c058814b0f0e018a058c08d1d1e02b47a98409086e3d4478e83ed0a86000c760835d1e923d2c24a83ad09621532056c40909e605bc13f802b204102367a880031d8200ec78e8153011a00447a980ad1e0a13cc29b8f49092a3b74329853f03ed02b678e80031d82054c00f8010811b0f3c03180031d823d440a98543002205e401886d91e92434404640a983f63d12031cf511e9a000c7608e2b006a018c7a783bd00ca1a3482c80839dc23b72031cf5100063b04715803500c61a3483380831e92023641b8f4a8107000409340598a0e0e2a008c0031d82004406a8edc802300447a780031d8200ec04380011ea202b41ae8163010638ac3a48f5705f60fd43478219041e03c4077849105123d2c21280591e6202a410f81a1087e08fc7aa826f011a0e2c2d380b10cda177c36040b19a52244a046c0a30b46169409588d880b315ec02c40839e9e00447a880ad02c6000c760803b1e96020c1fa808d01e21ac435b80bf0ac602c47a984b10a821372058c35d00063b0413f8f6d1e0a138c50f8f1c811b020c1fa8011009a02b41ae84910e59020e7a78011015a000c760803b011a1a7433d80f109220f2c04140ad9ea23d3c0018ec100763d341fc808d0d3a19ec078816300063b0401d8f4f1ea23d341fc808d0d461514211845509921e747a540119e9e3d240088075876e3d42008cf4f1e92000c7608f510de21a7433d84950da6004403a40a99c563cc449c8f448117103400087a300061c0400080030116014c206835d0b4a0e4a045c40d0f461c044074083901e3a3c1ae8f4b00063b04026838d07ea3d4478e80bb192e1cc203dc3b11ea101de0018ec102a600046f680cf0d76429c29f90ff0db202ec1fa83fb1e920f246ee8c5d1ea5007e00f8f5080630d7402683c916f1007e0018ec101ae3b7400f8e2b0d5a13bc3648f490272138c29b401f8006049476e8ec101ae))))) (q (q (q (ReplayFast.packedGroup 6 0x7a40fd85150172009c1cc85ff0c0616744cb82df0082266403580bf19f22324021836b137644b421c8ea9034e136c37084e307ea0f9420e819705a600bc06980b3073a2f5c4dc805f158102ce7db8f1b1e5e096c75340ab85120e640138035003602e41398601132e170c2de803b010614542ce89970b4614040d88bd7181a25e44e684cb0b95020e5e480830b462fe201dc1fb0075006e05c8027000e0e64300859d132e0b7c05980ab0b8602e405580b9066e0384062832301d2006c0728f7103ba078c0718f3e81d33d6c05a401b817238a471282ab04e2075400d80291eb620c2072c32307760ed47b781dd03c63cf4071cb050f11038615685851dea38a41dd8ef2818b08942df83bb076a3d72059c0b90b3a075c0598251048a0d42055c0ab1f8e3efc1d78e56815702ac7db83b51c9102ae1d683bb1ca100d601a80f30732180401385a3000e186c4cb81ad03e2156c332827316ba20bc5a68237155900d61cc86010b3a009c2d18289000e265c0fd81f5007602ac01a85c30b7a2f5c5b68c0d103606c201ac03b006a3b3c0378975021902ae2ce82df00870d4406186d0807726ec1e84035866e3b3c7bb8f3700923a3428089bb1e4e152489683d112d23a7478a814f0585009e013859d006a010a013c027007601de28383990c0220bc28a89971d223d6c2d385a3063e02ac0fd8b47034d00ee2ce803a804f167403b8ba900ee167401389991231009e03b859d132e2f3c4e3847b0b3a0b7c54080270732186c60a85a31a5a302203bc5a3004e001c1cc861b0b3a265c16f866517a62a145d68c0b08f609cc03b855d183101de0b389c3170a0db44148b6880872ff43328bfa804f03e401340358cce00d2013c59d004d01062a887fd1375009e0208a1a800f001c0758124800f009c00383990c0603ac3e3859d0b2a145422740418cca285a01dc91d0cca2462013c0eb07321804003859d1872009c5fe80358ce23072013c0eb07321804003859d187219943338bfa800f265c0138007073203ac300803518720a740df40358b8a2e52013c00701d6009c1cc86030f8e180463f8c391415009e00380eb0732180401380350dda32ea01ac0eb132e001c2d38027024a11b465d87f70a6603241ce80f711e23f0a013c5a30b4e0e6430180eb0f8e180428a8c39004e00d43b280410fde03143488884804f03ac1cc8601187214542d185a70c061f1c30d859d057e049401380410fde0a8443840358b4e04ac03781fb13760de405f4007800e00d4076803b132e258407088fc8077124401a80ed000e0e6430180eb0f8e16744cb85a70b46010c070803a808712444ab881b0b0d00d600383990c0603ac3e38997140e169c2d189f91036284a003c0070732180c07587c7024a403a003c03508f6010c28a8491000e0e6430180eb0f8e186c2ce899704e603b42d385a3024a21ec01380770ab61eb201ac0430a2a00d407689970ba900d61cc860301d61f1c4cb803480870e6430180eb0f8e282c021899701da19944ae80e111f1010e332804301da038c2d385a301c2089c4b282ef12d5038e24885a70192168c48482e908c1010e1cc860301d61f1c505400781c60b7c0748007008603b43bb404381ca038c16f804281d3145407080e305be07aa072c3990c0203ac16f8c3901c6199c539400785be0e6430180eb0f8e001c071c3990c0603ac3e382df13c2180454780e3126e03b45328c39048d038e16f88af01c30c347f9812880e33e1c4a082f31ec6134c7c3812900e2252a053ca591eca3a447e680a7199a085206fca4109a2198c3358c0481bb0abc03f40d995020e7453440d587fa0c0a068ca9d1255033e77c8104819b00a401283870241032e46086651179032604688da818f055405140c58fde0ea408540c18a162a9205fc2f704c902f600b883c8177005c3c1400981960022058c3bb031102b617081ca8153005c26640a794b20ad2027c04f04ad028601b8773056d0236332822681170d0465d4083903632ea040c2c7104101fe5688665159901f6186813f06990146028898a80f71f140514077808216541ce887680eb159c1eb405180a229ea031c62708f6359202fc20304f618b42b085bd07c21624180404781f22772021c66514c100fe00b84c1112900ee1938914806b19945024033851622aa00fc615161d004e00b84c08023005c3db400f8a220c4c04d805f0c3d002e3398a8e800f19944ee4003861e0bf2000cf1d0002002c0078f4f0022151c74780031e92004c1fa87a3029605e400386d88027002c0078f4f0a8e004c7a6842d00fa1d3c22c86d50481001e0078f4f1e9601ec0098f4d06b643440078f4f00662522001c01f001e0044747800b1e9e151c0098f4d085a000c760835907ee001c715807501f2010c1b284550eb61d7439c84fd06ea05e4076814b026227d200fcf4b0752003c0088e8f00163d3c2a380131e9a00041ad801f1e923d4425889490e86434427e875b007e104a00fc0131e9a0d6c005800f1e9e151c21683f708aa1d6c01990d11291003e0098f4d003e3d24005842d00fa3d440188e2b001e004c7a6801f1e92002c0018ec1092a0d641d4853b1e9500ce104800a803f002c0018ec11dba05a46f68ff70d26007c8848e2a803f3b740018ec1001605a46f690a70db2007c0bc853f00660ea40098f4d00ee) (ReplayFast.packedGroup 6 0x864110814b196e002400240b1807619441a780391b2a311c6d18d911a6202c43469075017602f46c681e71aaa13e466740bb8c263bfa022c0f318a6011461d403983e600e407e80ba81ff185430983c70b5100e601c8db118960f1c0468db3076a36fa01cc6150c26185c30c80fd007203fc05e4039989600e40ee80011b8e18542fb85f30c26232c6d983a918c100e601c80fd020100e60ee8c4b000236cc01c83af011a01942cf868d1b7e419c41b8dc30e2e36b40818c451ae61b141588cd2820736fc6258db7098a12d466941018c2a184c30b861901ee03fe02b829106da3bfc04640fd807621fa07bc03b0ca20d4c05ec6150c26185c30c805705220dc405e40f3807200dc69e40f19bea0ed4707403b83f600ec0fc81288177186430980110cca02ea077c66b1e6500ee01d80e70c2607e40fd81ef189634d401b8f3301ce312c68a814b0cde069201dc6170c320434073864f0ca2184c3268f3301de07e401d40ef8c2e18641f840e98556350a073c6190c2a184c01fc03f1e650396309861913021a0c4d040c1987e315c2c28c68811b089c0468101000e22c2006c02307aa030400683190165038e110825881c3303c4bd8d8f131d0376607899515c2363c2e440418636010419c833b1e3d036e38682af01d61444390830d02261e64206818109e9008e2848023003d03663318ab881ab250431e8a0f1f0e0b7406a812910d214bc0f483a703ea2c0406d40d58cd6005c6d280710c8101de05f8be6806301dc01840cd80ee1d3a065c0770749032603b899c818b01dc25240bf80ee129a05cc07721a9005603b8014816b01dc84640b38b6a008c15140ab89820f9a052c665013f2fc404f866b17e5027e00386ce80cf03e40ca80668007081c2de8002813b142c7be83610149020e04d879880fb03ac007407780ee198c335886680ef01f403b882310cd01f63348077103a208c03bc00710c21994436406b8cca2cb2031c0dd1415017e4ac8af702ea2dfa02bc57901cd013e2838a0e8087202c184807280833dcc7c2833d1e4500ee6548cab0cb100d61e9804d035d009e53580ff17b9001e17a80068037027404f808f0275001e07c801b1416009c00d803b0b4200d4509855b132e281c807800700ee20a450181b713f900d63328034807700d4332801b201e168c00d89f91416006c5098997140e009c03b881b18fd00d607c80350036403a01ac0f90b4e006c2d18a111256288c01a8027044e0a64505807713fd00d600d899701f2281200dc9970036017c01d85a70b4600d41138bcb17220db402085151332257427689b48083265c00d81bf006b00ec02f801b004e0e6430d859d0b4e168c113803500ae132c4cc89ab03620a8201ac01b007600d401385a7044e0e7402f859d05be04a40fd804303623f1a01ac0270036169c113839d0b46018c139803b00be001c432803501fa3b4c6338515025201044cc8509009e07ec0fa806f06a2270418f82531bed00d601a8fb280c700ec00d8027132e0b7c5478a6914c2169c2d1822714f20a64543403b806a006c1cc8601132e00ec2d38226807720bc40c853303b21d141d4803b08da058202fc03500360e6430089970b4e089c02f882f0e8a206401d846d03b214cc0b0405f8036169c11389970206006c2d382270b4600d4144800700be1454086807c80bf006c2d382270b4600d41448007073218044cb82df00be01ac031807d85d23b42035c5a7044e2bd47f782d903ae07ec0878e8d1d9200147688ed501aa3afa031c10d0a0a01f4223405f844e076429982e91f7900d601a801b0512009c00389970b4e168c0d68bcb18220e74488806b00ae3b4c02f866717e9017e28a80772069015e4cb8bcb099e132c5fa8077174100d61b2801b004e001c1cc861b0b3a265c16f83370ab600d4547850113121bac0d0885b10be1e5c3c9865d052a09dc42d87930cb60684534855b0b4e089c06c81c10b16071c373911521d61c14105825f044500d613980270ab60d94003803519b215ca01ac01b04e6009c2ad8365000e265c0d08501136a27444468063135601dc33389bc803719942d38057006a24344cb801b00ae00d406480270732180422988fd073a133c7e0846d08ea100c6f9840f07b223c47e24035810607ec02b803504e6009c00383990bfa19c4055836b0dc626fc2d1805e815707ec4dd40838ce200d400d8057132e0e64003802704e6160c2fe859d05be020c2d18bf9025612740d084a3033226fc185826914ba1ba41a5406b819a0e3a02fcbf90342127202bc9970b3a006c00383990c02145402f805703f601ac0208077119202fc03781711f9a26ec2d18205024e1e92035c28900d63f7c748810c80af017c28a89970b3a006c01a8289000e0b7c094806b00ae042401480b51dea3e5415582ad1f4e07547b0405f8a2a006c14485a300be01dc0948121009a044450c405f8732180414485a30a2a265c6e2850703220afc44180cb111e24540a8891e806b168c01382df14fa156c00d83650ade1e2c2be899714da169c5298a431515006e01383990c02265c16f801b0cca29b42d18a7d006a169c5294035806a29dc417881b14c900d60a08a5f10361d14532401b8ce2169c14480350156199400d80b9004e001c1cc86010b3a265c01d80830a2a017c0868dc500d702d4769405f83ea)) (q (ReplayFast.packedGroup 6 0x196202bc5a700ad017e0038b1e80af20a450740558156028c02a805700f60e1407a4057928202ac02a804501f2023418680a30a2216cc31e86630cd631c45078cc1029215a47ed8fdd0c46136457186090582190406d87ba80ab02ac063804501f2023431e842f05a1014e31e8805011620b2022c0f90cc60b2a01ec003061616dc0418eb3013628346ef912b166a08ea01dc36d011900e618b8526802335ec58980a5002100de414808c80630dc45b582d68023001c5f78663013d000e02281fd000500161db808c8007000c00880390009004601e861301dd001602a868d000600140188037002200f401d81ff011a167c02980e71b76178c6e38001019a370c38b8dad1a5e334a02ac03700d20042029c06900a600ec3288cf880a71a4c28f81990c2a184c30c867300a6015c0e188990f26197402a801305aa09cc7c1829480ab186430989f10cca02a2029c5e51b75011601d887f191100f60188037002201a434a909504be19a43378613184d004601e803b0c26186402280111895011602280030073193c3098038808b000c01e8f83185a185c30c810d0c26318c6c08078802321fc008403d800600c42f28c5e806f00dc0018c5f18ae0ec46314037800603c41d983bd1bf100c6001803b1b3e311c018869309fa00dc0a5803b1b46104c6884037806e000c01d8d9f188e00146aa80310d1a416430b8619007a0b1c0ff805512d233bc38d8cce807b185c30c810d0076193c3098d8d00730bcc7f5403780763e0c652403180d200ec1de8da2800b00c40018039000a00ec6cf86150ca2184c32685a903ce07741d48dbb1a8e1c2400b8695064642546bf82350436096419b8044800b079c0ee803b007200c430a86130b520ea401b8323000a014c6c68d35007a174c6e3405380761944326823506a6011630a86130c32015c26080e4800b07740188039006e0114191803b0c26174c0024045807621fc4a040378c2a184c2d483a90076005c6c68d35006e011410c821b08ee35ca022c7090d2a425401d8d8d008a19bc13040378c2a184c2d480171a6a00ec6c683a9006e005c022c03b0bca363201bc0370c2a184c30c8995181e068408f40398006317c01d8c470062194432681e703ba312c61d80170646310c11a821b0072174c63440398c2a184c2f189cf00262702018c0030076185432886130c2e193430c80310072011462f85910b3e079c0ee8c5718d20234625823d18760eac2f180e718a62654008812100a60a3c2a49032808b00e410c8031000616442cf81e703ba0234022805f1b760d14429405f8c2618641d98dff1b66178c4298337002100f601b86130c32178c4ca8615023e01940d08697181e151433684288073000c01e80310b22167c0f381dd011a011401c8dff07663852022d01f1a8d00e604686150c2e00e46fa8433075e379c841838b0d1a1a3c1fa866121fe0f7c6458b511c0611dc1ad83dd0b5635fa01cc6150c2618641d985e3007236ca01ec03100061854309861918be16440f381dd18d2312c61d85e3007309ac0098d8e8063000c01d8d9f188e36641d980098b3e0232002c5251b52353c10d8d888007000c01884632009000e00180310752001401c80091a960f1c6f5803d00be35a40f38dbf008a039a02fc03700ca37e485986a91c361c5c70c84310171002601880090be6184c2fc859f098601c4166404583ce04a2004d005007200140188003078e011437b83a900761944326846508d63f9c0b88933046a017c294800904860bac4a0405f80e20026326803b0ca208d42bf86130a4a36a46a78d89043640a408f40038062001402f80090afe1b44309803100be00241e38c5318c6001432785f30c2e19342fc8c69018209340f38c4b01ee11942338e3504da12f4001405f98ae318c2fb85f30bf6184c2fc84370872117c2318c5b18ca12f422880df09622efa004c031078e00e400283a90076194430986190b3e1b44634800903ce312c1a981c2800b00142cf8030807b0ea42bf8c631bf20f1c01b8deb00ca0d5c346906720ea0e842198e1b0b2220d46b44031807200ec30a8617011a00c401e8c631b4637e41d78deb071610441fa805f191d00f6046803b0c2a185c0488c4718ae0eb4629838b080610441fa8c5b185210ac01e822103bd0246046803b0c2a185c1dd83b51bc236641c5841107ea321402fc2210d0100c661d8d41076a352a002c0051fce4012004cc5318ae30ec3548c3e800b03fc01d86150ca2184c2d4834f1dfe00e402286150c2616a41d480b1006200ec328834f1f0600140048c53186e313c61d80bd1926312c0f38c3f00be1c1488a84f91861017e09b80e304323e2c61440098c2618542d483a900ca1a4c34a84fd212a002469c8d07067a024469f40098c2a184c2d483a900ca1a3483a803b0ca20d3c0048d1d1a3202f468a81e71a1613e466240098c2a184c2d483a900ca1a5484a869309fa1a3482c80091b96373c05e83571b5a079c6ae80a1018a034c66b80b5022a435c2158cf51ba613cc0b79020801318543098617067a1de40be8c8701c6052c29f84d700120bc402f84930ada059a018cd4b18c637646fc8d2700ca032434a84330856425470d8e07189231146c140099b96320c3bc8137029608646264005808a32746588cb3195a32646168cbd067a00c442981a50856) (q (ReplayFast.packedGroup 6 0x23204ac3b10119024e1d6808c81230e74046408589c614f2008c4470021020e296801080ff14a4008407b89fe004203bc489002101d632280108067005c0194073811a1bd416786c716222632038ccdf1c1615d43b585ed19cd00060008eb480db000406e406980020382033c0011e65009e000802680a30004028406580020b32031c00105d9017600082e680b700040f640578002363a02ac00110d5014e000829a809b0004292404b80022f62024c001170d0116000897a808700044e740398002274a01ac001184d00be0008b8a805b0004572402b80022f72014c001152100960008ae08043000451b401b8002289200cc0011519004e000897e801f00043a3400d8b660dec03a4003833a04a2000c49f0cc619ac000800f001a06641c48003151e27441b18ae319d61c2c8178941184637c404b831704aa2324491400f8712000c06a87bb0e1a19ac57182af01d6248c1708124801b169402a400180020f9a001c0170089000600980f9098203543dd878d0002000c12181990035000e26080d50f761e3400680930626143c01580030aee0d9406780d1144e03ac68d8029046205aa001c093001a13042b58199003220940cc80251666130406a87bb0f3e1e34006802109060044307860b0c0e180400780930aba369c54a808d0402016c54f81cf000500960498571004900ae04980210c0e1da400640298042183c006811d098203543dd878d153a15dc0688365144e19bc0758d0313ce2c74012c4c1001a15ac0334021801a0004049856b0042090c260801901aa1eec3c6800d16661af462c85e88043066407c84c101aa1eec3c6801b8e1a008200cc26900da15c4033400d89822c8406a87bb0f1a0004049863d1282003c221819904860034507400f8fca000600085030c8a024c2db80830032003c7fa4019801e0004281864507120a2426080d50f761e7c3c680930b6e15742f48a9d06ca06642d8866f00ca0c2c18a8078801f198c0008093001e1914337866d00fe01a4554400f898203543dd870d07120abc0758057011a0acc63d80010a06024c2db864500ca0c2c3fb8c8680030e2426080d50f761d8c390870d0f720a9c1fa80930022003c03d8001012211fc2ae855f0cc619bc4bc8133201609f4275851b064a0f7456f872a80030e2426080d50f761c340078721012601ec0088001032a404c260838901aa1eec390813304fa0c5c33184c1032a23f42608093032a28f45b04001898203543dd870d0712003c15780eb00020acc02b808d00220d7c3318fd911dd003e1c484c101aa1eec00c80eb144e0664049800f032a00042db866f00362a6416d809c80370c4400c80eb0982003c1c480d50f761e342f483650aba289c01287448033130406a87bb0f1a006c00c800f17d60c442ae84c1032a00943358abe804b181c23c83890512130406a87bb0e1a1ee4049862109560a34336806300d206aa00cc4c101aa1eec3c68a9d0621000602b8389098203543dd870d012616dc00080eb0092289c1578199001e006418980fb00850066260809301aa1eec3868389000203ac157800f144e066402b82890f1a006400dc3650bd20c4200cc50d0092006417083d103d2264200cc24f0049003e26080d50f760acc02b808d00220d7c06c400180ae024c2db856b000200a400c802b001e0e4400d880b09e201cc66580af042e08e200dc00f0982015c000802b012615ac00c8391054a006a012c5b70086202c32b8cca80370b840f482870576245c70f400f80020094014850d00690006030801100ae023426080d50f7e16ec3dd878d0ad6006c1b2804d0bd23a14017802d0722065403883c30712068c02b808d0982024c18881cf050a066406a87bb0e421c343dc800f055e00040cb85590bfe02444ad813311ee00e413e4001839e0a9c10087b101ae04cc4ad8397019607f4000402f898203543dd878d0bd20acc02b808d00220d7c0498ce901aa1efc2dd85b7032a14342428071005e0f1422280848037130406a87bb0566015c046801106be0e24386878d012616dc00d8199009606a454e830500ba2ada00dc09300a6026c0a384c1054e03543dd870d0712015c046880b05c207ec008801b215e00040c3809500e20264149827900ed02661708001011a0a9c7c880a11e21025685782e1015a135203bcf9106ce0dbc03b401b8982015c40582e10126025404d809901aa1eec04683890e1a1e341538219003601c40f48001030e027c7b38ec51e1202861b3836f01ae01da04fc185209617a43738bbb06de43ac05f9045026a3c42029c3890512015c046809f0a2214242868052813f024c02b85b7195e130406a87bb05660234008835f0c7a332c2428cb880bb143471a805c813b09a4185858081270cc4260801701aa1eec3728388812318841f440218d16034200fc369011900362858571013e007c01083d5014202740068093101602441178213067e4494194826322761f9a048c09f0b46027c01080a30121028604f83d50042142c00f85a701421664051812f016502860da809f892e02ac58a82f5012315c4799408f89960232045c2c70a2a250a004c36d001100de265803680d316dc28480688107023c032407d83420a5a02cc9e300b2155a03cc079160d01ee18282af033201f203cc6651611000e001810680d3000c7fd40658006) (ReplayFast.packedGroup 5 0x154c0cc81a10ece111400085bb0b8202ac01785b300ca166c1b2805d0139003e008866500720a244a180b31982283c05b8013205639f438985cf0bc2006c031815700ce003c23d8051014a01f200dc509006e00ac2a88513149a01fa00ccfe500d90046507801f1982250c04f850901f2265401880230b66010c0128011061a05247ed8fdd0e3215a4304807504060cd451d824906ca0c5c59a82c08023250c2d980250046010c07c89950a12027c66080450022005c4148019026600ec366870b0ec21ecc3928e0b010e06641b2800d883a003418f801c8033250c00c8043198200d4051801a8023009401180430a12027c157870b205e00dc025803b00ee01fc38c812d002100ee8178133013500de04f82af0e26178423d8037093100c600f80f9128633040188025007a012c000899504ea00ec01f804f0a3a023c034403b88f6027c15787130bc220a401d849a807b00044ca809f007a0c34045804300ae009438c8203012e2a8c1244031800203e44ca8943013e330401280311086022c03f8a3b105200ea018c06712863304284802501f211f456580450266265404f84e907361dec00b870f009e02a200fc0f91286013c0188a0f128602840568043132a012466085150572011402a80890b4a007c559859b057a013475240319286027c66080490002014c05980f9132a015c0188cdf072902ce02789428163023c0488f9480cb0f5c2ac85650e3213942e6806480a303b402840af8ba21c4a018c371052a337c38985e1006102b617980a080fb01f400f40ab803e1002009c013197d019e03d80a2809f26640504003908a000c4a18a890041000e0e288451286211403382f3108a02ac033804f141e155c2978002809f211402740ab908a02ac1c0859f0042250a054c0a9000102ae4228a0e8153015c4ca8ce50031026e183871880ab0124022805510fa010a01cc039141d01b60368550807300e44a1406d863e0212028c47b09350086050899901f2019404f806d01f201940108c70807329640504021813e000405089990ab60084028902a804302844cc80010ab6027c00b80210142266404f82730cca12740d08038805b1474050401b813e003c332808f08f6009424c8761205e046c38c4015804e00e40168cbf04f611ec0338943013e03e428e801b011e12644c787610ed606840cf819b205e1db4255865d097612e455681150122026c07480151be212a2052c7130bc20b5c660407d8b4a0002028c1a1156a01f2010c00100a2217c0104013803603b400940a380fe1542050c00700cd027e07580070246019a046c3c1011902761df808c81370e5c04640998756)))) (q (q (ReplayFast.packedGroup 4 0x3e82002c0051f4a024c7cf4005800a02547ce403d807204a2003c00700e500ce00380328077001c6dc400185c6000201cc2f9000100de0038078806b001c1974031800e231a017c00713dd00b600389f28057001c5964029800e292a013c007149d008e0038b368043001c59840178cd23072005c0070046002c07c8021059231d2005c0230042005c0058669004700042ce8001132e001c0138015004601e47e08091000e01aa013c007002a008c598802500f202447e04025932e0002011c0150002265c0038079011e321c00685570011008600085a700023e4c2d180071f32024c7c78059163d007e0038c74803b0e64000401b800e321a00cc62d0b7a158404887ac802b169c00040138b460002008ce29055638f2003c0070001003e2ce8000801b00040038507163d002602f8000800705c40424001928600040048a0f0142000c7b28083014d00260008a0f0a0e000c05680a100321762000c0f9000231ac008400180b6004433280390512250c5078cc1016e004c027902b001e0034000802103420024038400d826611f413a803b0d9a1c2c3b081570f660a5424d802f010e06641b285090b660032007c0111286283c0078665009e40ac00b802900720a2400980b7198209d403d8067005a00ac013801503a611ec289898f0932) (ReplayFast.packedGroup 3 0xf4422e8551063e0d94075801114f2011c53487030122262445587b50252285403781f503f608cc1298040802300940028011003702443e7401181f2007c006801d0c02117407583d106ca00140018c770e2219a42dd892303720232002c003001e03e40158029005e0014012801d006e18040488f95011e006c018800d07a21174094836501d6018455680af0119001607c8033001e00a40158025000e02440948061006a0042001c025002a00042228013001e010c00485550aae003403d80050186000a021c013088a01640044011810207a4008403f811e006a003c03714d20b245024005800e00147d38fad0132)) (q (ReplayFast.packedGroup 2 0xe07c80110066002400e8601004a001c001800b000a00340a283d1063e04a40fd8a15033a07d41fa80351736010425a87f51cf23b6c1818ed8802300240078011002e0012008c025000a006c0128011002600147ca803f17b60c7401a8f84802729a40588a60802300743008003001600940028013001a) (q (ReplayFast.packedGroup 1 0x1e0028037001e000c07c8665004e00b413985d3004616f400c8fc7095e3bda002c673000703e40028011006600940038003007e00d45cd81fb0079) (ReplayFast.packedGroup 0 0xec01c8015000200940028037000602440034003800a000c00786650041)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33446 : (runProg 6 (evenMask 217) (s33446,get4 s33446 0) p33446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h3 h8 h12 h15 h23 h64 h75 h80 h84 h93 h99 h108 h116 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33446 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4360 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,Z5380,Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5848 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z6652 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4749 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1270 121),(R Z5500 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2112 121),Z6068,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3322,Z6924,Z3322,Z3322⟩⟩,⟨⟨Z482,(R (R Z4879 u12 12) u117 117),Z482,Z482⟩,⟨(R (R Z1469 u30 30) u61 61),Z5615,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6280 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,(R Z7316 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),Z5206,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,(R Z5740 u120 120),Z1752,Z1752⟩,⟨Z2625,Z6476,Z2625,Z2625⟩,⟨Z3750,(R Z7708 u108 108),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4466 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,(R Z5415 u120 120),Z1088,Z1088⟩,⟨Z1977,(R (R Z5869 u117 117) u120 120),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z6713,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,(R Z4803 u12 12),Z296,Z296⟩,⟨Z1338,(R Z5516 u93 93),Z1338,Z1338⟩,⟨Z2171,Z6120,Z2171,Z2171⟩,⟨Z3378,(R Z7005 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R (R Z4901 u12 12) u120 120),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5636,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2418,(R (R Z6324 u80 80) u99 99),Z2418,Z2418⟩,⟨Z3591,(R (R Z7440 u80 80) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z882,Z5245,Z882,Z882⟩,⟨(R Z1788 u3 3),(R Z5776 u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u116 Z2706 116),Z6516,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3805,(R Z7772 u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1161 71),Z5435,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z5980,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z6856 u99 99),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4825 u12 12) u93 93) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1391 u75 75),(R (R Z5558 u93 93) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2238 u75 75) u108 108),Z6168,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3428,Z7097,Z3428,Z3428⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4976 u93 93) u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u64 Z1616 64),Z5661,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2459,(R Z6374 u99 99),Z2459,Z2459⟩,⟨Z3645,Z7568,Z3645,Z3645⟩⟩,⟨⟨Z909,(R Z5300 u120 120),Z909,Z909⟩,⟨(R Z1841 u52 52),(R Z5795 u127 127),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2828,(R Z6556 u108 108),Z2828,Z2828⟩,⟨Z3866,(R (R Z7823 u99 99) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,(R Z4723 u120 120),Z141,Z141⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5470 u120 120),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨Z2058,Z6012,Z2058,Z2058⟩,⟨Z3231,Z6888,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4856 u12 12) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1428 84),(R (R Z5584 u93 93) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2267 u12 12),(R Z6216 u75 75),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3488,(R Z7229 u75 75),Z3488,Z3488⟩⟩,⟨⟨(R Z699 u80 80),(R Z5028 u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1695 65),Z5696,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),Z6420,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R (R Z7614 u99 99) u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5326 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1897,Z5821,Z1897,Z1897⟩,⟨(R u64 Z2887 64),(R Z6602 u99 99),(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4371 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1047 u23 23),(R Z5394 u120 120),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1954,(R Z5854 u120 120),Z1954,Z1954⟩,⟨(R u121 Z2960 121),(R Z6660 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z267,(R Z4775 u12 12),Z267,Z267⟩,⟨Z1288,(R Z5504 u117 117),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6080,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3328,(R Z6938 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z487,(R (R Z4886 u12 12) u120 120),Z487,Z487⟩,⟨(R u126 Z1539 126),(R Z5624 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2388 126),(R Z6296 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,Z7333,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R Z5219 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R (R Z5751 u120 120) u127 127),Z1757,Z1757⟩,⟨(R Z2635 u52 52),Z6490,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3773,Z7738,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4580 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,(R Z5419 u93 93),Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5954,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),(R (R Z6757 u75 75) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4809 u12 12) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1346,(R (R Z5520 u93 93) u127 127),Z1346,Z1346⟩,⟨Z2187,Z6130,Z2187,Z2187⟩,⟨Z3385,Z7054,Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z4924,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1584,(R Z5642 u127 127),Z1584,Z1584⟩,⟨Z2428,(R Z6340 u80 80),Z2428,Z2428⟩,⟨Z3596,(R Z7453 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z891 84),(R Z5257 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1818,(R Z5780 u120 120),Z1818,Z1818⟩,⟨(R (R u116 Z2713 116) u120 120),Z6530,(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,⟨Z3830,(R Z7781 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4668,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),(R Z5439 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2036,Z5988,Z2036,Z2036⟩,⟨(R u126 Z3198 126),Z6862,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4836 u12 12),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1395,(R (R Z5563 u93 93) u120 120),Z1395,Z1395⟩,⟨Z2243,(R Z6180 u75 75),Z2243,Z2243⟩,⟨Z3445,(R Z7124 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R Z651 u93 93),Z4984,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1637,(R Z5669 u120 120),Z1637,Z1637⟩,⟨(R u64 Z2464 64),Z6384,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3656,Z7589,Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5305,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨Z1857,(R Z5801 u127 127),Z1857,Z1857⟩,⟨Z2836,Z6568,Z2836,Z2836⟩,(R Z3976 u12 12)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R Z4728 u120 120) u127 127),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1219 84),(R Z5478 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2071,Z6026,Z2071,Z2071⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6892,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R Z436 u75 75),(R Z4863 u12 12),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1432,Z5590,Z1432,Z1432⟩,⟨(R (R Z2318 u46 46) u61 61),Z6240,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,(R (R Z7253 u75 75) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z703,(R Z5041 u127 127),Z703,Z703⟩,⟨Z1723,(R Z5701 u127 127),Z1723,Z1723⟩,⟨(R u121 Z2542 121),(R Z6434 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3713,(R Z7648 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z5345,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1918 u117 117),(R Z5831 u127 127),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u57 Z2941 57),Z6612,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4408 u93 93) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1072 u117 117),(R Z5405 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1963,(R (R Z5861 u120 120) u127 127),Z1963,Z1963⟩,⟨(R u121 Z2964 121),(R Z6676 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4787 u12 12),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5508 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2136,Z6092,Z2136,Z2136⟩,⟨Z3353,Z6965,Z3353,Z3353⟩⟩,⟨⟨Z491,(R (R Z4891 u12 12) u120 120),Z491,Z491⟩,⟨(R u126 Z1545 126),(R Z5628 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),(R Z6306 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3568,(R Z7358 u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),(R Z5223 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,(R Z5758 u120 120),Z1762,Z1762⟩,⟨(R u116 Z2646 116),Z6498,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3782,(R Z7744 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z35,Z4596,Z35,Z35⟩,⟨Z1121,(R Z5426 u93 93),Z1121,Z1121⟩,⟨(R u7 Z1995 7),(R Z5962 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R Z6814 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4813 u12 12) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R Z5532 u93 93),Z1358,Z1358⟩,⟨Z2194,Z6138,Z2194,Z2194⟩,⟨Z3412,Z7067,Z3412,Z3412⟩⟩,⟨⟨Z606,Z4958,Z606,Z606⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5646 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2434,Z6358,Z2434,Z2434⟩,⟨Z3613,Z7491,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z901 84),Z5278,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1823,(R Z5784 u117 117),Z1823,Z1823⟩,⟨(R (R Z2744 u54 54) u61 61),Z6538,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3839,(R Z7798 u99 99),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4692 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R Z5451 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2044,Z5996,Z2044,Z2044⟩,⟨(R u126 Z3206 126),(R Z6868 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4840 u12 12),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5571 u93 93) u127 127),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2248,(R Z6192 u75 75),Z2248,Z2248⟩,⟨Z3456,(R Z7148 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z657,(R Z4990 u127 127),Z657,Z657⟩,⟨(R (R Z1657 u80 80) u128 128),Z5673,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6400,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3670,(R Z7593 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z948 84),(R (R Z5311 u120 120) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1873,Z5809,Z1873,Z1873⟩,⟨(R Z2850 u23 23),(R Z6576 u99 99),(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R (R Z4036 u12 12) u117 117)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4734 u12 12),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1235,(R Z5487 u127 127),Z1235,Z1235⟩,⟨(R Z2079 u120 120),(R Z6036 u75 75),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6896,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4868 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1436,(R Z5597 u127 127),Z1436,Z1436⟩,⟨Z2334,Z6252,Z2334,Z2334⟩,⟨Z3517,(R Z7264 u75 75),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z751 71),(R Z5047 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R (R Z5706 u120 120) u127 127),Z1729,Z1729⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6452,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3727,(R (R Z7669 u99 99) u108 108),Z3727,Z3727⟩⟩,⟨⟨(R u84 Z1010 84),Z5350,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1922 u117 117),(R (R Z5836 u120 120) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6628,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4304 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4455 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5410,Z1076,Z1076⟩,⟨Z1971,(R (R Z5865 u117 117) u127 127),Z1971,Z1971⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6690 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z292,(R (R Z4795 u12 12) u117 117),Z292,Z292⟩,⟨Z1326,(R Z5512 u93 93),Z1326,Z1326⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6110 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3372,Z6995,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R (R Z4895 u12 12) u120 120),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨Z1554,Z5632,Z1554,Z1554⟩,⟨Z2407,(R Z6314 u80 80),Z2407,Z2407⟩,⟨Z3581,(R Z7366 u108 108),Z3581,Z3581⟩⟩,⟨⟨Z864,(R (R Z5234 u93 93) u127 127),Z864,Z864⟩,⟨Z1770,(R Z5770 u117 117),Z1770,Z1770⟩,⟨(R u116 Z2695 116),(R Z6506 u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3787,(R Z7759 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4624,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1126,(R (R Z5430 u93 93) u127 127),Z1126,Z1126⟩,⟨(R u71 Z2012 71),(R Z5972 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),Z6847,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4820 u12 12) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1374,(R (R Z5550 u93 93) u127 127),Z1374,Z1374⟩,⟨Z2210,Z6148,Z2210,Z2210⟩,⟨Z3422,(R Z7074 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z621 u15 15),(R Z4966 u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1611,(R Z5650 u120 120),Z1611,Z1611⟩,⟨(R Z2451 u127 127),Z6366,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3635,Z7531,Z3635,Z3635⟩⟩,⟨⟨(R u84 Z905 84),(R Z5284 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1831,(R Z5788 u127 127),Z1831,Z1831⟩,⟨(R (R Z2821 u117 117) u120 120),Z6548,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3858,(R Z7808 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4712 u117 117) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),Z5456,(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R Z2054 u8 8),(R Z6004 u99 99),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6884 u75 75),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4847 u12 12),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1422 84),(R (R Z5580 u93 93) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2256,(R Z6200 u75 75),Z2256,Z2256⟩,⟨Z3471,(R (R Z7188 u75 75) u80 80),Z3471,Z3471⟩⟩,⟨⟨Z683,Z5010,Z683,Z683⟩,⟨(R u1 Z1666 1),(R Z5690 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6410,Z2507,Z2507⟩,⟨Z3690,Z7602,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z998 84),Z5322,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1888,(R Z5814 u120 120),Z1888,Z1888⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6586 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R Z4048 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4744 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5496 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨Z3318,(R (R Z6902 u75 75) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z478,(R (R Z4873 u12 12) u120 120),Z478,Z478⟩,⟨(R u84 Z1440 84),Z5608,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2345,Z6264,Z2345,Z2345⟩,⟨Z3524,(R Z7293 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R Z5053 u117 117) u127 127),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1743,Z5717,Z1743,Z1743⟩,⟨(R u116 Z2589 116),Z6464,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3735,(R Z7698 u99 99),Z3735,Z3735⟩⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5362 u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1928,(R Z5842 u127 127),Z1928,Z1928⟩,⟨(R u121 Z2952 121),(R (R Z6638 u99 99) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4336⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4364,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R Z5381 u127 127),Z1032,Z1032⟩,⟨Z1951,(R Z5850 u120 120),Z1951,Z1951⟩,⟨(R u121 Z2957 121),Z6654,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4750 u12 12) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1271 121),Z5501,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),Z6070,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3324,(R Z6932 u80 80),Z3324,Z3324⟩⟩,⟨⟨Z484,(R Z4881 u12 12),Z484,Z484⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5616 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6284,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3546,Z7320,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),(R Z5208 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,Z5741,Z1753,Z1753⟩,⟨Z2630,(R Z6478 u108 108),Z2630,Z2630⟩,⟨Z3754,(R (R Z7714 u99 99) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4467 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5416 u120 120) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1981 7),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z6738,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z297,(R Z4804 u12 12),Z297,Z297⟩,⟨Z1339,(R (R Z5517 u93 93) u117 117),Z1339,Z1339⟩,⟨Z2180,Z6124,Z2180,Z2180⟩,⟨Z3380,Z7008,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z4902 u12 12) u120 120) u127 127),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1577 u15 15) u23 23),(R Z5637 u127 127),(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨(R Z2425 u15 15),(R Z6328 u80 80),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3593,(R (R Z7446 u80 80) u99 99),Z3593,Z3593⟩⟩,⟨⟨Z884,(R Z5246 u127 127),Z884,Z884⟩,⟨(R Z1789 u3 3),Z5777,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6518 u108 108),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3806,Z7775,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4646 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1163 71),Z5436,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2024 u99 99),Z5982,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6858,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4828 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1392 u75 75),(R Z5559 u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R (R Z2239 u75 75) u99 99) u108 108),(R Z6172 u75 75),(R (R (R Z2239 u75 75) u99 99) u108 108),(R (R (R Z2239 u75 75) u99 99) u108 108)⟩,⟨Z3430,(R Z7103 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z647,(R (R Z4978 u93 93) u127 127),Z647,Z647⟩,⟨Z1623,(R Z5662 u127 127),Z1623,Z1623⟩,⟨Z2461,(R Z6376 u99 99),Z2461,Z2461⟩,⟨Z3647,Z7569,Z3647,Z3647⟩⟩,⟨⟨Z915,(R Z5302 u127 127),Z915,Z915⟩,⟨(R Z1842 u52 52),(R Z5798 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2830,Z6558,Z2830,Z2830⟩,⟨Z3868,(R Z7824 u99 99),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R Z4724 u120 120),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1209 84),Z5471,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2061,(R Z6014 u108 108),Z2061,Z2061⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6889,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4859 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1429 84),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,(R Z6224 u75 75),Z2295,Z2295⟩,⟨Z3489,(R Z7238 u75 75),Z3489,Z3489⟩⟩,⟨⟨(R Z700 u80 80),(R Z5035 u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1704 65),(R Z5697 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2530,(R Z6424 u99 99),Z2530,Z2530⟩,⟨Z3708,(R Z7639 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5336 u93 93) u117 117),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1899,(R Z5822 u127 127),Z1899,Z1899⟩,⟨Z2888,(R Z6604 u99 99),Z2888,Z2888⟩,(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4392 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1049 u23 23),(R Z5400 u120 120),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1955,(R Z5856 u127 127),Z1955,Z1955⟩,⟨(R u121 Z2961 121),Z6664,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4778 u12 12),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1290,(R (R Z5505 u117 117) u127 127),Z1290,Z1290⟩,⟨(R u121 Z2125 121),Z6082,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3333,Z6951,Z3333,Z3333⟩⟩,⟨⟨Z488,(R Z4887 u12 12),Z488,Z488⟩,⟨(R u126 Z1541 126),Z5625,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),(R Z6298 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3563,Z7334,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),Z5220,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1759,(R Z5752 u127 127),Z1759,Z1759⟩,⟨(R Z2637 u52 52),Z6492,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,Z7740,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4584,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,(R Z5421 u93 93),Z1105,Z1105⟩,⟨(R u7 Z1990 7),Z5956,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6808,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4810 u12 12) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1347,(R Z5524 u93 93),Z1347,Z1347⟩,⟨(R Z2188 u108 108),Z6132,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3386,Z7056,Z3386,Z3386⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4925,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1585,(R Z5643 u117 117),Z1585,Z1585⟩,⟨Z2429,(R Z6348 u80 80),Z2429,Z2429⟩,⟨Z3608,(R (R Z7454 u80 80) u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u84 Z892 84),(R Z5274 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,Z5781,Z1819,Z1819⟩,⟨Z2735,Z6532,Z2735,Z2735⟩,⟨Z3833,(R Z7783 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4672 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R Z5440 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2038,Z5990,Z2038,Z2038⟩,⟨(R u126 Z3199 126),(R Z6864 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4837 u12 12) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1398,(R (R Z5565 u93 93) u127 127),Z1398,Z1398⟩,⟨Z2244,(R Z6184 u75 75),Z2244,Z2244⟩,⟨Z3446,Z7132,Z3446,Z3446⟩⟩,⟨⟨Z652,(R Z4987 u117 117),Z652,Z652⟩,⟨(R Z1654 u128 128),Z5670,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2472,(R Z6386 u108 108),Z2472,Z2472⟩,⟨Z3658,(R Z7590 u99 99),Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R (R Z5307 u117 117) u120 120),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u116 Z1860 116),(R Z5804 u120 120),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2839,Z6570,Z2839,Z2839⟩,(R Z3984 u12 12)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4730 u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1222,Z5479,Z1222,Z1222⟩,⟨Z2074,Z6028,Z2074,Z2074⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6893,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z440,(R (R Z4865 u12 12) u120 120),Z440,Z440⟩,⟨Z1433,Z5591,Z1433,Z1433⟩,⟨(R (R Z2320 u46 46) u61 61),Z6244,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,(R Z7256 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R Z704 u80 80),(R Z5044 u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1724,(R (R Z5702 u117 117) u120 120),Z1724,Z1724⟩,⟨Z2560,(R Z6436 u108 108),Z2560,Z2560⟩,⟨Z3715,(R Z7656 u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u84 Z1007 84),Z5347,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1919,(R (R Z5832 u117 117) u120 120),Z1919,Z1919⟩,⟨(R u57 Z2945 57),(R Z6614 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4244 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4412 u93 93) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5407 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1965,(R Z5862 u127 127),Z1965,Z1965⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6680,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,(R Z4790 u12 12),Z287,Z287⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5509 u93 93),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2138,Z6100,Z2138,Z2138⟩,⟨Z3355,(R Z6978 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z492,(R Z4892 u12 12),Z492,Z492⟩,⟨(R u126 Z1546 126),(R Z5629 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R Z6308 u80 80),Z2401,Z2401⟩,⟨Z3569,Z7359,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z854 65),(R Z5226 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5759,Z1763,Z1763⟩,⟨Z2652,Z6500,Z2652,Z2652⟩,⟨Z3783,(R Z7749 u99 99),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4603,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1123,(R (R Z5427 u93 93) u117 117),Z1123,Z1123⟩,⟨(R u7 Z1996 7),(R Z5964 u75 75),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),Z6840,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4816 u12 12) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1363,(R Z5534 u93 93),Z1363,Z1363⟩,⟨Z2196,(R Z6142 u99 99),Z2196,Z2196⟩,⟨Z3413,(R Z7068 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z609,(R Z4962 u117 117),Z609,Z609⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5647 u117 117) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2448 u127 127),Z6360,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3620,(R Z7508 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u84 Z902 84),(R Z5281 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1825,(R (R Z5785 u117 117) u127 127),Z1825,Z1825⟩,⟨(R u126 Z2815 126),(R Z6542 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3840,(R (R Z7799 u99 99) u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4695 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1177,(R Z5453 u127 127),Z1177,Z1177⟩,⟨Z2047,Z5998,Z2047,Z2047⟩,⟨(R u126 Z3207 126),(R Z6874 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z387,(R Z4842 u12 12),Z387,Z387⟩,⟨(R Z1416 u20 20),(R (R Z5576 u93 93) u127 127),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2250,(R Z6194 u75 75),Z2250,Z2250⟩,⟨Z3458,(R (R Z7154 u99 99) u108 108),Z3458,Z3458⟩⟩,⟨⟨Z663,Z4994,Z663,Z663⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5677 u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6404,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3672,Z7594,Z3672,Z3672⟩⟩,⟨⟨(R u84 Z952 84),(R Z5312 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1876,(R Z5810 u127 127),Z1876,Z1876⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6578,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R Z4038 u12 12) u120 120)⟩⟩,⟨⟨⟨Z189,(R Z4738 u12 12),Z189,Z189⟩,⟨(R u57 Z1239 57),(R Z5491 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2080 u120 120),Z6040,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6897 u108 108),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z470,(R Z4869 u12 12),Z470,Z470⟩,⟨(R u84 Z1437 84),Z5598,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2336,Z6256,Z2336,Z2336⟩,⟨Z3519,(R (R Z7265 u75 75) u99 99),Z3519,Z3519⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5048 u120 120),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1733,(R Z5707 u127 127),Z1733,Z1733⟩,⟨(R (R Z2584 u52 52) u58 58),Z6454,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3729,(R Z7690 u99 99),Z3729,Z3729⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z5351 u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1923 u117 117),(R Z5837 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2949 121),(R Z6632 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4458 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,(R Z5411 u127 127),Z1077,Z1077⟩,⟨Z1974,(R Z5866 u120 120),Z1974,Z1974⟩,⟨Z3018,(R Z6698 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z293,(R (R Z4796 u12 12) u120 120),Z293,Z293⟩,⟨Z1331,(R Z5513 u93 93),Z1331,Z1331⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6112 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3373,(R Z6997 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z4896 u12 12),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1557,Z5633,Z1557,Z1557⟩,⟨Z2412,(R Z6316 u80 80),Z2412,Z2412⟩,⟨Z3585,(R Z7382 u99 99),Z3585,Z3585⟩⟩,⟨⟨Z869,Z5239,Z869,Z869⟩,⟨Z1771,(R Z5771 u120 120),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6508 u99 99),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3789,(R Z7765 u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4631,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,Z5431,Z1127,Z1127⟩,⟨(R u71 Z2013 71),Z5974,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3060 121),Z6848,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4822 u12 12) u93 93) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1388 u75 75),(R Z5551 u93 93),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2212,Z6152,Z2212,Z2212⟩,⟨Z3424,(R Z7081 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z623 u15 15),(R Z4967 u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1612,(R (R Z5651 u120 120) u127 127),Z1612,Z1612⟩,⟨(R Z2452 u127 127),Z6368,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3641,(R Z7535 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u84 Z906 84),(R Z5291 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1833,Z5791,Z1833,Z1833⟩,⟨Z2825,Z6550,Z2825,Z2825⟩,⟨Z3859,Z7809,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z87,(R Z4716 u117 117),Z87,Z87⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5461 u120 120),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R Z2055 u8 8),Z6006,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u64 Z3217 64),Z6885,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4848 u12 12) u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1425 84),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2259,(R Z6204 u75 75),Z2259,Z2259⟩,⟨Z3472,(R (R Z7191 u75 75) u80 80),Z3472,Z3472⟩⟩,⟨⟨Z684,(R Z5025 u117 117),Z684,Z684⟩,⟨(R u1 Z1672 1),Z5691,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6412,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,Z7604,Z3691,Z3691⟩⟩,⟨⟨(R u84 Z999 84),(R Z5323 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,(R (R Z5815 u120 120) u127 127),Z1893,Z1893⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6588 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4064⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4745 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),Z5497,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z6056,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,Z6918,Z3319,Z3319⟩⟩,⟨⟨Z479,(R Z4874 u12 12),Z479,Z479⟩,⟨Z1459,Z5609,Z1459,Z1459⟩,⟨Z2346,(R Z6268 u99 99),Z2346,Z2346⟩,⟨Z3525,(R Z7295 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R Z5054 u120 120),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1744,Z5723,Z1744,Z1744⟩,⟨(R u116 Z2602 116),(R Z6468 u99 99),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3737,(R Z7701 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5371,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1931,(R Z5844 u120 120),Z1931,Z1931⟩,⟨(R u121 Z2953 121),(R (R Z6640 u99 99) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4367 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1044 u23 23),(R Z5387 u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1952,(R (R Z5851 u120 120) u127 127),Z1952,Z1952⟩,⟨(R u121 Z2958 121),Z6656,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4768 u12 12),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5502 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R Z6074 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3325,(R Z6934 u80 80),Z3325,Z3325⟩⟩,⟨⟨Z485,(R (R Z4882 u12 12) u127 127),Z485,Z485⟩,⟨(R (R Z1471 u30 30) u61 61),Z5617,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z6292,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3547,Z7322,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),Z5209,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5746 u127 127),Z1755,Z1755⟩,⟨Z2632,(R Z6480 u108 108),Z2632,Z2632⟩,⟨Z3756,(R Z7734 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4468 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5417 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),(R (R Z5871 u117 117) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),(R Z6741 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z298,(R Z4806 u12 12),Z298,Z298⟩,⟨Z1340,(R (R Z5518 u93 93) u120 120),Z1340,Z1340⟩,⟨(R Z2183 u108 108),Z6126,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3382,Z7015,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R (R Z4903 u12 12) u127 127),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1578 u15 15) u23 23),(R Z5640 u120 120),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R Z2426 u15 15),(R Z6332 u80 80),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3594,(R (R Z7449 u80 80) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R Z885 u20 20),(R Z5255 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1790 u3 3),(R Z5778 u127 127),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6520 u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3823,(R Z7777 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4648 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1165 71),Z5437,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z5984,Z2030,Z2030⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6859 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4830 u12 12),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1393 u75 75),(R Z5561 u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R (R Z2240 u75 75) u99 99) u108 108),(R (R Z6174 u75 75) u80 80),(R (R (R Z2240 u75 75) u99 99) u108 108),(R (R (R Z2240 u75 75) u99 99) u108 108)⟩,⟨Z3441,Z7108,Z3441,Z3441⟩⟩,⟨⟨(R Z649 u93 93),Z4979,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u64 Z1624 64),Z5663,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u64 Z2462 64),Z6380,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3649,Z7578,Z3649,Z3649⟩⟩,⟨⟨Z917,(R Z5303 u117 117),Z917,Z917⟩,⟨(R Z1844 u52 52),(R Z5799 u120 120),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2831,Z6560,Z2831,Z2831⟩,⟨Z3875,(R (R Z7827 u99 99) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z4726 u120 120) u127 127),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1210,(R Z5472 u127 127),Z1210,Z1210⟩,⟨Z2067,Z6018,Z2067,Z2067⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6890,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4861 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1430,(R (R Z5586 u93 93) u127 127),Z1430,Z1430⟩,⟨Z2308,(R Z6232 u75 75),Z2308,Z2308⟩,⟨Z3498,(R Z7239 u75 75),Z3498,Z3498⟩⟩,⟨⟨(R Z701 u80 80),(R Z5039 u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1712,(R Z5698 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z6428,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3710,Z7643,Z3710,Z3710⟩⟩,⟨⟨(R u84 Z1004 84),Z5341,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1902,(R Z5828 u117 117),Z1902,Z1902⟩,⟨(R u64 Z2898 64),Z6608,(R u64 Z2898 64),(R u64 Z2898 64)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4406 u93 93) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1070 u93 93),Z5401,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1957,(R (R Z5859 u117 117) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z6672,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4781 u12 12) u120 120),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1296,(R Z5506 u120 120),Z1296,Z1296⟩,⟨(R u121 Z2126 121),Z6084,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,(R Z6955 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z489,(R (R Z4888 u12 12) u127 127),Z489,Z489⟩,⟨(R u126 Z1542 126),Z5626,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2391 126),(R Z6300 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3564,Z7340,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),(R Z5221 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1760,Z5754,Z1760,Z1760⟩,⟨(R u116 Z2640 116),Z6494,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3776,(R Z7741 u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4590,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R Z5423 u93 93),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z5958,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z6810,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4811 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1349,(R (R Z5529 u93 93) u120 120),Z1349,Z1349⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨Z3388,Z7058,Z3388,Z3388⟩⟩,⟨⟨Z599,Z4928,Z599,Z599⟩,⟨(R Z1600 u93 93),(R Z5644 u120 120),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2431,Z6352,Z2431,Z2431⟩,⟨Z3609,(R (R Z7457 u80 80) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u84 Z894 84),Z5275,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1820,(R Z5782 u127 127),Z1820,Z1820⟩,⟨(R (R Z2740 u54 54) u61 61),Z6534,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3835,(R Z7787 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4684 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),Z5441,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2041,Z5992,Z2041,Z2041⟩,⟨(R u126 Z3204 126),(R (R Z6865 u99 99) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4838 u12 12),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1401,(R (R Z5569 u93 93) u120 120),Z1401,Z1401⟩,⟨Z2245,(R Z6188 u75 75),Z2245,Z2245⟩,⟨Z3451,(R Z7133 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z653,(R Z4988 u120 120),Z653,Z653⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5671 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u64 Z2473 64),Z6392,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3661,Z7591,Z3661,Z3661⟩⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R (R Z5309 u117 117) u127 127),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u116 Z1863 116),(R Z5807 u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2842,Z6572,Z2842,Z2842⟩,(R (R Z3996 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4731 u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1225 84),(R Z5480 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2077 u120 120),Z6030,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6894 u99 99),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z459,(R Z4866 u12 12),Z459,Z459⟩,⟨(R u84 Z1434 84),(R Z5595 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2323,Z6248,Z2323,Z2323⟩,⟨Z3505,(R (R Z7258 u75 75) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),Z5045,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1726,(R (R Z5704 u117 117) u127 127),Z1726,Z1726⟩,⟨Z2570,Z6440,Z2570,Z2570⟩,⟨Z3716,Z7659,Z3716,Z3716⟩⟩,⟨⟨(R u84 Z1008 84),(R Z5348 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1920 u117 117),(R (R Z5834 u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),(R Z6616 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4416 u93 93),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5408 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1966,(R (R Z5863 u117 117) u120 120),Z1966,Z1966⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6686,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z289,(R Z4793 u12 12),Z289,Z289⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5510 u93 93),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2151,(R Z6104 u75 75),Z2151,Z2151⟩,⟨Z3357,(R Z6988 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z509,(R (R Z4893 u12 12) u127 127),Z509,Z509⟩,⟨(R Z1547 u93 93),Z5630,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2402,(R Z6310 u80 80),Z2402,Z2402⟩,⟨Z3570,Z7361,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z856 65),(R Z5227 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,(R Z5760 u127 127),Z1764,Z1764⟩,⟨Z2657,Z6502,Z2657,Z2657⟩,⟨Z3784,(R (R Z7750 u99 99) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4608 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1124,(R (R Z5428 u93 93) u120 120),Z1124,Z1124⟩,⟨(R u7 Z1997 7),Z5968,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),(R Z6841 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4817 u12 12) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1368,(R (R Z5538 u93 93) u117 117),Z1368,Z1368⟩,⟨Z2198,(R Z6144 u99 99),Z2198,Z2198⟩,⟨Z3415,(R Z7070 u80 80),Z3415,Z3415⟩⟩,⟨⟨Z618,(R Z4963 u120 120),Z618,Z618⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5648 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2449,Z6362,Z2449,Z2449⟩,⟨Z3632,(R Z7518 u108 108),Z3632,Z3632⟩⟩,⟨⟨(R u84 Z903 84),(R Z5282 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1827,(R Z5786 u120 120),Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R Z6544 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3841,(R Z7800 u99 99),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4706 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1182,Z5454,Z1182,Z1182⟩,⟨(R Z2052 u8 8),Z6000,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u126 Z3208 126),Z6875,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4843 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R Z5577 u93 93) u117 117),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2253,(R Z6196 u75 75),Z2253,Z2253⟩,⟨Z3469,(R Z7163 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4999 u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,Z5678,Z1659,Z1659⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6406,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3675,Z7596,Z3675,Z3675⟩⟩,⟨⟨Z969,Z5316,Z969,Z969⟩,⟨Z1879,(R Z5812 u117 117),Z1879,Z1879⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6580,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4044 u12 12)⟩⟩,⟨⟨⟨Z194,(R Z4739 u12 12),Z194,Z194⟩,⟨(R u57 Z1242 57),Z5492,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2081 u120 120),(R Z6044 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6898,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z473,(R Z4871 u12 12),Z473,Z473⟩,⟨(R u84 Z1438 84),Z5601,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2342,Z6258,Z2342,Z2342⟩,⟨Z3521,(R (R (R Z7274 u75 75) u99 99) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z774,(R Z5050 u127 127),Z774,Z774⟩,⟨Z1734,(R Z5714 u120 120),Z1734,Z1734⟩,⟨(R (R Z2585 u54 54) u58 58),Z6456,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3732,(R Z7693 u108 108),Z3732,Z3732⟩⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5356,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1924,(R Z5840 u120 120),Z1924,Z1924⟩,⟨(R u121 Z2950 121),(R Z6634 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4459 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R (R Z5412 u117 117) u120 120),Z1079,Z1079⟩,⟨Z1975,(R (R Z5867 u120 120) u127 127),Z1975,Z1975⟩,⟨(R u57 Z3019 57),(R Z6700 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z294,(R Z4797 u12 12),Z294,Z294⟩,⟨Z1336,(R Z5514 u93 93),Z1336,Z1336⟩,⟨(R (R Z2162 u46 46) u58 58),Z6114,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3375,Z7000,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z4897 u12 12) u127 127),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1560,(R Z5634 u117 117),Z1560,Z1560⟩,⟨Z2413,(R Z6318 u80 80),Z2413,Z2413⟩,⟨Z3586,(R Z7413 u80 80),Z3586,Z3586⟩⟩,⟨⟨Z873,(R Z5243 u117 117),Z873,Z873⟩,⟨Z1773,Z5772,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6512,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3801,(R Z7769 u99 99),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4636 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,Z5432,Z1128,Z1128⟩,⟨(R u71 Z2018 71),Z5976,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z6849 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4823 u12 12) u93 93) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1389,(R Z5552 u93 93),Z1389,Z1389⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z6154 u108 108),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3425,Z7085,Z3425,Z3425⟩⟩,⟨⟨(R Z625 u15 15),(R Z4968 u93 93),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1614,(R Z5652 u127 127),Z1614,Z1614⟩,⟨(R Z2453 u127 127),Z6370,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3642,(R Z7539 u99 99),Z3642,Z3642⟩⟩,⟨⟨Z907,(R Z5295 u120 120),Z907,Z907⟩,⟨Z1836,(R Z5793 u120 120),Z1836,Z1836⟩,⟨Z2826,Z6552,Z2826,Z2826⟩,⟨Z3861,(R Z7812 u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4720 u117 117) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1206 u8 8) u23 23),Z5462,(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R Z2056 u8 8),Z6008,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u64 Z3220 64),(R Z6886 u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4849 u12 12),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1426,(R (R Z5582 u93 93) u117 117),Z1426,Z1426⟩,⟨(R Z2264 u12 12),(R (R Z6208 u75 75) u99 99),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3473,(R Z7217 u75 75),Z3473,Z3473⟩⟩,⟨⟨Z695,(R Z5026 u120 120),Z695,Z695⟩,⟨(R u65 Z1692 65),(R Z5692 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2512 57),Z6414,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3692,(R Z7605 u99 99),Z3692,Z3692⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5324 u120 120),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1894,(R Z5816 u127 127),Z1894,Z1894⟩,⟨(R (R Z2877 u117 117) u127 127),Z6592,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4746 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1254 57),(R Z5498 u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),Z6060,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩,⟨⟨Z480,(R (R Z4875 u12 12) u127 127),Z480,Z480⟩,⟨Z1461,Z5610,Z1461,Z1461⟩,⟨Z2347,Z6272,Z2347,Z2347⟩,⟨Z3531,(R Z7297 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R (R Z5055 u120 120) u127 127),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1746,(R Z5731 u127 127),Z1746,Z1746⟩,⟨Z2611,Z6472,Z2611,Z2611⟩,⟨Z3739,Z7704,Z3739,Z3739⟩⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5372 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1937,(R Z5846 u127 127),Z1937,Z1937⟩,⟨(R u121 Z2954 121),(R Z6644 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4344⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4368 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1046 u23 23),(R Z5389 u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1953,(R Z5852 u127 127),Z1953,Z1953⟩,⟨(R u121 Z2959 121),(R Z6658 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z247,(R Z4774 u12 12),Z247,Z247⟩,⟨(R u121 Z1277 121),(R (R Z5503 u117 117) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R Z6076 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,(R Z6936 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z486,(R Z4884 u12 12),Z486,Z486⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5622 u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),(R Z6294 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3548,Z7329,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z825 1),(R Z5218 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1756,(R Z5750 u120 120),Z1756,Z1756⟩,⟨(R Z2634 u52 52),Z6484,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3763,(R Z7737 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4544 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5418 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),(R (R Z5872 u120 120) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),(R Z6744 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R Z4807 u12 12),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23)⟩,⟨Z1341,(R Z5519 u93 93),Z1341,Z1341⟩,⟨(R Z2185 u108 108),Z6128,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3384,(R Z7021 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z4923 u93 93),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5641,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R Z2427 u15 15),(R (R Z6334 u80 80) u108 108),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3595,(R Z7452 u80 80),Z3595,Z3595⟩⟩,⟨⟨(R Z887 u20 20),Z5256,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1791 u3 3),(R Z5779 u117 117),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6524,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3824,(R (R Z7778 u99 99) u108 108),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4664 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),Z5438,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z5986,Z2035,Z2035⟩,⟨(R u126 Z3197 126),Z6860,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4835 u12 12) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1394,(R (R Z5562 u93 93) u117 117),Z1394,Z1394⟩,⟨(R (R Z2241 u75 75) u99 99),(R (R Z6176 u75 75) u80 80),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨Z3443,Z7118,Z3443,Z3443⟩⟩,⟨⟨(R Z650 u93 93),Z4983,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u64 Z1626 64),Z5665,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2463,Z6382,Z2463,Z2463⟩,⟨Z3651,Z7588,Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5304 u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u116 Z1856 116),Z5800,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2833,Z6566,Z2833,Z2833⟩,⟨Z3881,(R (R Z7829 u99 99) u108 108),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z4727 u120 120) u127 127),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1213 84),Z5473,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2069,Z6020,Z2069,Z2069⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6891,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4862 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1431 84),Z5588,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2310,(R Z6236 u80 80),Z2310,Z2310⟩,⟨Z3500,(R Z7248 u75 75),Z3500,Z3500⟩⟩,⟨⟨(R Z702 u80 80),Z5040,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1715,(R Z5699 u120 120),Z1715,Z1715⟩,⟨(R u121 Z2541 121),Z6432,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3712,Z7644,Z3712,Z3712⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5342,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1908,(R Z5829 u120 120),Z1908,Z1908⟩,⟨(R u57 Z2940 57),Z6610,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4407 u93 93) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1071 u93 93) u117 117),(R Z5402 u127 127),(R (R Z1071 u93 93) u117 117),(R (R Z1071 u93 93) u117 117)⟩,⟨Z1961,(R Z5860 u120 120),Z1961,Z1961⟩,⟨(R u121 Z2963 121),(R Z6674 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4783 u12 12) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1302,(R (R Z5507 u120 120) u127 127),Z1302,Z1302⟩,⟨(R u121 Z2128 121),(R Z6086 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z6961,Z3352,Z3352⟩⟩,⟨⟨Z490,(R Z4889 u12 12),Z490,Z490⟩,⟨(R u126 Z1544 126),Z5627,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),(R Z6304 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3566,Z7342,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),(R Z5222 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1761,(R Z5757 u117 117),Z1761,Z1761⟩,⟨(R u116 Z2644 116),Z6496,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3780,Z7743,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4595,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z5425 u93 93),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5960,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R Z6811 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4812 u12 12) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1351,(R (R Z5531 u93 93) u127 127),Z1351,Z1351⟩,⟨Z2193,Z6136,Z2193,Z2193⟩,⟨Z3390,Z7060,Z3390,Z3390⟩⟩,⟨⟨Z605,(R Z4934 u120 120),Z605,Z605⟩,⟨(R (R Z1601 u93 93) u127 127),Z5645,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2432,Z6356,Z2432,Z2432⟩,⟨Z3610,(R (R Z7473 u80 80) u99 99),Z3610,Z3610⟩⟩,⟨⟨Z895,Z5277,Z895,Z895⟩,⟨Z1822,(R (R Z5783 u117 117) u120 120),Z1822,Z1822⟩,⟨(R (R Z2741 u54 54) u61 61),Z6536,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3837,(R Z7793 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),(R Z5442 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2042,Z5994,Z2042,Z2042⟩,⟨(R u126 Z3205 126),(R Z6866 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4839 u12 12),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1407,(R Z5570 u93 93),Z1407,Z1407⟩,⟨Z2247,(R Z6190 u75 75),Z2247,Z2247⟩,⟨Z3454,Z7136,Z3454,Z3454⟩⟩,⟨⟨Z654,Z4989,Z654,Z654⟩,⟨(R (R Z1656 u80 80) u128 128),Z5672,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2482,Z6398,Z2482,Z2482⟩,⟨Z3663,Z7592,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z945 84),(R Z5310 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R Z5808 u120 120),Z1871,Z1871⟩,⟨(R Z2849 u23 23),(R Z6574 u99 99),(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R Z4002 u12 12)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4732 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1232 u120 120),(R Z5484 u117 117),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2078,Z6032,Z2078,Z2078⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6895,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4867 u12 12) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1435 84),Z5596,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2330,Z6250,Z2330,Z2330⟩,⟨Z3506,(R Z7262 u75 75),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),(R Z5046 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1728,(R Z5705 u120 120),Z1728,Z1728⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6448,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3725,(R Z7660 u99 99),Z3725,Z3725⟩⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5349 u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1921 u117 117),(R Z5835 u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2947 57),Z6620,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4440,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5409 u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1968,(R Z5864 u117 117),Z1968,Z1968⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6688,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z290,(R Z4794 u12 12),Z290,Z290⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5511 u93 93),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6108,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3359,(R Z6994 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z4894 u12 12) u117 117),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1553,(R Z5631 u127 127),Z1553,Z1553⟩,⟨Z2404,(R Z6312 u80 80),Z2404,Z2404⟩,⟨Z3575,Z7362,Z3575,Z3575⟩⟩,⟨⟨Z859,(R (R Z5231 u93 93) u117 117),Z859,Z859⟩,⟨Z1767,Z5766,Z1767,Z1767⟩,⟨(R Z2665 u99 99),Z6504,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3786,(R Z7753 u99 99),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4620 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,(R Z5429 u93 93),Z1125,Z1125⟩,⟨(R u71 Z2007 71),(R Z5970 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3058 121),(R Z6844 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4819 u12 12) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1372,(R (R Z5547 u93 93) u117 117),Z1372,Z1372⟩,⟨Z2207,Z6146,Z2207,Z2207⟩,⟨Z3420,(R Z7072 u80 80),Z3420,Z3420⟩⟩,⟨⟨(R Z620 u15 15),(R Z4965 u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1606,(R (R Z5649 u117 117) u127 127),Z1606,Z1606⟩,⟨(R Z2450 u127 127),Z6364,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3633,Z7530,Z3633,Z3633⟩⟩,⟨⟨(R u84 Z904 84),Z5283,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1829,(R (R Z5787 u120 120) u127 127),Z1829,Z1829⟩,⟨(R u126 Z2818 126),Z6546,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3854,(R Z7802 u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4707 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,Z5455,Z1197,Z1197⟩,⟨(R Z2053 u8 8),(R Z6002 u99 99),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u126 Z3209 126),(R Z6880 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4846 u12 12) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1421,(R (R Z5578 u93 93) u120 120),Z1421,Z1421⟩,⟨Z2254,(R Z6198 u75 75),Z2254,Z2254⟩,⟨Z3470,(R Z7185 u75 75),Z3470,Z3470⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5001 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z5679 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z6408,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,⟨Z3689,(R Z7598 u99 99),Z3689,Z3689⟩⟩,⟨⟨(R u84 Z997 84),Z5317,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,(R (R Z5813 u117 117) u127 127),Z1885,Z1885⟩,⟨(R (R Z2874 u117 117) u120 120),Z6584,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R Z4046 u12 12) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4742 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5493 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2082 u120 120),Z6048,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3317,Z6900,Z3317,Z3317⟩⟩,⟨⟨Z476,(R (R Z4872 u12 12) u117 117),Z476,Z476⟩,⟨Z1439,Z5606,Z1439,Z1439⟩,⟨Z2344,Z6260,Z2344,Z2344⟩,⟨Z3522,(R (R Z7277 u75 75) u99 99),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R (R Z5051 u117 117) u120 120),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1740,Z5715,Z1740,Z1740⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6460,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3733,Z7696,Z3733,Z3733⟩⟩,⟨⟨(R u84 Z1013 84),(R Z5360 u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1925,Z5841,Z1925,Z1925⟩,⟨(R u121 Z2951 121),(R Z6636 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4464,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,(R (R Z5414 u117 117) u127 127),Z1082,Z1082⟩,⟨Z1976,(R Z5868 u127 127),Z1976,Z1976⟩,⟨(R u57 Z3020 57),Z6708,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,(R (R Z4798 u12 12) u127 127),Z295,Z295⟩,⟨Z1337,(R Z5515 u93 93),Z1337,Z1337⟩,⟨Z2169,Z6116,Z2169,Z2169⟩,⟨Z3376,Z7001,Z3376,Z3376⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R (R Z4900 u12 12) u117 117) u127 127),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1566,(R Z5635 u120 120),Z1566,Z1566⟩,⟨Z2415,(R Z6320 u80 80),Z2415,Z2415⟩,⟨Z3589,(R (R Z7437 u80 80) u99 99),Z3589,Z3589⟩⟩,⟨⟨Z881,(R Z5244 u120 120),Z881,Z881⟩,⟨(R Z1787 u3 3),(R Z5773 u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6514,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3803,Z7771,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4640 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),Z5433,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5978,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z3090 64),(R Z6852 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4824 u12 12) u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1390 u75 75),(R (R Z5556 u93 93) u120 120),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R (R Z2237 u75 75) u99 99) u108 108),Z6160,(R (R (R Z2237 u75 75) u99 99) u108 108),(R (R (R Z2237 u75 75) u99 99) u108 108)⟩,⟨Z3427,(R Z7091 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z629,(R Z4971 u93 93),Z629,Z629⟩,⟨(R u64 Z1615 64),(R Z5660 u120 120),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2454,Z6372,Z2454,Z2454⟩,⟨Z3644,(R (R Z7548 u99 99) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z908,(R Z5297 u127 127),Z908,Z908⟩,⟨(R Z1839 u52 52),Z5794,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2827,(R Z6554 u108 108),Z2827,Z2827⟩,⟨Z3862,(R Z7814 u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4722 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R Z5463 u127 127),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z2057,Z6010,Z2057,Z2057⟩,⟨(R u64 Z3221 64),Z6887,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4852 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1427,Z1427⟩,⟨(R Z2266 u12 12),(R Z6212 u75 75),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3475,(R (R Z7220 u75 75) u99 99),Z3475,Z3475⟩⟩,⟨⟨Z696,Z5027,Z696,Z696⟩,⟨(R u65 Z1694 65),(R Z5695 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2515 57),Z6416,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3696,(R Z7608 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u84 Z1001 84),Z5325,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1895,(R Z5820 u120 120),Z1895,Z1895⟩,⟨(R u64 Z2886 64),Z6600,(R u64 Z2886 64),(R u64 Z2886 64)⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4748 u12 12) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1265 121),(R Z5499 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2095 57),Z6064,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3321,Z6922,Z3321,Z3321⟩⟩,⟨⟨Z481,(R Z4876 u12 12),Z481,Z481⟩,⟨Z1464,(R Z5614 u120 120),Z1464,Z1464⟩,⟨(R u126 Z2377 126),Z6276,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3534,(R Z7299 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z811,(R Z5056 u127 127),Z811,Z811⟩,⟨Z1749,Z5736,Z1749,Z1749⟩,⟨Z2613,Z6474,Z2613,Z2613⟩,⟨Z3741,(R Z7705 u99 99),Z3741,Z3741⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5379 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5847 u117 117) u120 120),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R Z6650 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4356 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33446 ok33446)
